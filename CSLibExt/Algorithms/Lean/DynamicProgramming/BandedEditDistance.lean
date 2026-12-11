/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges

/-!
# Banded unit-cost edit distance

To decide whether two lists `s` and `t` are within unit-cost edit distance `d`, it suffices to
fill the diagonal band `i - d ≤ j ≤ i + d` of the edit-distance table, `2 d + 1` cells per row,
with every value capped at `d + 1`: a cell `(i, j)` off the band has distance at least
`|i - j| > d`, so its capped value is `d + 1`, which is how the band reads it. The algorithm
`bandedEditDistance` does this with `(|s| + 1)(2 d + 1)` operations in the cost monad `TimeM`,
`O(d |s|)` for `d, |s| ≥ 1`, and returns the capped distance `min(D, d + 1)`, where `D` is the
distance that `editDistance` computes with its full table.

## Main results

* `bandedEditDistance`: the banded algorithm.
* `bandedEditDistance_eq`: it returns `min(D, d + 1)` with exactly `(|s| + 1)(2 d + 1)`
  operations.

## Implementation notes

A row is the list of its `2 d + 1` band values, each computed once from the previous row's
values at the same and the next band position and from the value to its left, and the cost model
charges one operation per band position, whether or not a cell of the table lies there. The proof
compares each computed row with the capped distances `min(D(x, t[0, j)), d + 1)`, using the
end-peeling recurrence of `editDistance` (from `nwScore_snoc` through
`editDistance_distance_eq_neg_nwScore`) and the bound `D(x, y) ≥ ||x| - |y||`. For alignments,
the corresponding band lemma is `isBanded_of_neg_le_alignmentScore` in `BandLemma`.

## References

* K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*,
  Bioinformatics 27(4) (2011), 464–470, Section 2.2: a diagonal stripe of width `2 d + 1` of the
  dynamic-programming matrix suffices, in `O(d ℓ)` time.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

universe u

variable {α : Type u}

namespace BandedEditDistance

/-! ### Facts about the unit-cost edit distance -/

-- Running an edit script changes the length by at most its cost.
private theorem length_le_cost_add [BEq α] :
    ∀ (σ : EditScript α) (x y : List α), σ.apply? x = some y →
      x.length ≤ σ.cost + y.length ∧ y.length ≤ σ.cost + x.length
  | [], [], y, h => by
    simp only [EditScript.apply?, Option.some.injEq] at h
    subst h
    simp
  | [], _ :: _, _, h => by simp [EditScript.apply?] at h
  | .keep v :: σ, a :: x, y, h => by
    simp only [EditScript.apply?] at h
    split_ifs at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp h
    have := length_le_cost_add σ x y' hy'
    simp only [EditScript.cost, EditStep.cost, List.length_cons]
    omega
  | .keep _ :: _, [], _, h => by simp [EditScript.apply?] at h
  | .delete v :: σ, a :: x, y, h => by
    simp only [EditScript.apply?] at h
    split_ifs at h
    have := length_le_cost_add σ x y h
    simp only [EditScript.cost, EditStep.cost, List.length_cons]
    omega
  | .delete _ :: _, [], _, h => by simp [EditScript.apply?] at h
  | .insert v :: σ, x, y, h => by
    simp only [EditScript.apply?] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp h
    have := length_le_cost_add σ x y' hy'
    simp only [EditScript.cost, EditStep.cost, List.length_cons]
    omega
  | .substitute v v' :: σ, a :: x, y, h => by
    simp only [EditScript.apply?] at h
    split_ifs at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp h
    have := length_le_cost_add σ x y' hy'
    simp only [EditScript.cost, EditStep.cost, List.length_cons]
    omega
  | .substitute _ _ :: _, [], _, h => by simp [EditScript.apply?] at h

-- The edit distance is at least the difference of the lengths.
private theorem length_le_editDistance_add [BEq α] [LawfulBEq α] (x y : List α) :
    x.length ≤ (editDistance x y).ret.distance + y.length ∧
      y.length ≤ (editDistance x y).ret.distance + x.length := by
  have := length_le_cost_add _ x y (editDistance_script_applies x y)
  rwa [editDistance_script_cost] at this

/-- For unit-cost edit distance and a lawful Boolean equality test, appending symbols `a` and `b`
leaves three choices for the last edit: match or substitute (`0` if `a = b`, otherwise `1`),
delete `a` (cost `1`), or insert `b` (cost `1`). The distance is the minimum of the three
predecessor distances plus these costs, by the end-peeling recurrence for `nwScore`. -/
theorem editDistance_snoc [BEq α] [LawfulBEq α] (x y : List α) (a b : α) :
    (editDistance (x ++ [a]) (y ++ [b])).ret.distance =
      min ((editDistance x y).ret.distance + if a == b then 0 else 1)
        (min ((editDistance x (y ++ [b])).ret.distance + 1)
          ((editDistance (x ++ [a]) y).ret.distance + 1)) := by
  have h := nwScore_snoc (fun a b => if a == b then 0 else -1) (-1) x y a b
  have e1 := editDistance_distance_eq_neg_nwScore (x ++ [a]) (y ++ [b])
  have e2 := editDistance_distance_eq_neg_nwScore x y
  have e3 := editDistance_distance_eq_neg_nwScore x (y ++ [b])
  have e4 := editDistance_distance_eq_neg_nwScore (x ++ [a]) y
  by_cases hab : a == b
  · simp only [hab, ↓reduceIte] at h ⊢
    omega
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h ⊢
    omega

/-! ### Capped rows -/

-- Row `x` of the table capped at `d + 1`: the distance from `x` to the first `j` letters of `t`,
-- capped at `d + 1`, for `j ≤ |t|`, and `d + 1` beyond.
private def cappedRow [BEq α] (t : List α) (d : ℕ) (x : List α) (j : ℕ) : ℕ :=
  if j ≤ t.length then min (editDistance x (t.take j)).ret.distance (d + 1) else d + 1

-- The band of row `x`: band position `k` is column `|x| + k - d`, read as `d + 1` when negative.
private def bandTarget [BEq α] (t : List α) (d : ℕ) (x : List α) (k : ℕ) : ℕ :=
  if x.length + k < d then d + 1 else cappedRow t d x (x.length + k - d)

/-! ### One band row -/

-- The substitution costs of row `x ++ [a]`: `0` at column `j` when `a` equals `t[j - 1]`.
def diagCosts [BEq α] (t : List α) (a : α) (j : ℕ) : ℕ :=
  match t[j - 1]? with
  | some b => if a == b then 0 else 1
  | none => 1

-- The value of the cell at band position `k` of row `i`, column `j = i + k - d`, from the cells
-- `ul` above and to the left, `up` above and `left` to the left, with substitution cost `c`.
def bandValue (n d i k ul up left c : ℕ) : ℕ :=
  if i + k < d then d + 1
  else if i + k - d = 0 then min i (d + 1)
  else if i + k - d ≤ n then min (d + 1) (min (ul + c) (min (up + 1) (left + 1)))
  else d + 1

-- The band positions `k, k + 1, …` of row `i`, from the previous row's band entries at the same
-- positions and the entry `left` at position `k - 1`, one operation per entry.
def bandRowFrom (n d : ℕ) (cost : ℕ → ℕ) (i : ℕ) : ℕ → List ℕ → ℕ → TimeM ℕ (List ℕ)
  | _, [], _ => pure []
  | k, ul :: rest, left => do
    TimeM.tick 1
    let v := bandValue n d i k ul (rest.headD (d + 1)) left (cost (i + k - d))
    let vs ← bandRowFrom n d cost i (k + 1) rest v
    pure (v :: vs)

-- A row computed from the band `P` of the previous row is the band `T` that satisfies the
-- recurrence at every band position.
private theorem bandRowFrom_eq (n d : ℕ) (cost : ℕ → ℕ) (i : ℕ) (P T : ℕ → ℕ)
    (hT : ∀ k, k ≤ 2 * d → T k = bandValue n d i k (P k) (if k < 2 * d then P (k + 1) else d + 1)
      (if k = 0 then d + 1 else T (k - 1)) (cost (i + k - d))) :
    ∀ m k, k + m = 2 * d + 1 →
      bandRowFrom n d cost i k ((List.range' k m).map P) (if k = 0 then d + 1 else T (k - 1)) =
        ⟨(List.range' k m).map T, m⟩
  | 0, k, _ => rfl
  | m + 1, k, hkm => by
    have hhead : ((List.range' (k + 1) m).map P).headD (d + 1) =
        if k < 2 * d then P (k + 1) else d + 1 := by
      cases m with
      | zero =>
        rw [ite_eq_right (by omega)]
        rfl
      | succ m =>
        rw [ite_eq_left (by omega)]
        rfl
    have ih := bandRowFrom_eq n d cost i P T hT m (k + 1) (by omega)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel] at ih
    simp only [List.range'_succ, List.map_cons, bandRowFrom, hhead, ← hT k (by omega), ih]
    ext
    · rfl
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega

-- The band of the empty string is the first band row.
private theorem bandRowFrom_zero [BEq α] [LawfulBEq α] (t : List α) (d : ℕ) :
    bandRowFrom t.length d (fun _ => 1) 0 0 (List.replicate (2 * d + 1) (d + 1)) (d + 1) =
      ⟨(List.range (2 * d + 1)).map (bandTarget t d []), 2 * d + 1⟩ := by
  have h := bandRowFrom_eq t.length d (fun _ => 1) 0 (fun _ => d + 1) (bandTarget t d []) ?_
    (2 * d + 1) 0 (by omega)
  · simpa [List.range_eq_range'] using h
  intro k hk
  have hrow : ∀ j, cappedRow t d [] j = if j ≤ t.length then min j (d + 1) else d + 1 := by
    intro j
    simp only [cappedRow, editDistance_nil_left, List.length_take]
    split_ifs with h
    · rw [Nat.min_eq_left h]
    · rfl
  simp only [bandTarget, bandValue, List.length_nil, Nat.zero_add, hrow]
  split_ifs <;> omega

-- One more band row adds a letter to the row's string.
private theorem bandRowFrom_snoc [BEq α] [LawfulBEq α] (t : List α) (d : ℕ) (x : List α) (a : α) :
    bandRowFrom t.length d (diagCosts t a) (x.length + 1) 0
        ((List.range (2 * d + 1)).map (bandTarget t d x)) (d + 1) =
      ⟨(List.range (2 * d + 1)).map (bandTarget t d (x ++ [a])), 2 * d + 1⟩ := by
  have h := bandRowFrom_eq t.length d (diagCosts t a) (x.length + 1) (bandTarget t d x)
    (bandTarget t d (x ++ [a])) ?_ (2 * d + 1) 0 (by omega)
  · simpa [List.range_eq_range'] using h
  intro k hk
  -- cells off the band of their row are `d + 1`
  have hfar : ∀ (y : List α) j, y.length + d < j ∨ j + d < y.length →
      cappedRow t d y j = d + 1 := by
    intro y j hfar
    by_cases hj : j ≤ t.length
    · have := length_le_editDistance_add y (t.take j)
      simp only [List.length_take, Nat.min_eq_left hj] at this
      simp only [cappedRow, ite_eq_left hj]
      omega
    · simp [cappedRow, hj]
  have hlen : (x ++ [a]).length = x.length + 1 := by simp
  simp only [bandTarget, bandValue, hlen]
  by_cases h1 : x.length + 1 + k < d
  · simp [h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : x.length + 1 + k - d = 0
  · rw [ite_eq_left h2, h2]
    simp [cappedRow, editDistance_nil_right]
  rw [ite_eq_right h2]
  by_cases h3 : x.length + 1 + k - d ≤ t.length
  · rw [ite_eq_left h3]
    set j := x.length + 1 + k - d with hj
    -- the cell above and to the left, the cell above and the cell to the left
    have hul : (if x.length + k < d then d + 1 else cappedRow t d x (x.length + k - d)) =
        cappedRow t d x (j - 1) := by
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    have hup : (if k < 2 * d then
        (if x.length + (k + 1) < d then d + 1 else cappedRow t d x (x.length + (k + 1) - d))
        else d + 1) = cappedRow t d x j := by
      split_ifs with h4 h5
      · omega
      · congr 1
        omega
      · exact (hfar x j (Or.inl (by omega))).symm
    have hleft : (if k = 0 then d + 1 else
        if x.length + 1 + (k - 1) < d then d + 1
        else cappedRow t d (x ++ [a]) (x.length + 1 + (k - 1) - d)) =
          cappedRow t d (x ++ [a]) (j - 1) := by
      split_ifs with h4 h5
      · exact (hfar (x ++ [a]) (j - 1) (Or.inr (by simp; omega))).symm
      · omega
      · congr 1
        omega
    rw [hul, hup, hleft]
    -- the end-peeling recurrence at column `j`
    have htake : t.take j = t.take (j - 1) ++ [t[j - 1]] := by
      rw [List.take_concat_get' t (j - 1) (by omega)]
      congr 1
      omega
    have hdiag : diagCosts t a j = if a == t[j - 1] then 0 else 1 := by
      simp [diagCosts, List.getElem?_eq_getElem (show j - 1 < t.length by omega)]
    have hrec := editDistance_snoc x (t.take (j - 1)) a t[j - 1]
    rw [← htake] at hrec
    simp only [cappedRow, ite_eq_left h3, ite_eq_left (show j - 1 ≤ t.length by omega), hdiag]
    rw [hrec]
    split_ifs <;> omega
  · rw [ite_eq_right h3]
    simp [cappedRow, h3]

/-! ### All the rows -/

-- The band rows below the band `prev` of row `i`, one for each further letter of `s`.
def bandRows [BEq α] (t : List α) (d : ℕ) : List α → ℕ → List ℕ → TimeM ℕ (List ℕ)
  | [], _, prev => pure prev
  | a :: s, i, prev => do
    let cur ← bandRowFrom t.length d (diagCosts t a) (i + 1) 0 prev (d + 1)
    bandRows t d s (i + 1) cur

-- The band rows below the band of `x` end at the band of `x ++ s`.
private theorem bandRows_eq [BEq α] [LawfulBEq α] (t : List α) (d : ℕ) :
    ∀ (s x : List α), bandRows t d s x.length ((List.range (2 * d + 1)).map (bandTarget t d x)) =
      ⟨(List.range (2 * d + 1)).map (bandTarget t d (x ++ s)), s.length * (2 * d + 1)⟩
  | [], x => by simp [bandRows]; rfl
  | a :: s, x => by
    rw [bandRows, bandRowFrom_snoc]
    have ih := bandRows_eq t d s (x ++ [a])
    rw [List.length_append, List.length_singleton] at ih
    ext
    · simp [ih]
    · simp only [TimeM.time_bind, ih, List.length_cons]
      ring

end BandedEditDistance

open BandedEditDistance

/-- **Banded edit distance.** Let `s = s₁ ⋯ sₘ` and `t = t₁ ⋯ tₙ` be lists over a type with a
Boolean equality test and let `d ∈ ℕ`. The algorithm runs in the cost monad `TimeM`. For
`i = 0, …, m` it computes row `i` of the diagonal band of the edit-distance table: the list of the
values at the `2 d + 1` band positions `k = 0, …, 2 d`, position `k` being column
`j = i + k - d`, charging one operation per band position. Every value is capped at `d + 1`, and
a cell outside the band or the table, or in a row `-1` above row `0`, is read as `d + 1`. The
value at column `j < 0` or `j > n` is `d + 1`, at column `0` it is `min(i, d + 1)`, and at a
column `1 ≤ j ≤ n` it is `min(d + 1, D(i - 1, j - 1) + c, D(i - 1, j) + 1, D(i, j - 1) + 1)`,
where `D` reads the previous row and the positions to the left in the same row, and `c` is `0`
if `i ≥ 1` and the test reports `sᵢ = tⱼ`, and `1` otherwise. The result is `d + 1` when
`|m - n| > d`, and otherwise the value at column `n` of row `m`.

Source: K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*,
Bioinformatics 27(4) (2011), 464–470, Section 2.2, for the diagonal band of width `2 d + 1`. -/
def bandedEditDistance [BEq α] (s t : List α) (d : ℕ) : TimeM ℕ ℕ := do
  let row ← bandRowFrom t.length d (fun _ => 1) 0 0 (List.replicate (2 * d + 1) (d + 1)) (d + 1)
  let row ← bandRows t d s 0 row
  pure (if s.length + d < t.length ∨ t.length + d < s.length then d + 1
    else row.getD (t.length + d - s.length) (d + 1))

/-- **Correctness and cost of the banded edit distance.** For lists `s` and `t` over a type whose
Boolean equality test agrees with equality and for every `d ∈ ℕ`, the banded edit distance
algorithm with band `d` returns `min(D, d + 1)`, where `D` is the unit-cost edit distance of `s`
and `t`, and charges exactly `(|s| + 1)(2 d + 1)` operations.

Source: K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*,
Bioinformatics 27(4) (2011), 464–470, Section 2.2, which states that a diagonal band of width
`2 d + 1` of the dynamic-programming matrix suffices, in `O(d ℓ)` time. -/
theorem bandedEditDistance_eq [BEq α] [LawfulBEq α] (s t : List α) (d : ℕ) :
    bandedEditDistance s t d =
      ⟨min (editDistance s t).ret.distance (d + 1), (s.length + 1) * (2 * d + 1)⟩ := by
  have h0 := bandRowFrom_zero t d
  have h1 := bandRows_eq t d s []
  simp only [List.nil_append, List.length_nil] at h1
  rw [bandedEditDistance, h0]
  have hlen := length_le_editDistance_add s t
  ext
  · simp only [TimeM.ret_bind, h1, TimeM.ret_pure]
    split_ifs with h
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp only [bandTarget, cappedRow]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), List.take_of_length_le (by omega)]
  · simp [h1]
    ring

end Cslib.Algorithms.Lean
