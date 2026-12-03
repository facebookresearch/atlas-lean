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

A row is a function `ℕ → ℕ` from columns to capped values, and the cost model charges one
operation per band position, whether or not a cell of the table lies there. The proof compares
each computed row with the row of capped distances `min(D(x, t[0, j)), d + 1)`, using the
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
theorem length_le_cost_add [BEq α] :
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
theorem length_le_editDistance_add [BEq α] [LawfulBEq α] (x y : List α) :
    x.length ≤ (editDistance x y).ret.distance + y.length ∧
      y.length ≤ (editDistance x y).ret.distance + x.length := by
  have := length_le_cost_add _ x y (editDistance_script_applies x y)
  rwa [editDistance_script_cost] at this

-- The end-peeling recurrence of the edit distance.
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

/-! ### The capped table and one band row -/

-- Row `x` of the table capped at `d + 1`: the distance from `x` to the first `j` letters of `t`,
-- capped at `d + 1`, for `j ≤ |t|`, and `d + 1` beyond.
def cappedRow [BEq α] (t : List α) (d : ℕ) (x : List α) (j : ℕ) : ℕ :=
  if j ≤ t.length then min (editDistance x (t.take j)).ret.distance (d + 1) else d + 1

-- The cell of row `i` at band position `k`, column `j = i + k - d`, computed from the previous
-- row `prev`, the substitution costs `diag` and the cells of row `i` to its left.
def bandCell (t : List α) (d : ℕ) (prev diag : ℕ → ℕ) (i : ℕ) (cur : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  if i + k < d then cur
  else if i + k - d = 0 then Function.update cur 0 (min i (d + 1))
  else if i + k - d ≤ t.length then
    Function.update cur (i + k - d)
      (min (d + 1) (min (prev (i + k - d - 1) + diag (i + k - d))
        (min (prev (i + k - d) + 1) (cur (i + k - d - 1) + 1))))
  else cur

-- Row `i` of the band: the band positions `k = 0, …, 2 d`, one operation each.
def bandRow (t : List α) (d : ℕ) (prev diag : ℕ → ℕ) (i : ℕ) : TimeM ℕ (ℕ → ℕ) :=
  (List.range (2 * d + 1)).foldlM (fun cur k => do
    TimeM.tick 1
    pure (bandCell t d prev diag i cur k)) (fun _ => d + 1)

-- Value and cost of a fold that charges one operation per element.
theorem foldlM_tick_one {β γ : Type*} (l : List β) (f : γ → β → γ) (init : γ) :
    (l.foldlM (fun cur k => do
        TimeM.tick 1
        pure (f cur k)) init : TimeM ℕ γ) = ⟨l.foldl f init, l.length⟩ := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons]
    ext
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.foldl_cons]
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.length_cons]
      omega

-- A band row computes a row `T` that satisfies the recurrence and is `d + 1` off the band.
theorem bandRow_eq (t : List α) (d : ℕ) (prev diag : ℕ → ℕ) (i : ℕ) (T : ℕ → ℕ)
    (hzero : T 0 = min i (d + 1)) (hbeyond : ∀ j, t.length < j → T j = d + 1)
    (hleft : ∀ j, j + d < i → T j = d + 1) (hright : ∀ j, i + d < j → T j = d + 1)
    (hrec : ∀ j, 1 ≤ j → j ≤ t.length →
      T j = min (d + 1) (min (prev (j - 1) + diag j) (min (prev j + 1) (T (j - 1) + 1)))) :
    bandRow t d prev diag i = ⟨T, 2 * d + 1⟩ := by
  rw [bandRow, foldlM_tick_one, List.length_range]
  congr 1
  -- after `n` band positions, the cells left of column `i + n - d` are those of `T`
  have key : ∀ n, ∀ j, (List.range n).foldl (bandCell t d prev diag i) (fun _ => d + 1) j =
      if j + d < i + n then T j else d + 1 := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
      split_ifs with h
      · exact (hleft j h).symm
      · rfl
    | succ n ih =>
      intro j
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range n).foldl (bandCell t d prev diag i) (fun _ => d + 1)
      -- off the new column, the target does not change
      have hsame : ∀ j, j + d ≠ i + n → (if j + d < i + (n + 1) then T j else d + 1) =
          if j + d < i + n then T j else d + 1 := by
        intro j hj
        by_cases h : j + d < i + n
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      by_cases h1 : i + n < d
      · have hc : bandCell t d prev diag i cur n = cur := by simp [bandCell, h1]
        rw [hc, ih j, hsame j (by omega)]
      by_cases h2 : i + n - d = 0
      · have hc : bandCell t d prev diag i cur n = Function.update cur 0 (min i (d + 1)) := by
          simp [bandCell, h1, h2]
        rw [hc]
        rcases eq_or_ne j 0 with rfl | hj
        · rw [Function.update_self, ite_eq_left (by omega), hzero]
        · rw [Function.update_of_ne hj, ih j, hsame j (by omega)]
      by_cases h3 : i + n - d ≤ t.length
      · have hc : bandCell t d prev diag i cur n = Function.update cur (i + n - d)
            (min (d + 1) (min (prev (i + n - d - 1) + diag (i + n - d))
              (min (prev (i + n - d) + 1) (cur (i + n - d - 1) + 1)))) := by
          simp [bandCell, h1, h2, h3]
        rw [hc]
        rcases eq_or_ne j (i + n - d) with rfl | hj
        · rw [Function.update_self, ite_eq_left (by omega), hrec (i + n - d) (by omega) h3,
            ih (i + n - d - 1), ite_eq_left (by omega)]
        · rw [Function.update_of_ne hj, ih j, hsame j (by omega)]
      · have hc : bandCell t d prev diag i cur n = cur := by simp [bandCell, h1, h2, h3]
        rw [hc, ih j]
        rcases eq_or_ne j (i + n - d) with rfl | hj
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), hbeyond _ (by omega)]
        · rw [hsame j (by omega)]
  funext j
  rw [key (2 * d + 1) j]
  split_ifs with h
  · rfl
  · exact (hright j (by omega)).symm

/-! ### All the rows -/

-- The substitution costs of row `x ++ [a]`: `0` at column `j` when `a` equals `t[j - 1]`.
def diagCosts [BEq α] (t : List α) (a : α) (j : ℕ) : ℕ :=
  match t[j - 1]? with
  | some b => if a == b then 0 else 1
  | none => 1

-- The rows of the band below a row `prev` of index `i`, one for each further letter of `s`.
def bandRows [BEq α] (t : List α) (d : ℕ) : List α → ℕ → (ℕ → ℕ) → TimeM ℕ (ℕ → ℕ)
  | [], _, prev => pure prev
  | a :: s, i, prev => do
    let cur ← bandRow t d prev (diagCosts t a) (i + 1)
    bandRows t d s (i + 1) cur

-- The capped row of the empty string is the first band row.
theorem bandRow_zero [BEq α] [LawfulBEq α] (t : List α) (d : ℕ) :
    bandRow t d (fun _ => d + 1) (fun _ => 1) 0 = ⟨cappedRow t d [], 2 * d + 1⟩ := by
  have hrow : ∀ j, cappedRow t d [] j = if j ≤ t.length then min j (d + 1) else d + 1 := by
    intro j
    simp only [cappedRow, editDistance_nil_left, List.length_take]
    split_ifs with h
    · rw [Nat.min_eq_left h]
    · rfl
  apply bandRow_eq
  · simp [hrow]
  · intro j hj
    rw [hrow, ite_eq_right (by omega)]
  · intro j hj
    omega
  · intro j hj
    rw [hrow]
    split_ifs <;> omega
  · intro j hj1 hj2
    rw [hrow, hrow, ite_eq_left hj2, ite_eq_left (by omega)]
    omega

-- One more band row adds a letter to the row's string.
theorem bandRow_snoc [BEq α] [LawfulBEq α] (t : List α) (d : ℕ) (x : List α) (a : α) :
    bandRow t d (cappedRow t d x) (diagCosts t a) (x.length + 1) =
      ⟨cappedRow t d (x ++ [a]), 2 * d + 1⟩ := by
  have hfar : ∀ (y : List α) j, j ≤ t.length → y.length + d < j ∨ j + d < y.length →
      cappedRow t d y j = d + 1 := by
    intro y j hj hfar
    have := length_le_editDistance_add y (t.take j)
    simp only [List.length_take, Nat.min_eq_left hj] at this
    simp only [cappedRow, ite_eq_left hj]
    omega
  apply bandRow_eq
  · simp [cappedRow, editDistance_nil_right]
  · intro j hj
    simp [cappedRow, ite_eq_right (show ¬ j ≤ t.length by omega)]
  · intro j hj
    by_cases hjt : j ≤ t.length
    · exact hfar _ j hjt (Or.inr (by simp; omega))
    · simp [cappedRow, hjt]
  · intro j hj
    by_cases hjt : j ≤ t.length
    · exact hfar _ j hjt (Or.inl (by simp; omega))
    · simp [cappedRow, hjt]
  · intro j hj1 hj2
    have htake : t.take j = t.take (j - 1) ++ [t[j - 1]] := by
      rw [List.take_concat_get' t (j - 1) (by omega)]
      congr 1
      omega
    have hdiag : diagCosts t a j = if a == t[j - 1] then 0 else 1 := by
      simp [diagCosts, List.getElem?_eq_getElem (show j - 1 < t.length by omega)]
    have hrec := editDistance_snoc x (t.take (j - 1)) a t[j - 1]
    rw [← htake] at hrec
    simp only [cappedRow, ite_eq_left hj2, ite_eq_left (show j - 1 ≤ t.length by omega), hdiag]
    rw [hrec]
    split_ifs <;> omega

-- The band rows below the capped row of `x` end at the capped row of `x ++ s`.
theorem bandRows_eq [BEq α] [LawfulBEq α] (t : List α) (d : ℕ) :
    ∀ (s x : List α), bandRows t d s x.length (cappedRow t d x) =
      ⟨cappedRow t d (x ++ s), s.length * (2 * d + 1)⟩
  | [], x => by simp [bandRows]; rfl
  | a :: s, x => by
    rw [bandRows, bandRow_snoc]
    have ih := bandRows_eq t d s (x ++ [a])
    rw [List.length_append, List.length_singleton] at ih
    ext
    · simp [ih]
    · simp only [TimeM.time_bind, ih, List.length_cons]
      ring

end BandedEditDistance

open BandedEditDistance

/-- **Banded edit distance.** Let `s = s₁ ⋯ sₘ` and `t = t₁ ⋯ tₙ` be lists over a type with a
Boolean equality test and let `d ∈ ℕ`. The algorithm runs in the cost monad `TimeM`. It fills the
cells `(i, j)` of the edit-distance table that lie in the diagonal band `i - d ≤ j ≤ i + d`, row
by row for `i = 0, …, m` and within a row for `j = i - d, …, i + d`, charging one operation for
each of these `2 d + 1` band positions, also when `j < 0` or `j > n` and the position holds no
cell. A cell outside the band or the table, and every cell of a row `-1` above row `0`, is read
as `d + 1`. Cell `(i, 0)` gets `min(i, d + 1)`, and cell `(i, j)` with `1 ≤ j ≤ n` gets
`min(d + 1, D(i - 1, j - 1) + c, D(i - 1, j) + 1, D(i, j - 1) + 1)`, where `D` reads the cells
computed so far and `c` is `0` if `i ≥ 1` and the test reports `sᵢ = tⱼ`, and `1` otherwise. The
result is the value read at cell `(m, n)`. -/
def bandedEditDistance [BEq α] (s t : List α) (d : ℕ) : TimeM ℕ ℕ := do
  let row ← bandRow t d (fun _ => d + 1) (fun _ => 1) 0
  let row ← bandRows t d s 0 row
  pure (row t.length)

/-- **Correctness and cost of the banded edit distance.** For lists `s` and `t` over a type whose
Boolean equality test agrees with equality and for every `d ∈ ℕ`, the banded edit distance
algorithm with band `d` returns `min(D, d + 1)`, where `D` is the unit-cost edit distance of `s`
and `t`, and charges exactly `(|s| + 1)(2 d + 1)` operations. -/
theorem bandedEditDistance_eq [BEq α] [LawfulBEq α] (s t : List α) (d : ℕ) :
    bandedEditDistance s t d =
      ⟨min (editDistance s t).ret.distance (d + 1), (s.length + 1) * (2 * d + 1)⟩ := by
  have h0 := bandRow_zero t d
  have h1 := bandRows_eq t d s []
  simp only [List.nil_append, List.length_nil] at h1
  rw [bandedEditDistance, h0]
  ext
  · simp [h1, cappedRow]
  · simp [h1]
    ring


end Cslib.Algorithms.Lean
