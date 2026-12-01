/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.InformationTheory.SegmentationEntropy

/-!
# Computing segmentation entropy by merging boundaries

For two segmentations of a common nonempty sequence, the union of their boundary sets determines
both conditional entropies (Haiminen, Mannila and Terzi, *Comparing segmentations by applying
randomization techniques*, Methods, Lemma 1, <https://doi.org/10.1186/1471-2105-8-171>).

The merge charges a pair: one three-way comparison per pair of heads examined, and one cursor
advance per consumed endpoint. The separate weight passes charge one `negMulLog` contribution per
entry. These are operation counts, not measurements of arithmetic, logarithms, or wall time.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SegmentationEntropy

open Composition Composition.Segmentation

variable {n : ℕ}

/-- Starting at `s`, add each natural length to the running total and emit the new total.
No separate starting element is prepended. A zero length repeats the current total;
positive lengths give strictly increasing right endpoints. -/
def endsFrom (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: ks => (s + k) :: endsFrom (s + k) ks

private theorem length_endsFrom (s : ℕ) (ks : List ℕ) : (endsFrom s ks).length = ks.length := by
  induction ks generalizing s <;> simp [endsFrom, *]

private theorem get_endsFrom (s : ℕ) (ks : List ℕ) (i : ℕ) (h : i < (endsFrom s ks).length) :
    (endsFrom s ks)[i] = s + (ks.take (i + 1)).sum := by
  induction ks generalizing s i with
  | nil => simp [endsFrom] at h
  | cons k ks ih => cases i <;> simp [endsFrom, ih, Nat.add_assoc]

private theorem ends_eq (P : Composition n) : endsFrom 0 P.blocks =
    List.ofFn (fun i : Fin P.length ↦ (P.boundary i.succ).val) := by
  apply List.ext_getElem
  · simp [length_endsFrom]
  · intro i hi hj
    simp only [get_endsFrom, Nat.zero_add, List.getElem_ofFn]
    rfl

private theorem ends_sorted (P : Composition n) : (endsFrom 0 P.blocks).Pairwise (· < ·) := by
  rw [← List.sortedLT_iff_pairwise, ends_eq, List.sortedLT_ofFn_iff]
  exact fun _ _ h ↦ P.boundary.strictMono (Fin.succ_lt_succ_iff.mpr h)

private theorem mem_ends (P : Composition n) (x : ℕ) : x ∈ endsFrom 0 P.blocks ↔
    ∃ b ∈ P.boundaries, b.val = x ∧ 0 < x := by
  rw [ends_eq, List.mem_ofFn']
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, Finset.mem_map.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩, rfl, ?_⟩
    have h := P.boundary.strictMono (Fin.succ_pos i)
    change (0 : Fin (n + 1)) < P.boundary i.succ
    simpa only [P.boundary_zero] using h
  · rintro ⟨b, hb, rfl, hx⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    change 0 < (P.boundary j).val at hx
    by_cases h : j = 0
    · simp [h] at hx
    · exact ⟨j.pred h, congrArg Fin.val (congrArg P.boundary (Fin.succ_pred j h))⟩

/-- Starting with previous endpoint `s`, return each endpoint minus the previous one in list
order, using natural subtraction. A decrease gives zero; increasing endpoints give block lengths. -/
def gapsFrom (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - s) :: gapsFrom x xs

private theorem gaps_ends (s : ℕ) (ks : List ℕ) : gapsFrom s (endsFrom s ks) = ks := by
  induction ks generalizing s <;> simp [endsFrom, gapsFrom, *]

/-- Compare the two heads and emit the smaller, consuming both on a tie. Stop as soon as one
input is empty; an arbitrary other input can have unconsumed endpoints. For segmentations of the
same positive length `n`, both increasing lists end at `n`, so nothing is discarded. At `n = 0`
both input lists are empty. The cost pair counts head comparisons and cursor advances. -/
def merge : List ℕ → List ℕ → TimeM (ℕ × ℕ) (List ℕ)
  | [], _ | _, [] => pure []
  | x :: xs, y :: ys =>
    match compare x y with
    | .lt => do TimeM.tick (1, 1); List.cons x <$> merge xs (y :: ys)
    | .eq => do TimeM.tick (1, 2); List.cons x <$> merge xs ys
    | .gt => do TimeM.tick (1, 1); List.cons y <$> merge (x :: xs) ys
  termination_by xs ys => xs.length + ys.length

private theorem merge_comparisons (xs ys : List ℕ) :
    (merge xs ys).time.1 = (merge xs ys).ret.length := by
  fun_induction merge <;> simp_all [Nat.add_comm]

private theorem ends_terminal (P : Composition n) (hn : 0 < n) : n ∈ endsFrom 0 P.blocks :=
  (mem_ends P n).mpr ⟨Fin.last n, P.toCompositionAsSet.getLast_mem, rfl, hn⟩

private theorem ends_bounded (P : Composition n) {x : ℕ}
    (hx : x ∈ endsFrom 0 P.blocks) : x ≤ n := by
  obtain ⟨b, _, rfl, _⟩ := (mem_ends P x).mp hx
  exact Nat.lt_succ_iff.mp b.isLt

private def Cofinal (xs ys : List ℕ) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, x ≤ y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, y ≤ x)

private theorem merge_spec (xs ys : List ℕ) (hs : xs.Pairwise (· < ·)) (ht : ys.Pairwise (· < ·))
    (hc : Cofinal xs ys) : (merge xs ys).ret.Pairwise (· < ·) ∧
      (∀ v, v ∈ (merge xs ys).ret ↔ v ∈ xs ∨ v ∈ ys) ∧
        (merge xs ys).time.2 = xs.length + ys.length := by
  fun_induction merge with
  | case1 ys =>
    have he : ys = [] := by cases ys <;> simp_all [Cofinal]; grind
    simp [he]
  | case2 xs _ =>
    have he : xs = [] := by cases xs <;> simp_all [Cofinal]; grind
    simp [he]
  | case3 x xs y ys h ih =>
    have hxy := compare_lt_iff_lt.mp h
    have htail : Cofinal xs (y :: ys) := by
      rcases hc with ⟨hl, hr⟩
      refine ⟨fun v hv ↦ hl v (List.mem_cons_of_mem _ hv), ?_⟩
      intro v hv
      obtain ⟨w, hw, hvw⟩ := hr v hv
      refine ⟨w, ?_, hvw⟩
      grind [List.pairwise_cons]
    obtain ⟨a, b, c⟩ := ih (List.pairwise_cons.mp hs).2 ht htail
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_map, TimeM.time_map, TimeM.time_tick,
      Prod.snd_add, List.pairwise_cons, List.mem_cons, List.length_cons] at *
    grind
  | case4 x xs y ys h ih =>
    have hxy := compare_eq_iff_eq.mp h
    subst y
    have drop (as bs : List ℕ) (ha : (x :: as).Pairwise (· < ·))
        (hab : ∀ v ∈ x :: as, ∃ w ∈ x :: bs, v ≤ w) : ∀ v ∈ as, ∃ w ∈ bs, v ≤ w := by
      intro v hv
      obtain ⟨w, hw, hvw⟩ := hab v (List.mem_cons_of_mem _ hv)
      exact ⟨w, by grind [List.pairwise_cons], hvw⟩
    obtain ⟨a, b, c⟩ := ih (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2
      ⟨drop xs ys hs hc.1, drop ys xs ht hc.2⟩
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_map, TimeM.time_map, TimeM.time_tick,
      Prod.snd_add, List.pairwise_cons, List.mem_cons, List.length_cons] at *
    grind
  | case5 x xs y ys h ih =>
    have hyx := compare_gt_iff_gt.mp h
    have htail : Cofinal (x :: xs) ys := by
      rcases hc with ⟨hl, hr⟩
      refine ⟨?_, fun v hv ↦ hr v (List.mem_cons_of_mem _ hv)⟩
      intro v hv
      obtain ⟨w, hw, hvw⟩ := hl v hv
      refine ⟨w, ?_, hvw⟩
      grind [List.pairwise_cons]
    obtain ⟨a, b, c⟩ := ih hs (List.pairwise_cons.mp ht).2 htail
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_map, TimeM.time_map, TimeM.time_tick,
      Prod.snd_add, List.pairwise_cons, List.mem_cons, List.length_cons] at *
    grind

/-- Scan both compositions' right endpoints, formed by running sums of the block lengths. -/
def scan (P Q : Composition n) : TimeM (ℕ × ℕ) (List ℕ) :=
  merge (endsFrom 0 P.blocks) (endsFrom 0 Q.blocks)

private theorem scan_correct (P Q : Composition n) (hn : 0 < n) :
    (scan P Q).ret = endsFrom 0 (refinement P Q).blocks ∧
      (scan P Q).time.2 = P.length + Q.length := by
  obtain ⟨hs, hm, ha⟩ := merge_spec _ _ (ends_sorted P) (ends_sorted Q)
    ⟨fun _ hx ↦ ⟨n, ends_terminal Q hn, ends_bounded P hx⟩,
      fun _ hy ↦ ⟨n, ends_terminal P hn, ends_bounded Q hy⟩⟩
  refine ⟨hs.eq_of_mem_iff (ends_sorted _) (fun x ↦ ?_), by simpa [length_endsFrom, scan] using ha⟩
  rw [hm, mem_ends, mem_ends, mem_ends, refinement_boundaries]
  simp only [Finset.mem_union]
  grind

/-- For segmentations `P` and `Q` of `n > 0` positions, the gaps from zero through the scanned
right endpoints are, in order, the block lengths induced by the union of their boundaries. -/
theorem scan_gaps (P Q : Composition n) (hn : 0 < n) :
    gapsFrom 0 (scan P Q).ret = (refinement P Q).blocks := by
  rw [(scan_correct P Q hn).1, gaps_ends]

/-- A scan on a nonempty sequence makes one three-way comparison per union block and advances
once per input block. The final shared endpoint saves at least one comparison; zero is not read. -/
theorem scan_cost (P Q : Composition n) (hn : 0 < n) :
    (scan P Q).time.1 = (refinement P Q).length ∧ (scan P Q).time.2 = P.length + Q.length ∧
      (refinement P Q).length ≤ P.length + Q.length - 1 := by
  obtain ⟨he, ha⟩ := scan_correct P Q hn
  refine ⟨(merge_comparisons _ _).trans ((congrArg List.length he).trans (length_endsFrom _ _)),
    ha, ?_⟩
  have htwo : 1 < (P.boundaries ∩ Q.boundaries).card := by
    apply Finset.one_lt_card.mpr
    refine ⟨0, Finset.mem_inter.mpr ⟨P.toCompositionAsSet.zero_mem, Q.toCompositionAsSet.zero_mem⟩,
      Fin.last n, Finset.mem_inter.mpr ⟨P.toCompositionAsSet.getLast_mem,
        Q.toCompositionAsSet.getLast_mem⟩, ?_⟩
    exact fun h ↦ hn.ne (congrArg Fin.val h)
  have hc := Finset.card_union_add_card_inter P.boundaries Q.boundaries
  rw [← refinement_boundaries, card_boundaries_eq_succ_length, card_boundaries_eq_succ_length,
    card_boundaries_eq_succ_length] at hc
  omega

/-- For any natural `n` and list of natural lengths, sum `−x ln x` for `x = k/n` over the
entries `k`, and return that sum paired with the entry count. Division is real and totalized
at zero; a zero weight contributes zero. When `n > 0` and the lengths sum to `n`, the weights
are probabilities and dividing the sum by `ln 2` gives their Shannon entropy in bits. -/
noncomputable def weightedPass (n : ℕ) : List ℕ → TimeM ℕ ℝ
  | [] => pure 0
  | k :: ks => do
    TimeM.tick 1
    (Real.negMulLog ((k : ℝ) / n) + ·) <$> weightedPass n ks

private theorem weighted_spec (n : ℕ) (ks : List ℕ) : weightedPass n ks =
    ⟨(ks.map fun k : ℕ ↦ Real.negMulLog ((k : ℝ) / n)).sum, ks.length⟩ := by
  induction ks <;> apply TimeM.ext <;> simp [weightedPass, *, Nat.add_comm]

/-- Apply `weightedPass` to the scanned gaps and to the block lengths of `P` and `Q`. From
the gap sum subtract each input sum, `Q` first and then `P`, and divide by `ln 2`. Return
these two values and the total entry count of the three passes. For `n > 0` the values are
`H(P | Q)` and `H(Q | P)` for block labels at one uniform position. For `n = 0`, `ret` is
`(0, 0)` and `time` is zero; there is no uniform-position law. Here `time` counts only
`negMulLog` contributions. `scan_cost` counts comparisons and advances separately. Neither
count measures bit complexity. -/
noncomputable def evaluate (P Q : Composition n) : TimeM ℕ (ℝ × ℝ) := do
  let u ← weightedPass n (gapsFrom 0 (scan P Q).ret)
  let p ← weightedPass n P.blocks
  let q ← weightedPass n Q.blocks
  pure ((u - q) / Real.log 2, (u - p) / Real.log 2)

/-- For `P` and `Q` on the same `n > 0` positions, the boundary algorithm returns
`(H(P | Q), H(Q | P))` in bits for the two block labels of one uniform position. Its count is
`kU + kP + kQ`: one `negMulLog` term per block in the union refinement and the two inputs. -/
theorem evaluate_correct [NeZero n] (P Q : Composition n) :
    (evaluate P Q).ret = (conditional P Q, conditional Q P) ∧
    (evaluate P Q).time = (refinement P Q).length + P.length + Q.length := by
  simp only [evaluate, scan_gaps _ _ (NeZero.pos n), TimeM.ret_bind, TimeM.time_bind,
    TimeM.ret_pure, TimeM.time_pure, weighted_spec, add_zero, conditional_eq_sub,
    refinement_comm Q P, entropy_eq_block_sum, sub_div, add_assoc, and_self]

end Cslib.Algorithms.Lean.SegmentationEntropy
