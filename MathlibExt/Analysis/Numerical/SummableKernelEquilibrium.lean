/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Equilibrium of a clipped countable kernel

Start from a nonnegative state envelope and clip each weighted update back to
that envelope. Summability of each row evaluated at the envelope suffices for
pointwise convergence to the greatest fixed state in the interval between zero
and the envelope. The bare weights need not be summable and no contraction
bound is required. The proof passes the order estimates for finite partial
sums to the limit.
-/

public section

open Filter Topology Function BigOperators

variable {ι : Type*}

/-- Apply a countable weighted row and clip its output from above by `B`. The
comparison and convergence results use this step only on the interval `[0, B]`. -/
noncomputable def summableKernelStep (read : ι → ℕ → ι) (w : ι → ℕ → ℝ)
    (B u : ι → ℝ) (i : ι) : ℝ :=
  min (B i) (∑' j, w i j * u (read i j))

/-- The clipped update at one coordinate is the minimum of the cap and the row sum. -/
theorem summableKernelStep_apply (read : ι → ℕ → ι) (w : ι → ℕ → ℝ)
    (B u : ι → ℝ) (i : ι) : summableKernelStep read w B u i =
      min (B i) (∑' j, w i j * u (read i j)) := by
  unfold summableKernelStep
  rfl

private theorem weighted_prefix_tendsto (s : Finset ℕ) {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (hv : ∀ j, Tendsto (fun n ↦ v n j) atTop (𝓝 (u j))) :
    Tendsto (fun n ↦ ∑ j ∈ s, v n j) atTop (𝓝 (∑ j ∈ s, u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hv j).add ih

/-- Starting at the envelope, the iterates converge pointwise to the greatest
post-fixed state in `[0, B]`, and that state is fixed. The summability hypothesis
concerns the weighted envelope and is separate for each output coordinate. -/
theorem exists_greatest_summable_kernel_equilibrium (read : ι → ℕ → ι) (w : ι → ℕ → ℝ)
    (B : ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hB : ∀ i, 0 ≤ B i)
    (envelope_sum : ∀ i, Summable (fun j ↦ w i j * B (read i j))) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ B i) ∧ summableKernelStep read w B u = u ∧
      (∀ i, Tendsto (fun n ↦ ((summableKernelStep read w B)^[n]) B i) atTop (𝓝 (u i))) ∧
      (∀ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ B i) → (∀ i, z i ≤ summableKernelStep read w B z i) →
        ∀ i, z i ≤ u i) := by
  let T := summableKernelStep read w B
  let v (n : ℕ) := T^[n] B
  have row_summable (a : ι → ℝ) (inside : ∀ i, 0 ≤ a i ∧ a i ≤ B i) (i : ι) :
      Summable (fun j ↦ w i j * a (read i j)) :=
    (envelope_sum i).of_nonneg_of_le (fun j ↦ mul_nonneg (hw i j) (inside _).1)
      (fun j ↦ mul_le_mul_of_nonneg_left (inside _).2 (hw i j))
  have compare (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B i)
      (hb : ∀ i, 0 ≤ b i ∧ b i ≤ B i) (hab : a ≤ b) : T a ≤ T b := by
    intro i
    change min (B i) (∑' j, w i j * a (read i j)) ≤ min (B i) (∑' j, w i j * b (read i j))
    exact min_le_min_left _ ((row_summable a ha i).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (hab (read i j)) (hw i j)) (row_summable b hb i))
  have step (n : ℕ) : v (n + 1) = T (v n) := Function.iterate_succ_apply' T n B
  have bound (n : ℕ) (i : ι) : 0 ≤ v n i ∧ v n i ≤ B i := by
    induction n generalizing i with
    | zero => exact ⟨hB i, le_rfl⟩
    | succ n ih =>
      rw [step]
      change 0 ≤ min (B i) (∑' j, w i j * v n (read i j)) ∧
        min (B i) (∑' j, w i j * v n (read i j)) ≤ B i
      exact ⟨le_min (hB i) (tsum_nonneg fun j ↦ mul_nonneg (hw i j) (ih _).1), min_le_left _ _⟩
  have descending : Antitone v := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => intro i; exact (bound 1 i).2
    | succ n ih =>
      calc
        v (n + 1 + 1) = T (v (n + 1)) := step (n + 1)
        _ ≤ T (v n) := compare _ _ (bound (n + 1)) (bound n) ih
        _ = v (n + 1) := (step n).symm
  let u (i : ι) := ⨅ n : ℕ, v n i
  have below (i : ι) : BddBelow (Set.range (fun n ↦ v n i)) := by
    refine ⟨0, ?_⟩
    intro a ha
    obtain ⟨n, hn⟩ := ha
    rw [← hn]
    exact (bound n i).1
  have limit (i : ι) : Tendsto (fun n ↦ v n i) atTop (𝓝 (u i)) :=
    tendsto_atTop_ciInf (fun _ _ h ↦ descending h i) (below i)
  have in_box (i : ι) : 0 ≤ u i ∧ u i ≤ B i :=
    ⟨le_ciInf (fun n ↦ (bound n i).1), ciInf_le (below i) 0⟩
  have fixed : T u = u := by
    funext i
    have following : Tendsto (fun n ↦ v (n + 1) i) atTop (𝓝 (u i)) :=
      (limit i).comp (tendsto_add_atTop_nat 1)
    apply le_antisymm
    · apply ge_of_tendsto following
      apply Eventually.of_forall
      intro n
      rw [step]
      exact compare u (v n) in_box (bound n) (fun j ↦ ciInf_le (below j) n) i
    · let row (a : ι → ℝ) (j : ℕ) := w i j * a (read i j)
      let total := ∑' j, row B j
      let prefixSum (a : ι → ℝ) (m : ℕ) := ∑ j ∈ Finset.range m, row a j
      have uniform_tail (n m : ℕ) :
          (∑' j, row (v n) j) ≤ prefixSum (v n) m + (total - prefixSum B m) := by
        have sumV : Summable (row (v n)) := row_summable (v n) (bound n) i
        have sumB : Summable (row B) := envelope_sum i
        have tailV := (summable_nat_add_iff m).mpr sumV
        have tailB := (summable_nat_add_iff m).mpr sumB
        have tail_le := tailV.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (bound n (read i (j + m))).2 (hw i (j + m))) tailB
        have splitV := sumV.sum_add_tsum_nat_add m
        have splitB := sumB.sum_add_tsum_nat_add m
        change prefixSum (v n) m + (∑' j, row (v n) (j + m)) = (∑' j, row (v n) j) at splitV
        change prefixSum B m + (∑' j, row B (j + m)) = total at splitB
        linarith only [splitV, splitB, tail_le]
      have cutoff (m : ℕ) : u i ≤ min (B i) (prefixSum u m + (total - prefixSum B m)) := by
        have prefix_limit : Tendsto (fun n ↦ prefixSum (v n) m) atTop (𝓝 (prefixSum u m)) :=
          weighted_prefix_tendsto _ (fun j ↦ (limit (read i j)).const_mul (w i j))
        apply ge_of_tendsto (tendsto_const_nhds.min (prefix_limit.add_const _))
        apply Eventually.of_forall
        intro n
        calc
          u i ≤ v (n + 1) i := ciInf_le (below i) (n + 1)
          _ = min (B i) (∑' j, row (v n) j) := congrFun (step n) i
          _ ≤ _ := min_le_min_left _ (uniform_tail n m)
      have sumU : Tendsto (prefixSum u) atTop (𝓝 (∑' j, row u j)) :=
        (row_summable u in_box i).hasSum.tendsto_sum_nat
      have sumB : Tendsto (prefixSum B) atTop (𝓝 total) :=
        (envelope_sum i).hasSum.tendsto_sum_nat
      have sums := sumU.add (tendsto_const_nhds.sub sumB :
        Tendsto (fun m ↦ total - prefixSum B m) atTop (𝓝 (total - total)))
      rw [sub_self, add_zero] at sums
      exact ge_of_tendsto (tendsto_const_nhds.min sums) (Eventually.of_forall cutoff)
  refine ⟨u, in_box, fixed, limit, ?_⟩
  intro z hz post i
  have dominated (n : ℕ) : z ≤ v n := by
    induction n with
    | zero => exact fun j ↦ (hz j).2
    | succ n ih =>
      rw [step]
      exact le_trans post (compare z (v n) hz (bound n) ih)
  exact le_ciInf fun n ↦ dominated n i
