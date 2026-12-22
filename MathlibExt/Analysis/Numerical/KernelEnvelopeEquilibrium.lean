/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The greatest equilibrium below a finite-kernel envelope

Iterating a nonnegative weighted kernel while clipping each output to its
prescribed envelope produces a decreasing sequence when started at that
envelope. Finite dependency rows allow the coordinate limits to pass through
the update. The limit is the greatest post-fixed state below the envelope,
so a nonzero post-fixed coordinate is an exact obstruction to decay there.
-/

public section

open Filter Topology Function BigOperators

variable {ι : Type*}

/-- Apply one finite kernel step and clip the result coordinatewise from above by `B`. -/
noncomputable def kernelEnvelopeStep (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B u : ι → ℝ) (i : ι) : ℝ :=
  min (B i) (∑ j ∈ s i, w i j * u j)

/-- The clipped update at a coordinate is the minimum of its cap and its weighted row. -/
theorem kernelEnvelopeStep_apply (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B u : ι → ℝ) (i : ι) :
    kernelEnvelopeStep s w B u i = min (B i) (∑ j ∈ s i, w i j * u j) := by
  unfold kernelEnvelopeStep
  rfl

private theorem rowSum_tendsto (s : Finset ι) (w u : ι → ℝ) (v : ℕ → ι → ℝ)
    (hv : ∀ j, Tendsto (fun n ↦ v n j) atTop (𝓝 (u j))) :
    Tendsto (fun n ↦ ∑ j ∈ s, w j * v n j) atTop (𝓝 (∑ j ∈ s, w j * u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using ((hv j).const_mul (w j)).add ih

/-- The iterates from the envelope converge coordinatewise to a fixed state that
bounds every post-fixed state below the envelope, without a contraction hypothesis. -/
theorem exists_greatest_kernel_envelope_equilibrium (s : ι → Finset ι)
    (w : ι → ι → ℝ) (B : ι → ℝ) (hw : ∀ i j, j ∈ s i → 0 ≤ w i j)
    (hB : ∀ i, 0 ≤ B i) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ B i) ∧ kernelEnvelopeStep s w B u = u ∧
      (∀ i, Tendsto (fun n ↦ ((kernelEnvelopeStep s w B)^[n]) B i) atTop (𝓝 (u i))) ∧
      (∀ v : ι → ℝ, (∀ i, v i ≤ B i) → (∀ i, v i ≤ kernelEnvelopeStep s w B v i) →
        ∀ i, v i ≤ u i) := by
  let T := kernelEnvelopeStep s w B
  let v (n : ℕ) := T^[n] B
  have mono : Monotone T := by
    intro a b hab i
    change min (B i) (∑ j ∈ s i, w i j * a j) ≤ min (B i) (∑ j ∈ s i, w i j * b j)
    apply min_le_min le_rfl
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hab j) (hw i j hj)
  have step (n : ℕ) : v (n + 1) = T (v n) := Function.iterate_succ_apply' T n B
  have descending : Antitone v := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero =>
      rw [step]
      intro i
      exact min_le_left _ _
    | succ n ih =>
      calc
        v (n + 1 + 1) = T (v (n + 1)) := step (n + 1)
        _ ≤ T (v n) := mono ih
        _ = v (n + 1) := (step n).symm
  have positive (n : ℕ) (i : ι) : 0 ≤ v n i := by
    induction n generalizing i with
    | zero => exact hB i
    | succ n ih =>
      rw [step]
      change 0 ≤ min (B i) (∑ j ∈ s i, w i j * v n j)
      exact le_min (hB i) (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw i j hj) (ih j))
  let u (i : ι) := ⨅ n : ℕ, v n i
  have below (i : ι) : BddBelow (Set.range (fun n ↦ v n i)) := by
    refine ⟨0, ?_⟩
    intro a ha
    obtain ⟨n, hn⟩ := ha
    rw [← hn]
    exact positive n i
  have limit (i : ι) : Tendsto (fun n ↦ v n i) atTop (𝓝 (u i)) :=
    tendsto_atTop_ciInf (fun _ _ h ↦ descending h i) (below i)
  have fixed : T u = u := by
    funext i
    have row := rowSum_tendsto (s i) (w i) u v limit
    have next : Tendsto (fun n ↦ T (v n) i) atTop (𝓝 (T u i)) :=
      tendsto_const_nhds.min row
    have shift : Tendsto (fun n ↦ v (n + 1) i) atTop (𝓝 (u i)) :=
      (limit i).comp (tendsto_add_atTop_nat 1)
    simp only [step] at shift
    exact tendsto_nhds_unique next shift
  refine ⟨u, fun i ↦ ⟨le_ciInf (fun n ↦ positive n i), ciInf_le (below i) 0⟩, fixed, limit, ?_⟩
  intro z ceiling post i
  have pointwise (n : ℕ) : z ≤ v n := by
    induction n with
    | zero => exact ceiling
    | succ n ih =>
      rw [step]
      exact le_trans post (mono ih)
  exact le_ciInf fun n ↦ pointwise n i

/-- An envelope iterate decays at a coordinate exactly when no nonnegative
post-fixed state below the envelope is positive there. -/
theorem kernel_envelope_decay_iff_postfixed_zero (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B : ι → ℝ) (hw : ∀ i j, j ∈ s i → 0 ≤ w i j) (hB : ∀ i, 0 ≤ B i) (i : ι) :
    Tendsto (fun n ↦ ((kernelEnvelopeStep s w B)^[n]) B i) atTop (𝓝 0) ↔
      ∀ v : ι → ℝ, (∀ j, 0 ≤ v j ∧ v j ≤ B j) →
        (∀ j, v j ≤ kernelEnvelopeStep s w B v j) → v i = 0 := by
  obtain ⟨u, bounds, fixed, limit, greatest⟩ :=
    exists_greatest_kernel_envelope_equilibrium s w B hw hB
  constructor
  · intro decay v bounded post
    have zero := tendsto_nhds_unique (limit i) decay
    have upper := greatest v (fun j ↦ (bounded j).2) post i
    rw [zero] at upper
    exact le_antisymm upper (bounded i).1
  · intro criterion
    have zero : u i = 0 := criterion u bounds (fun j ↦ by rw [fixed])
    simpa only [zero] using limit i
