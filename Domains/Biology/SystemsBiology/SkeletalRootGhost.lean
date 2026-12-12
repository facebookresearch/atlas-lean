/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Barycentric ghost curves for root skeletons -/

@[expose] public section

open Set
open scoped NNReal InnerProductSpace

namespace RootSystemMeasure

/-- If each selected rescaled limb `gᵢ` is `Kᵢ`-Lipschitz on its own depth domain `Dᵢ`, then
its barycentric ghost curve `l ↦ ∑ wᵢ gᵢ(l)` is Lipschitz on the intersection of the domains,
with constant `∑ wᵢ Kᵢ`. The horizontal space is real normed, the family finite, and the weights
nonnegative; the estimate does not require their sum to be one.

Sources: Kim, Pass and Schneider, Definition 3.8 (equation (3-1)),
https://doi.org/10.2140/paa.2020.2.581; the explicit Lipschitz bound is derived here. -/
theorem lipschitzOnWith_ghostCurve {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w K : ι → ℝ≥0) (D : ι → Set ℝ) (g : ι → ℝ → E)
    (hg : ∀ i, LipschitzOnWith (K i) (g i) (D i)) :
    LipschitzOnWith (∑ i, w i * K i) (fun l ↦ ∑ i, (w i : ℝ) • g i l) (⋂ i, D i) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro l hl z hz
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i, ‖(w i : ℝ) • (g i l - g i z)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ((w i : ℝ) * K i) * dist l z := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w i).coe_nonneg, ← dist_eq_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lipschitzOnWith_iff_dist_le_mul.mp (hg i) l
        (mem_iInter.mp hl i) z (mem_iInter.mp hz i)) (w i).coe_nonneg
    _ = _ := by simp [Finset.sum_mul]

/-- For one horizontal layer with finitely many source limbs, a coupling carried almost surely
by the Cartesian product of the limb sets has its barycentric image carried almost surely by
the finite set of weighted sums. This support containment holds for any weights in a real
normed space, independently of optimality and of atom masses. The coordinate joint law may
be any probability measure with the specified almost-sure coordinate supports.

Sources: Kim, Pass and Schneider, discussion following Definition 3.8 in §3A,
https://doi.org/10.2140/paa.2020.2.581; the finite-support pushforward step is derived here. -/
theorem ae_mem_ghost_image {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (w : ι → ℝ) (s : ι → Finset E) (π : MeasureTheory.ProbabilityMeasure (ι → E))
    (hs : ∀ i, ∀ᵐ z ∂(π : MeasureTheory.Measure (ι → E)), z i ∈ s i) :
    ∀ᵐ x ∂((π.map fun z ↦ ∑ i, w i • z i) : MeasureTheory.Measure E),
      x ∈ (fun z : ι → E ↦ ∑ i, w i • z i) '' (Set.univ.pi fun i ↦ (s i : Set E)) := by
  classical
  let G : (ι → E) → E := fun z ↦ ∑ i, w i • z i
  have hG : Measurable G := (by fun_prop : Continuous G).measurable
  have hfin : (Set.univ.pi fun i ↦ (s i : Set E)).Finite :=
    Set.Finite.pi fun i ↦ (s i).finite_toSet
  apply (MeasureTheory.ae_map_iff hG.aemeasurable (hfin.image G).measurableSet).2
  filter_upwards [MeasureTheory.ae_all_iff.mpr hs] with z hz
  exact ⟨z, fun i _ ↦ hz i, rfl⟩

end RootSystemMeasure
