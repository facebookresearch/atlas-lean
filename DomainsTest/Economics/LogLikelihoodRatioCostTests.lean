/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LogLikelihoodRatioCost

/-!
# Tests for experiments and information cost functions

The uninformative experiment, the product and the dilution of experiments, the pseudometric
`d_N` and the axioms, on small examples.
-/

@[expose] public section

namespace DomainsTest.Economics.LogLikelihoodRatioCost

open MeasureTheory Domains.Economics.LogLikelihoodRatioCost
open scoped ENNReal

noncomputable section

/-- The uninformative experiment: one signal realization in every state. -/
def trivial (Θ : Type*) : Experiment.{0} Θ where
  S := Unit
  law _ := Measure.dirac ()
  absolutelyContinuous _ _ := Measure.AbsolutelyContinuous.rfl

/-- An experiment with finitely many signal realizations has finite log-likelihood-ratio moments,
so it belongs to the class `𝓔`. -/
theorem hasFiniteMoments_of_finite {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (μ : Experiment Θ)
    [Finite μ.S] [MeasurableSingletonClass μ.S] : μ.HasFiniteMoments :=
  fun _ _ => Integrable.of_finite

theorem hasFiniteMoments_trivial {Θ : Type*} [Fintype Θ] [DecidableEq Θ] :
    (trivial Θ).HasFiniteMoments := by
  have : Finite (trivial Θ).S := inferInstanceAs (Finite Unit)
  have : MeasurableSingletonClass (trivial Θ).S := inferInstanceAs (MeasurableSingletonClass Unit)
  exact hasFiniteMoments_of_finite (trivial Θ)

/-- Under the uniform prior the signal of the uninformative experiment is the point mass. -/
theorem marginal_trivial {Θ : Type*} [Fintype Θ] [Nonempty Θ] :
    (trivial Θ).marginal = Measure.dirac () := by
  change (Fintype.card Θ : ENNReal)⁻¹ • ∑ _i : Θ, (Measure.dirac () : Measure Unit) = _
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

/-- The posterior after the uninformative signal is the uniform prior. -/
theorem posterior_trivial {Θ : Type*} [Fintype Θ] [Nonempty Θ] (i : Θ) :
    (trivial Θ).posterior () i = 1 / Fintype.card Θ := by
  have h : ((trivial Θ).law i).rnDeriv (trivial Θ).marginal () = 1 := by
    rw [marginal_trivial]
    have h2 : ∀ᵐ x ∂(Measure.dirac ()), (Measure.dirac ()).rnDeriv (Measure.dirac ()) x = 1 :=
      Measure.rnDeriv_self (Measure.dirac () : Measure Unit)
    rw [ae_dirac_eq] at h2
    exact Filter.eventually_pure.mp h2
  simp [Experiment.posterior, h]

/-- The distribution of posteriors of the uninformative experiment is the point mass at the uniform
belief. -/
theorem posteriorLaw_trivial {Θ : Type*} [Fintype Θ] [Nonempty Θ] :
    (trivial Θ).posteriorLaw = Measure.dirac (fun _ => 1 / (Fintype.card Θ : ℝ)) := by
  change Measure.map ((trivial Θ).posterior : Unit → Θ → ℝ) (trivial Θ).marginal = _
  rw [marginal_trivial]
  refine (Measure.map_dirac' (measurable_of_countable _) ()).trans ?_
  congr 1
  funext i
  exact posterior_trivial i

/-- The product experiment has the product measures. -/
theorem prod_law_prod {Θ : Type*} (μ ν : Experiment Θ) (i : Θ) (s : Set μ.S) (t : Set ν.S) :
    (μ.prod ν).law i (s ×ˢ t) = μ.law i s * ν.law i t :=
  Measure.prod_prod s t

/-- A dilution puts the weight `1 - α` on the new realization. -/
theorem dilute_law_new {Θ : Type*} (μ : Experiment Θ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (i : Θ) : (μ.dilute α hα).law i {Sum.inr ()} = ENNReal.ofReal (1 - α) := by
  change (ENNReal.ofReal α • (μ.law i).map Sum.inl +
    ENNReal.ofReal (1 - α) • Measure.dirac (Sum.inr ()) : Measure (μ.S ⊕ Unit)) {Sum.inr ()} = _
  have hm : MeasurableSet ({Sum.inr ()} : Set (μ.S ⊕ Unit)) := by
    simpa [Set.image_singleton] using (MeasurableSet.singleton ()).inr_image (α := μ.S)
  rw [add_apply, smul_apply, smul_apply, Measure.map_apply measurable_inl hm,
    Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  have h0 : (Sum.inl ⁻¹' {Sum.inr ()} : Set μ.S) = ∅ := by
    ext x
    simp
  simp [h0]

/-- A dilution scales the measure of a set of old realizations by `α`. -/
theorem dilute_law_old {Θ : Type*} (μ : Experiment Θ) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (i : Θ) {s : Set μ.S} (hs : MeasurableSet s) :
    (μ.dilute α hα).law i (Sum.inl '' s) = ENNReal.ofReal α * μ.law i s := by
  change (ENNReal.ofReal α • (μ.law i).map Sum.inl +
    ENNReal.ofReal (1 - α) • Measure.dirac (Sum.inr ()) : Measure (μ.S ⊕ Unit))
      (Sum.inl '' s) = _
  rw [add_apply, smul_apply, smul_apply, Measure.map_apply measurable_inl hs.inl_image,
    Measure.dirac_apply' _ hs.inl_image, Set.preimage_image_eq _ Sum.inl_injective]
  simp

/-- The total-variation distance of a measure from itself is zero. -/
theorem tvDist_self {E : Type*} [MeasurableSpace E] (P : Measure E) : tvDist P P = 0 := by
  simp [tvDist]

/-- An experiment is at distance zero from itself. -/
theorem dN_self {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (N : ℕ) (μ : Experiment Θ) :
    Experiment.dN N μ μ = 0 := by
  simp [Experiment.dN, tvDist_self]

/-- Blackwell equivalence is reflexive. -/
theorem blackwellEquiv_refl {Θ : Type*} [Fintype Θ] (μ : Experiment Θ) : μ.BlackwellEquiv μ :=
  ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩

/-- The zero cost satisfies the four axioms, and has the representation with zero coefficients. -/
theorem satisfiesAxioms_zero {Θ : Type*} [Fintype Θ] [DecidableEq Θ] :
    SatisfiesAxioms (fun _ : Experiment Θ => (0 : ℝ)) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
    1, le_rfl, fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ => by simpa using hε⟩⟩

theorem hasLLRRepresentation_zero {Θ : Type*} [Fintype Θ] [DecidableEq Θ] :
    HasLLRRepresentation (fun _ : Experiment Θ => (0 : ℝ)) (fun _ _ => 0) := by
  intro μ _
  simp

end

end DomainsTest.Economics.LogLikelihoodRatioCost
