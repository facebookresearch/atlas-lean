/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MultiplePoissonDirichlet

/-!
# Tests for the multiple Poisson–Dirichlet law

With one class the multiple Poisson–Dirichlet law is the Poisson–Dirichlet law `PD(θ_0)` (the
Dirichlet weight of the only class is `1` almost surely); the law is a probability measure on
families of nonnegative sequences, decreasing in each class, whose entries sum to one.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExtTest.Probability.MultiplePoissonDirichlet

open ProbabilityTheory

/-- **With one class, the multiple Poisson–Dirichlet law is `PD(θ_0)`.** -/
theorem map_eval_zero_multiplePDMeasure (θ : Fin 1 → ℝ) (hθ : ∀ l, 0 < θ l) :
    (multiplePDMeasure θ hθ).map (fun x => x 0) = pdMeasure (θ 0) (hθ 0) := by
  have := isProbabilityMeasure_dirichletMeasure (α := θ ∘ dirichletIndexEquiv 1) fun i => hθ _
  rw [multiplePDMeasure, Measure.map_map (measurable_pi_apply 0) measurable_multiplePDMap]
  have hae : (fun x : Fin 1 → ℕ → ℝ => x 0) ∘ (fun (p : (Fin (1 - 1 + 1) → ℝ) × (Fin 1 → ℕ → ℝ))
      (l : Fin 1) (j : ℕ) => p.1 ((dirichletIndexEquiv 1).symm l) * p.2 l j) =ᵐ[
      (dirichletMeasure (θ ∘ dirichletIndexEquiv 1)).prod
        (Measure.pi fun l => pdMeasure (θ l) (hθ l))] fun p => p.2 0 := by
    have h := Measure.quasiMeasurePreserving_fst.ae
      (μb := dirichletMeasure (θ ∘ dirichletIndexEquiv 1))
      (μa := (dirichletMeasure (θ ∘ dirichletIndexEquiv 1)).prod
        (Measure.pi fun l => pdMeasure (θ l) (hθ l)))
      (ae_dirichletMeasure (θ ∘ dirichletIndexEquiv 1))
    filter_upwards [h] with p hp
    funext j
    have he : (dirichletIndexEquiv 1).symm 0 = 0 := Fin.ext rfl
    have h1 : p.1 ((dirichletIndexEquiv 1).symm 0) = 1 := by
      rw [he]
      simpa using hp.2
    simp [h1]
  rw [Measure.map_congr hae]
  change Measure.map ((fun f : Fin 1 → ℕ → ℝ => f 0) ∘ Prod.snd) _ = _
  rw [← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul]
  have := Measure.pi_map_eval (fun l : Fin 1 => pdMeasure (θ l) (hθ l)) 0
  simpa using this

/-- With two classes, the law is a probability measure on families of nonnegative sequences,
decreasing in each class, whose entries sum to one; in particular the frequencies of the
alleles of class `0` sum to at most one. -/
example (θ : Fin 2 → ℝ) (hθ : ∀ l, 0 < θ l) :
    IsProbabilityMeasure (multiplePDMeasure θ hθ) ∧
      ∀ᵐ x ∂multiplePDMeasure θ hθ, ∑' j, x 0 j ≤ 1 := by
  refine ⟨inferInstance, ?_⟩
  filter_upwards [ae_multiplePDMeasure θ hθ] with x hx
  have h0 : ∀ p : Fin 2 × ℕ, 0 ≤ x p.1 p.2 := fun p => (hx.1 p.1).2 p.2
  have hinj : Function.Injective fun j : ℕ => ((0 : Fin 2), j) := fun a b h => (Prod.mk.inj h).2
  calc ∑' j, x 0 j = ∑' j, (fun p : Fin 2 × ℕ => x p.1 p.2) ((0 : Fin 2), j) := rfl
    _ ≤ ∑' p : Fin 2 × ℕ, x p.1 p.2 := tsum_comp_le_tsum_of_inj hx.2.summable h0 hinj
    _ = 1 := hx.2.tsum_eq

end MathlibExtTest.Probability.MultiplePoissonDirichlet
