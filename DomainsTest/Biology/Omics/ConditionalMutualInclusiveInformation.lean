/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ConditionalMutualInclusiveInformation
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Tests for the conditional mutual inclusive information (CMI2) model.

* The standard Gaussian density `φ(x) φ(y) ∏ᵢ φ(zᵢ)` on `ℝ × ℝ × ℝ^d`, with `φ` the standard normal
  density, is measurable, positive and normalized, so it is a `JointDensity d` and the decomposition
  applies to it.
* Its joint law is the product of the laws of `X`, `Y` and `Z`, so `X` and `Y` are both independent
  of `Z`: the independence clauses apply, giving `q(y | z) = p(y | z)`, `r(x | z) = p(x | z)` and
  `CMI2 = CMI`. The hypotheses of those clauses are thus satisfiable.
* With `d = 0`, the theorem gives `CMI2` as the mutual information of `X` and `Y`.
-/

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

open Domains.Biology.Omics.ConditionalMutualInclusiveInformation

namespace DomainsTest.Biology.Omics.ConditionalMutualInclusiveInformation

-- The standard normal density.
noncomputable abbrev φ : ℝ → ℝ := gaussianPDFReal 0 1

lemma φ_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero

lemma integral_φ : ∫ x, φ x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma measurable_φ : Measurable φ := measurable_gaussianPDFReal 0 1

lemma measurable_prod_φ (d : ℕ) : Measurable fun z : Fin d → ℝ => ∏ i, φ (z i) :=
  Finset.measurable_prod _ fun i _ => measurable_φ.comp (measurable_pi_apply i)

lemma integral_prod_φ (d : ℕ) : ∫ z : Fin d → ℝ, ∏ i, φ (z i) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (fun _ => φ)]
  simp [integral_φ]

-- The standard Gaussian density on `ℝ × ℝ × ℝ^d`.
noncomputable def gaussianDensity (d : ℕ) : JointDensity d where
  p w := φ w.1 * (φ w.2.1 * ∏ i, φ (w.2.2 i))
  measurable := (measurable_φ.comp measurable_fst).mul
    ((measurable_φ.comp measurable_snd.fst).mul ((measurable_prod_φ d).comp measurable_snd.snd))
  pos w := mul_pos (φ_pos _) (mul_pos (φ_pos _) (Finset.prod_pos fun i _ => φ_pos _))
  integral_eq_one := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x => φ x)
      (fun yz : ℝ × (Fin d → ℝ) => φ yz.1 * ∏ i, φ (yz.2 i)), Measure.volume_eq_prod,
      integral_prod_mul (fun y => φ y) (fun z : Fin d → ℝ => ∏ i, φ (z i)), integral_φ,
      integral_prod_φ, one_mul, one_mul]

/-- The decomposition applies to the Gaussian density: `CMI ≤ CMI2`. -/
example (d : ℕ) : cmi (gaussianDensity d) ≤ cmi2 (gaussianDensity d) :=
  (cmi2_decomposition (gaussianDensity d)).2.1

/-- The decomposition itself, for the Gaussian density. -/
example (d : ℕ) :
    cmi2 (gaussianDensity d) = cmi (gaussianDensity d) + condKLY (gaussianDensity d) / 2 +
      condKLX (gaussianDensity d) / 2 :=
  (cmi2_decomposition (gaussianDensity d)).1

-- The laws of the three coordinates.
noncomputable def lawφ : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (φ x)

noncomputable def lawφd (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.withDensity fun z => ENNReal.ofReal (∏ i, φ (z i))

instance : IsProbabilityMeasure lawφ := by
  refine ⟨?_⟩
  rw [lawφ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1)
      (ae_of_all _ fun x => (φ_pos x).le), integral_φ, ENNReal.ofReal_one]

instance (d : ℕ) : IsProbabilityMeasure (lawφd d) := by
  refine ⟨?_⟩
  have hint : Integrable fun z : Fin d → ℝ => ∏ i, φ (z i) := by
    by_contra h
    have := integral_prod_φ d
    rw [integral_undef h] at this
    exact zero_ne_one this
  rw [lawφd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z => (Finset.prod_pos fun i _ => φ_pos (z i)).le), integral_prod_φ,
    ENNReal.ofReal_one]

-- The joint law of the Gaussian density is the product of the laws of `X`, `Y` and `Z`.
lemma jointLaw_gaussianDensity (d : ℕ) :
    jointLaw (gaussianDensity d) = lawφ.prod (lawφ.prod (lawφd d)) := by
  have hg : Measurable fun z : ℝ × (Fin d → ℝ) =>
      ENNReal.ofReal (φ z.1) * ENNReal.ofReal (∏ i, φ (z.2 i)) :=
    (measurable_φ.comp measurable_fst).ennreal_ofReal.mul
      ((measurable_prod_φ d).comp measurable_snd).ennreal_ofReal
  rw [lawφ, lawφd, prod_withDensity measurable_φ.ennreal_ofReal
      (measurable_prod_φ d).ennreal_ofReal, prod_withDensity measurable_φ.ennreal_ofReal hg,
    jointLaw, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  congr 1
  funext w
  simp only [gaussianDensity]
  rw [ENNReal.ofReal_mul (φ_pos _).le, ENNReal.ofReal_mul (φ_pos _).le]

lemma indepFun_X_Z (d : ℕ) :
    (fun w : ℝ × ℝ × (Fin d → ℝ) => w.1) ⟂ᵢ[jointLaw (gaussianDensity d)] fun w => w.2.2 := by
  rw [jointLaw_gaussianDensity]
  exact indepFun_prod measurable_id measurable_snd

lemma indepFun_Y_Z (d : ℕ) :
    (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw (gaussianDensity d)] fun w => w.2.2 := by
  rw [jointLaw_gaussianDensity, indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
    (by fun_prop)]
  have h1 : (lawφ.prod (lawφ.prod (lawφd d))).map (fun w => (w.2.1, w.2.2)) =
      lawφ.prod (lawφd d) := by
    rw [show (fun w : ℝ × ℝ × (Fin d → ℝ) => (w.2.1, w.2.2)) = Prod.snd from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have h2 : (lawφ.prod (lawφ.prod (lawφd d))).map (fun w => w.2.1) = lawφ := by
    rw [show (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have h3 : (lawφ.prod (lawφ.prod (lawφd d))).map (fun w => w.2.2) = lawφd d := by
    rw [show (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, h2, h3]

/-- Under the Gaussian density `X` and `Y` are independent of `Z`, so `q(y | z) = p(y | z)`. -/
example (d : ℕ) : ∀ᵐ z : Fin d → ℝ, ∀ y,
    q (gaussianDensity d) y z = densYZ (gaussianDensity d) y z / densZ (gaussianDensity d) z :=
  (cmi2_decomposition (gaussianDensity d)).2.2.2.2.2.1 (indepFun_X_Z d)

/-- Under the Gaussian density, `r(x | z) = p(x | z)`. -/
example (d : ℕ) : ∀ᵐ z : Fin d → ℝ, ∀ x,
    r (gaussianDensity d) x z = densXZ (gaussianDensity d) x z / densZ (gaussianDensity d) z :=
  (cmi2_decomposition (gaussianDensity d)).2.2.2.2.2.2.1 (indepFun_Y_Z d)

/-- Under the Gaussian density, `CMI2 = CMI`. -/
example (d : ℕ) : cmi2 (gaussianDensity d) = cmi (gaussianDensity d) :=
  (cmi2_decomposition (gaussianDensity d)).2.2.2.2.2.2.2.1 (indepFun_X_Z d) (indepFun_Y_Z d)

/-- With `Z` absent, `CMI2` is the mutual information of `X` and `Y`. -/
example (P : JointDensity 0) :
    cmi2 P = klDiv ((jointLaw P).map fun w => (w.1, w.2.1))
      (((jointLaw P).map Prod.fst).prod ((jointLaw P).map fun w => w.2.1)) :=
  (cmi2_decomposition P).2.2.2.2.2.2.2.2 rfl

end DomainsTest.Biology.Omics.ConditionalMutualInclusiveInformation
