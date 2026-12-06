/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalKLDivergence
public import MathlibExt.InformationTheory.MeasureConditionalMutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# Conditional mutual inclusive information (CMI2)

Zhang, Zhao, Hao, Zhao and Chen (2015) measure the association of two genes `X` and `Y` given the
expression `Z` of `d` other genes by the conditional mutual inclusive information. For a positive
joint density `p(x, y, z)` of `(X, Y, Z)` on `ℝ × ℝ × ℝ^d`, deleting the edge `X → Y` of a
regulatory graph replaces `X` in the mechanism of `Y` by an independent copy `X'` with the marginal
law of `X`, which gives the edge-deletion density

  `p_{X → Y}(x, y, z) = p(x, z) ∫ p(y | x', z) p(x') dx'`,

and `p_{Y → X}` symmetrically. Then

  `CMI2(X; Y | Z) = (D_KL(p ‖ p_{X → Y}) + D_KL(p ‖ p_{Y → X})) / 2`.

With `q(y | z) = ∫ p(y | x', z) p(x') dx'` and `r(x | z) = ∫ p(x | y', z) p(y') dy'`, it
decomposes as

  `CMI2(X; Y | Z) = CMI(X; Y | Z) + E_Z D_KL(p(· | Z) ‖ q(· | Z)) / 2
    + E_Z D_KL(p(· | Z) ‖ r(· | Z)) / 2`,

so it is at least the conditional mutual information, equals it when `X` and `Y` are both
independent of `Z`, and is the mutual information of `X` and `Y` when `Z` is absent.

## Main definitions

* `JointDensity d`: a measurable, everywhere positive density `p` on `ℝ × ℝ × (Fin d → ℝ)` with
  respect to Lebesgue measure, with `∫ p = 1`.
* `cmi2 P`: the conditional mutual inclusive information of the density `P`.

## Main results

* `cmi2_decomposition`: the decomposition of `CMI2` and its consequences.

## Implementation notes

The divergences are Mathlib's `InformationTheory.klDiv`, with values in `[0, ∞]`, between the
measures with the given densities, and `CMI(X; Y | Z)` is the repository's measure-theoretic
`InformationTheory.conditionalMutualInformation` of the law of `(Z, (X, Y))`. The marginal and
conditional densities are Bochner integrals and quotients, so they take the junk values `0` for a
non-integrable integrand and `a / 0 = 0`. The decomposition holds in `[0, ∞]` with no assumption
beyond the density being measurable, positive and normalized: after reordering the coordinates as
`((z, y), x)`, the joint law and the law with density `p_{X → Y}` are composition-products of the
laws of `(Z, Y)` with the conditional kernels of `X`, and Mathlib's chain rule
`InformationTheory.klDiv_compProd_eq_add` splits the divergence; the conditional divergence of the
laws of `Y` given `Z` is then the average of the pointwise divergences
(`InformationTheory.klDiv_compProd_eq_lintegral`).

## References

* X. Zhang, J. Zhao, J.-K. Hao, X.-M. Zhao and L. Chen, "Conditional mutual inclusive information
  enables accurate quantification of associations in gene regulatory networks", Nucleic Acids
  Research 43 (2015), e31, Materials and Methods, Eqs. (5)–(8) and Supplementary Data, Eq. (S5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Domains.Biology.Omics.ConditionalMutualInclusiveInformation

variable {d : ℕ}

/-! ### The model -/

/-- **CMI2 model: a positive joint density.** A joint density of two scalar random variables `X`
and `Y` and a random vector `Z` of dimension `d`, with respect to Lebesgue measure on
`ℝ × ℝ × ℝ^d`: a measurable function `p(x, y, z)` with `p(x, y, z) > 0` for every `(x, y, z)` and
`∫ p(x, y, z) d(x, y, z) = 1`. -/
structure JointDensity (d : ℕ) where
  -- The density `p(x, y, z)` of `(X, Y, Z)` with respect to Lebesgue measure.
  p : ℝ × ℝ × (Fin d → ℝ) → ℝ
  measurable : Measurable p
  pos : ∀ w, 0 < p w
  integral_eq_one : ∫ w, p w = 1

variable (P : JointDensity d)

-- The joint law: the measure with density `p` with respect to Lebesgue measure.
noncomputable def jointLaw : Measure (ℝ × ℝ × (Fin d → ℝ)) :=
  volume.withDensity fun w => ENNReal.ofReal (P.p w)

lemma JointDensity.integrable : Integrable P.p := by
  by_contra h
  have h1 := P.integral_eq_one
  rw [integral_undef h] at h1
  exact zero_ne_one h1

lemma JointDensity.nonneg (w : ℝ × ℝ × (Fin d → ℝ)) : 0 ≤ P.p w := (P.pos w).le

instance : IsProbabilityMeasure (jointLaw P) := by
  refine ⟨?_⟩
  rw [jointLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal P.integrable (ae_of_all _ P.nonneg),
    P.integral_eq_one, ENNReal.ofReal_one]

-- The marginal density `p(x, z) = ∫ p(x, y, z) dy`.
noncomputable def densXZ (x : ℝ) (z : Fin d → ℝ) : ℝ := ∫ y, P.p (x, y, z)

-- The marginal density `p(y, z) = ∫ p(x, y, z) dx`.
noncomputable def densYZ (y : ℝ) (z : Fin d → ℝ) : ℝ := ∫ x, P.p (x, y, z)

-- The marginal density `p(z) = ∫ p(x, y, z) d(x, y)`.
noncomputable def densZ (z : Fin d → ℝ) : ℝ := ∫ xy : ℝ × ℝ, P.p (xy.1, xy.2, z)

-- The marginal density `p(x) = ∫ p(x, y, z) d(y, z)`.
noncomputable def densX (x : ℝ) : ℝ := ∫ yz : ℝ × (Fin d → ℝ), P.p (x, yz)

-- The marginal density `p(y) = ∫ p(x, y, z) d(x, z)`.
noncomputable def densY (y : ℝ) : ℝ := ∫ xz : ℝ × (Fin d → ℝ), P.p (xz.1, y, xz.2)

-- `q(y | z) = ∫ p(y | x', z) p(x') dx'`, where `p(y | x', z) = p(x', y, z) / p(x', z)`.
noncomputable def q (y : ℝ) (z : Fin d → ℝ) : ℝ :=
  ∫ x', P.p (x', y, z) / densXZ P x' z * densX P x'

-- `r(x | z) = ∫ p(x | y', z) p(y') dy'`, where `p(x | y', z) = p(x, y', z) / p(y', z)`.
noncomputable def r (x : ℝ) (z : Fin d → ℝ) : ℝ :=
  ∫ y', P.p (x, y', z) / densYZ P y' z * densY P y'

-- The edge-deletion density `p_{X → Y}(x, y, z) = p(x, z) q(y | z)`.
noncomputable def edgeDeletionDensityXY (w : ℝ × ℝ × (Fin d → ℝ)) : ℝ :=
  densXZ P w.1 w.2.2 * q P w.2.1 w.2.2

-- The edge-deletion density `p_{Y → X}(x, y, z) = p(y, z) r(x | z)`.
noncomputable def edgeDeletionDensityYX (w : ℝ × ℝ × (Fin d → ℝ)) : ℝ :=
  densYZ P w.2.1 w.2.2 * r P w.1 w.2.2

/-- **CMI2 model: conditional mutual inclusive information.** Let `p` be a positive joint density
of `(X, Y, Z)` on `ℝ × ℝ × ℝ^d` (`JointDensity`), with marginal densities
`p(x, z) = ∫ p(x, y, z) dy`, `p(y, z) = ∫ p(x, y, z) dx`, `p(x) = ∫ p(x, y, z) d(y, z)` and
`p(y) = ∫ p(x, y, z) d(x, z)`, and conditional densities `p(y | x, z) = p(x, y, z) / p(x, z)` and
`p(x | y, z) = p(x, y, z) / p(y, z)`; integrals are Bochner integrals against Lebesgue measure,
which vanish on non-integrable integrands, and `a / 0 = 0`. The edge-deletion densities are

  `p_{X → Y}(x, y, z) = p(x, z) ∫ p(y | x', z) p(x') dx'`,
  `p_{Y → X}(x, y, z) = p(y, z) ∫ p(x | y', z) p(y') dy'`,

and the conditional mutual inclusive information is

  `CMI2(X; Y | Z) = (D_KL(p ‖ p_{X → Y}) + D_KL(p ‖ p_{Y → X})) / 2 ∈ [0, ∞]`,

where `D_KL` is Mathlib's Kullback–Leibler divergence `InformationTheory.klDiv`, in nats, of the
measures with these densities with respect to Lebesgue measure. Its order is the dimension `d`.

Source: X. Zhang, J. Zhao, J.-K. Hao, X.-M. Zhao and L. Chen, "Conditional mutual inclusive
information enables accurate quantification of associations in gene regulatory networks", Nucleic
Acids Research 43 (2015), e31, Materials and Methods, Eqs. (5)–(7). -/
noncomputable def cmi2 : ℝ≥0∞ :=
  (klDiv (jointLaw P) (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)) +
    klDiv (jointLaw P) (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityYX P w))) /
    2

-- `CMI(X; Y | Z)`: the conditional mutual information of the law of `(Z, (X, Y))`.
noncomputable def cmi : ℝ≥0∞ :=
  conditionalMutualInformation ((jointLaw P).map fun w => (w.2.2, (w.1, w.2.1)))

-- The law of `Z`.
noncomputable def lawZ : Measure (Fin d → ℝ) := (jointLaw P).map fun w => w.2.2

-- `E_Z D_KL(p(· | Z) ‖ q(· | Z))`, the conditional densities taken in `y`.
noncomputable def condKLY : ℝ≥0∞ :=
  ∫⁻ z, klDiv (volume.withDensity fun y => ENNReal.ofReal (densYZ P y z / densZ P z))
    (volume.withDensity fun y => ENNReal.ofReal (q P y z)) ∂(lawZ P)

-- `E_Z D_KL(p(· | Z) ‖ r(· | Z))`, the conditional densities taken in `x`.
noncomputable def condKLX : ℝ≥0∞ :=
  ∫⁻ z, klDiv (volume.withDensity fun x => ENNReal.ofReal (densXZ P x z / densZ P z))
    (volume.withDensity fun x => ENNReal.ofReal (r P x z)) ∂(lawZ P)

/-! ### Rearranging the coordinates -/

-- `(x, (y, z)) ↦ ((z, y), x)`.
noncomputable def eZYX : ℝ × ℝ × (Fin d → ℝ) ≃ᵐ ((Fin d → ℝ) × ℝ) × ℝ :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ))

-- `(x, (y, z)) ↦ (z, (x, y))`.
noncomputable def eZXY : ℝ × ℝ × (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × ℝ × ℝ :=
  MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm

-- `(x, (y, z)) ↦ (y, (x, z))`.
noncomputable def swapXY : ℝ × ℝ × (Fin d → ℝ) ≃ᵐ ℝ × ℝ × (Fin d → ℝ) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc)

@[simp] lemma eZYX_apply (w : ℝ × ℝ × (Fin d → ℝ)) : eZYX w = ((w.2.2, w.2.1), w.1) := rfl

@[simp] lemma eZYX_symm_apply (v : ((Fin d → ℝ) × ℝ) × ℝ) :
    eZYX.symm v = (v.2, v.1.2, v.1.1) := rfl

@[simp] lemma eZXY_apply (w : ℝ × ℝ × (Fin d → ℝ)) : eZXY w = (w.2.2, w.1, w.2.1) := rfl

@[simp] lemma eZXY_symm_apply (v : (Fin d → ℝ) × ℝ × ℝ) :
    eZXY.symm v = (v.2.1, v.2.2, v.1) := rfl

@[simp] lemma swapXY_apply (w : ℝ × ℝ × (Fin d → ℝ)) : swapXY w = (w.2.1, w.1, w.2.2) := rfl

@[simp] lemma swapXY_symm_apply (w : ℝ × ℝ × (Fin d → ℝ)) :
    swapXY.symm w = (w.2.1, w.1, w.2.2) := rfl

lemma measurePreserving_eZYX : MeasurePreserving (eZYX (d := d)) volume volume :=
  ((Measure.measurePreserving_swap).prod (MeasurePreserving.id volume)).comp
    Measure.measurePreserving_swap

lemma measurePreserving_eZXY : MeasurePreserving (eZXY (d := d)) volume volume :=
  Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc volume volume volume).symm

lemma measurePreserving_swapXY : MeasurePreserving (swapXY (d := d)) volume volume :=
  (measurePreserving_prodAssoc volume volume volume).comp
    (((Measure.measurePreserving_swap).prod (MeasurePreserving.id volume)).comp
      (measurePreserving_prodAssoc volume volume volume).symm)

-- The density obtained by exchanging `x` and `y`.
noncomputable def JointDensity.swap : JointDensity d where
  p w := P.p (w.2.1, w.1, w.2.2)
  measurable := P.measurable.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk
    measurable_snd.snd))
  pos w := P.pos _
  integral_eq_one := by
    rw [← P.integral_eq_one]
    exact measurePreserving_swapXY.integral_comp' P.p

/-! ### Elementary properties of the marginal densities -/

section Basic

lemma densXZ_nonneg (x : ℝ) (z : Fin d → ℝ) : 0 ≤ densXZ P x z :=
  integral_nonneg fun _ => P.nonneg _

lemma densYZ_nonneg (y : ℝ) (z : Fin d → ℝ) : 0 ≤ densYZ P y z :=
  integral_nonneg fun _ => P.nonneg _

lemma densZ_nonneg (z : Fin d → ℝ) : 0 ≤ densZ P z :=
  integral_nonneg fun _ => P.nonneg _

lemma densX_nonneg (x : ℝ) : 0 ≤ densX P x :=
  integral_nonneg fun _ => P.nonneg _

lemma densY_nonneg (y : ℝ) : 0 ≤ densY P y :=
  integral_nonneg fun _ => P.nonneg _

lemma q_nonneg (y : ℝ) (z : Fin d → ℝ) : 0 ≤ q P y z :=
  integral_nonneg fun _ =>
    mul_nonneg (div_nonneg (P.nonneg _) (densXZ_nonneg P _ _)) (densX_nonneg P _)

lemma r_nonneg (x : ℝ) (z : Fin d → ℝ) : 0 ≤ r P x z :=
  integral_nonneg fun _ =>
    mul_nonneg (div_nonneg (P.nonneg _) (densYZ_nonneg P _ _)) (densY_nonneg P _)

lemma measurable_densXZ : Measurable fun xz : ℝ × (Fin d → ℝ) => densXZ P xz.1 xz.2 := by
  have hf : StronglyMeasurable fun v : (ℝ × (Fin d → ℝ)) × ℝ => P.p (v.1.1, v.2, v.1.2) :=
    (P.measurable.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk
      measurable_fst.snd))).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

lemma measurable_densYZ : Measurable fun yz : ℝ × (Fin d → ℝ) => densYZ P yz.1 yz.2 := by
  have hf : StronglyMeasurable fun v : (ℝ × (Fin d → ℝ)) × ℝ => P.p (v.2, v.1.1, v.1.2) :=
    (P.measurable.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk
      measurable_fst.snd))).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

lemma measurable_densZ : Measurable (densZ P) := by
  have hf : StronglyMeasurable fun v : (Fin d → ℝ) × ℝ × ℝ => P.p (v.2.1, v.2.2, v.1) :=
    (P.measurable.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
      measurable_fst))).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

lemma measurable_densX : Measurable (densX P) :=
  P.measurable.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_densY : Measurable (densY P) := by
  have hf : StronglyMeasurable fun v : ℝ × ℝ × (Fin d → ℝ) => P.p (v.2.1, v.1, v.2.2) :=
    (P.measurable.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk
      measurable_snd.snd))).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

lemma measurable_q : Measurable fun yz : ℝ × (Fin d → ℝ) => q P yz.1 yz.2 := by
  have hf : StronglyMeasurable fun v : (ℝ × (Fin d → ℝ)) × ℝ =>
      P.p (v.2, v.1.1, v.1.2) / densXZ P v.2 v.1.2 * densX P v.2 := by
    refine Measurable.stronglyMeasurable ?_
    refine ((P.measurable.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk
      measurable_fst.snd))).div ((measurable_densXZ P).comp (measurable_snd.prodMk
      measurable_fst.snd))).mul ((measurable_densX P).comp measurable_snd)
  exact hf.integral_prod_right'.measurable

lemma measurable_r : Measurable fun xz : ℝ × (Fin d → ℝ) => r P xz.1 xz.2 := by
  have hf : StronglyMeasurable fun v : (ℝ × (Fin d → ℝ)) × ℝ =>
      P.p (v.1.1, v.2, v.1.2) / densYZ P v.2 v.1.2 * densY P v.2 := by
    refine Measurable.stronglyMeasurable ?_
    refine ((P.measurable.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk
      measurable_fst.snd))).div ((measurable_densYZ P).comp (measurable_snd.prodMk
      measurable_fst.snd))).mul ((measurable_densY P).comp measurable_snd)
  exact hf.integral_prod_right'.measurable

-- The rearranged densities are integrable.
lemma integrable_comp_eZYX_symm :
    Integrable fun v : ((Fin d → ℝ) × ℝ) × ℝ => P.p (v.2, v.1.2, v.1.1) :=
  (measurePreserving_eZYX.symm.integrable_comp_emb eZYX.symm.measurableEmbedding).mpr
    P.integrable

lemma integrable_comp_eZXY_symm :
    Integrable fun v : (Fin d → ℝ) × ℝ × ℝ => P.p (v.2.1, v.2.2, v.1) :=
  (measurePreserving_eZXY.symm.integrable_comp_emb eZXY.symm.measurableEmbedding).mpr
    P.integrable

-- Almost every section of the density in `x` is integrable.
lemma ae_integrable_sectionX :
    ∀ᵐ zy : (Fin d → ℝ) × ℝ, Integrable fun x => P.p (x, zy.2, zy.1) :=
  (integrable_comp_eZYX_symm P).prod_right_ae

-- Almost every section of the density in `y` is integrable.
lemma ae_integrable_sectionY :
    ∀ᵐ zx : (Fin d → ℝ) × ℝ, Integrable fun y => P.p (zx.2, y, zx.1) :=
  ae_integrable_sectionX P.swap

-- Almost every section of the density in `(x, y)` is integrable.
lemma ae_integrable_sectionXY :
    ∀ᵐ z : Fin d → ℝ, Integrable fun xy : ℝ × ℝ => P.p (xy.1, xy.2, z) :=
  (integrable_comp_eZXY_symm P).prod_right_ae

-- A positive integrable function has a positive integral.
private lemma integral_pos_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {f : α → ℝ} (hf : Integrable f μ) (hpos : ∀ a, 0 < f a) : 0 < ∫ a, f a ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun a => (hpos a).le) hf]
  have hsupp : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun a => (hpos a).ne'
  rw [hsupp, pos_iff_ne_zero, Measure.measure_univ_ne_zero]
  exact NeZero.ne μ

lemma densYZ_pos {y : ℝ} {z : Fin d → ℝ} (h : Integrable fun x => P.p (x, y, z)) :
    0 < densYZ P y z :=
  integral_pos_of_integrable h fun _ => P.pos _

lemma densXZ_pos {x : ℝ} {z : Fin d → ℝ} (h : Integrable fun y => P.p (x, y, z)) :
    0 < densXZ P x z :=
  integral_pos_of_integrable h fun _ => P.pos _

lemma densZ_pos {z : Fin d → ℝ} (h : Integrable fun xy : ℝ × ℝ => P.p (xy.1, xy.2, z)) :
    0 < densZ P z :=
  integral_pos_of_integrable h fun _ => P.pos _

-- On almost every `z`, `p(x, z)` is an integrable function of `x` with integral `p(z)`.
lemma ae_integral_densXZ :
    ∀ᵐ z : Fin d → ℝ, Integrable (fun x => densXZ P x z) ∧
      ∫ x, densXZ P x z = densZ P z ∧ 0 < densZ P z := by
  filter_upwards [ae_integrable_sectionXY P] with z hz
  exact ⟨hz.integral_prod_left, (integral_prod _ hz).symm, densZ_pos P hz⟩

-- On almost every `z`, `p(y, z)` is an integrable function of `y` with integral `p(z)`.
lemma ae_integral_densYZ :
    ∀ᵐ z : Fin d → ℝ, Integrable (fun y => densYZ P y z) ∧
      ∫ y, densYZ P y z = densZ P z ∧ 0 < densZ P z := by
  filter_upwards [ae_integrable_sectionXY P] with z hz
  exact ⟨hz.integral_prod_right, (integral_prod_symm _ hz).symm, densZ_pos P hz⟩

end Basic

/-! ### The laws as measures with density -/

section Laws

lemma map_withDensity_eZYX (f : ℝ × ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    (volume.withDensity f).map eZYX =
      volume.withDensity fun v : ((Fin d → ℝ) × ℝ) × ℝ => f (v.2, v.1.2, v.1.1) := by
  rw [MetaMathlibExt.map_withDensity_measurableEquiv, measurePreserving_eZYX.map_eq]
  rfl

lemma map_withDensity_eZXY (f : ℝ × ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    (volume.withDensity f).map eZXY =
      volume.withDensity fun v : (Fin d → ℝ) × ℝ × ℝ => f (v.2.1, v.2.2, v.1) := by
  rw [MetaMathlibExt.map_withDensity_measurableEquiv, measurePreserving_eZXY.map_eq]
  rfl

lemma map_withDensity_swapXY (f : ℝ × ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    (volume.withDensity f).map swapXY =
      volume.withDensity fun w : ℝ × ℝ × (Fin d → ℝ) => f (w.2.1, w.1, w.2.2) := by
  rw [MetaMathlibExt.map_withDensity_measurableEquiv, measurePreserving_swapXY.map_eq]
  rfl

/-- Let `μ` and `ν` be s-finite measures on measurable spaces `α` and `β`. For a measurable
nonnegative `F : α × β → ℝ` such that `b ↦ F (a, b)` is `ν`-integrable for `μ`-almost every `a`,
the first marginal of `(μ.prod ν).withDensity (ofReal ∘ F)` is the measure
with density `a ↦ ofReal (∫ F (a, b) ∂ν)` with respect to `μ`. -/
private lemma map_fst_withDensity_ofReal_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] {F : α × β → ℝ}
    (hF : Measurable F) (hF0 : ∀ v, 0 ≤ F v) (hint : ∀ᵐ a ∂μ, Integrable (fun b => F (a, b)) ν) :
    ((μ.prod ν).withDensity fun v => ENNReal.ofReal (F v)).map Prod.fst =
      μ.withDensity fun a => ENNReal.ofReal (∫ b, F (a, b) ∂ν) := by
  rw [Measure.map_fst_withDensity_prod μ ν hF.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [hint] with a ha
  exact (ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun b => hF0 (a, b))).symm

lemma lawZ_eq : lawZ P = volume.withDensity fun z => ENNReal.ofReal (densZ P z) := by
  have hmap : lawZ P = ((jointLaw P).map eZXY).map Prod.fst :=
    (Measure.map_map (μ := jointLaw P) measurable_fst eZXY.measurable).symm
  have hF : Measurable fun v : (Fin d → ℝ) × ℝ × ℝ => P.p (v.2.1, v.2.2, v.1) :=
    P.measurable.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  rw [hmap, jointLaw, map_withDensity_eZXY, Measure.volume_eq_prod]
  exact map_fst_withDensity_ofReal_prod _ _ hF (fun _ => P.nonneg _) (ae_integrable_sectionXY P)

instance : IsProbabilityMeasure (lawZ P) := by
  unfold lawZ
  infer_instance

-- A nonnegative integrable function divided by its positive integral has total mass one.
private lemma lintegral_ofReal_div_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : ∀ a, 0 ≤ f a) (hpos : 0 < ∫ a, f a ∂μ) :
    ∫⁻ a, ENNReal.ofReal (f a / ∫ a, f a ∂μ) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.div_const _)
    (ae_of_all _ fun a => div_nonneg (hf0 a) hpos.le), integral_div, div_self hpos.ne',
    ENNReal.ofReal_one]

lemma lintegral_ofReal_densX : ∫⁻ x, ENNReal.ofReal (densX P x) = 1 := by
  have h := integral_prod _ P.integrable
  rw [← Measure.volume_eq_prod] at h
  calc ∫⁻ x, ENNReal.ofReal (densX P x) = ENNReal.ofReal (∫ x, densX P x) :=
        (ofReal_integral_eq_lintegral_ofReal P.integrable.integral_prod_left
          (ae_of_all _ (densX_nonneg P))).symm
    _ = ENNReal.ofReal (∫ w, P.p w) := congrArg ENNReal.ofReal h.symm
    _ = 1 := by rw [P.integral_eq_one, ENNReal.ofReal_one]

-- On almost every `z`, `q(· | z)` is a probability density.
lemma ae_lintegral_q_eq_one : ∀ᵐ z : Fin d → ℝ, ∫⁻ y, ENNReal.ofReal (q P y z) = 1 := by
  have h1 : ∀ᵐ z : Fin d → ℝ, ∀ᵐ x : ℝ, Integrable fun y => P.p (x, y, z) :=
    Measure.ae_ae_of_ae_prod (ae_integrable_sectionY P)
  filter_upwards [h1] with z hz
  set h : ℝ → ℝ → ℝ := fun x y => P.p (x, y, z) / densXZ P x z * densX P x with hh
  have h_nonneg : ∀ x y, 0 ≤ h x y := fun x y =>
    mul_nonneg (div_nonneg (P.nonneg _) (densXZ_nonneg P _ _)) (densX_nonneg P _)
  have h_meas : Measurable (Function.uncurry h) :=
    ((P.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk
      measurable_const))).div ((measurable_densXZ P).comp (measurable_fst.prodMk
      measurable_const))).mul ((measurable_densX P).comp measurable_fst)
  have hinner : ∀ᵐ x : ℝ, ∫⁻ y, ENNReal.ofReal (h x y) = ENNReal.ofReal (densX P x) := by
    filter_upwards [hz] with x hx
    have hpos := densXZ_pos P hx
    calc ∫⁻ y, ENNReal.ofReal (h x y)
        = ∫⁻ y, ENNReal.ofReal (P.p (x, y, z) / densXZ P x z) * ENNReal.ofReal (densX P x) := by
          refine lintegral_congr fun y => ?_
          rw [hh, ENNReal.ofReal_mul (div_nonneg (P.nonneg _) (densXZ_nonneg P _ _))]
      _ = (∫⁻ y, ENNReal.ofReal (P.p (x, y, z) / densXZ P x z)) * ENNReal.ofReal (densX P x) :=
          lintegral_mul_const _ ((P.measurable.comp (measurable_const.prodMk
            (measurable_id.prodMk measurable_const))).div_const _).ennreal_ofReal
      _ = ENNReal.ofReal (densX P x) := by
          rw [show (∫⁻ y, ENNReal.ofReal (P.p (x, y, z) / densXZ P x z)) = 1 from
            lintegral_ofReal_div_integral hx (fun _ => P.nonneg _) hpos, one_mul]
  have hT : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (h x y) = 1 := by
    rw [← lintegral_lintegral_swap h_meas.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae hinner, lintegral_ofReal_densX]
  have hint : ∀ᵐ y : ℝ, Integrable fun x => h x y := by
    have hfin : ∀ᵐ y : ℝ, ∫⁻ x, ENNReal.ofReal (h x y) < ∞ :=
      ae_lt_top h_meas.ennreal_ofReal.lintegral_prod_left' (by rw [hT]; exact ENNReal.one_ne_top)
    filter_upwards [hfin] with y hy
    exact ⟨(h_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => h_nonneg x y)).mpr hy⟩
  calc ∫⁻ y, ENNReal.ofReal (q P y z) = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (h x y) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hint] with y hy
        exact ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun x => h_nonneg x y)
    _ = 1 := hT

end Laws

/-! ### The divergence from `p` to `p_{X → Y}` -/

section EdgeDeletion

-- The law with density `p(x, z) p(y, z) / p(z)`, under which `X` and `Y` are independent given
-- `Z` with the conditional laws of `p`.
noncomputable def ciLaw : Measure (ℝ × ℝ × (Fin d → ℝ)) :=
  volume.withDensity fun w =>
    ENNReal.ofReal (densXZ P w.1 w.2.2 * densYZ P w.2.1 w.2.2 / densZ P w.2.2)

-- A measure with density composed with a Markov kernel that agrees almost everywhere with a
-- density kernel.
private lemma compProd_eq_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] {F : α → ℝ≥0∞} (hF : Measurable F)
    {G : α → β → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) (hG_top : ∀ a b, G a b ≠ ∞)
    (κ : Kernel α β) [IsMarkovKernel κ] (hκ : ∀ a, ∫⁻ b, G a b ∂ν = 1 → κ a = ν.withDensity (G a))
    (hnorm : ∀ᵐ a ∂μ, ∫⁻ b, G a b ∂ν = 1) {H : α × β → ℝ≥0∞}
    (hH : H =ᵐ[μ.prod ν] fun v => F v.1 * G v.1 v.2) :
    (μ.withDensity F) ⊗ₘ κ = (μ.prod ν).withDensity H := by
  rw [Measure.withDensity_compProd_eq_withDensity_prod μ ν hF hG hG_top κ ?_]
  · exact withDensity_congr_ae hH.symm
  · filter_upwards [(withDensity_absolutelyContinuous μ F).ae_le hnorm] with a ha
    exact hκ a ha

lemma ae_densZ_pos : ∀ᵐ z : Fin d → ℝ, 0 < densZ P z := by
  filter_upwards [ae_integral_densXZ P] with z h
  exact h.2.2

-- `KL(p ‖ p_{X → Y}) = KL(p ‖ p(x, z) p(y, z) / p(z)) + E_Z KL(p(· | Z) ‖ q(· | Z))`, together
-- with the finiteness of the two laws on the right of the divergences.
theorem klDiv_edgeDeletionXY_aux :
    IsProbabilityMeasure
        (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)) ∧
      IsProbabilityMeasure (ciLaw P) ∧
      klDiv (jointLaw P) (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)) =
        klDiv (jointLaw P) (ciLaw P) + condKLY P := by
  -- the four density kernels
  have hG₁ : Measurable (Function.uncurry fun (zy : (Fin d → ℝ) × ℝ) (x : ℝ) =>
      ENNReal.ofReal (P.p (x, zy.2, zy.1) / densYZ P zy.2 zy.1)) :=
    ((P.measurable.comp (measurable_snd.prodMk (measurable_fst.snd.prodMk
      measurable_fst.fst))).div ((measurable_densYZ P).comp (measurable_fst.snd.prodMk
      measurable_fst.fst))).ennreal_ofReal
  have hG₂ : Measurable (Function.uncurry fun (zy : (Fin d → ℝ) × ℝ) (x : ℝ) =>
      ENNReal.ofReal (densXZ P x zy.1 / densZ P zy.1)) :=
    (((measurable_densXZ P).comp (measurable_snd.prodMk measurable_fst.fst)).div
      ((measurable_densZ P).comp measurable_fst.fst)).ennreal_ofReal
  have hG₃ : Measurable (Function.uncurry fun (z : Fin d → ℝ) (y : ℝ) =>
      ENNReal.ofReal (densYZ P y z / densZ P z)) :=
    (((measurable_densYZ P).comp (measurable_snd.prodMk measurable_fst)).div
      ((measurable_densZ P).comp measurable_fst)).ennreal_ofReal
  have hG₄ : Measurable (Function.uncurry fun (z : Fin d → ℝ) (y : ℝ) =>
      ENNReal.ofReal (q P y z)) :=
    ((measurable_q P).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
  obtain ⟨κ₁, _, hκ₁⟩ := Kernel.exists_isMarkovKernel_eq_withDensity (volume : Measure ℝ) hG₁
  obtain ⟨κ₂, _, hκ₂⟩ := Kernel.exists_isMarkovKernel_eq_withDensity (volume : Measure ℝ) hG₂
  obtain ⟨κ₃, _, hκ₃⟩ := Kernel.exists_isMarkovKernel_eq_withDensity (volume : Measure ℝ) hG₃
  obtain ⟨κ₄, _, hκ₄⟩ := Kernel.exists_isMarkovKernel_eq_withDensity (volume : Measure ℝ) hG₄
  -- the densities that are normalized almost everywhere
  have hn₁ : ∀ᵐ zy : (Fin d → ℝ) × ℝ,
      ∫⁻ x, ENNReal.ofReal (P.p (x, zy.2, zy.1) / densYZ P zy.2 zy.1) = 1 := by
    filter_upwards [ae_integrable_sectionX P] with zy h
    exact lintegral_ofReal_div_integral h (fun _ => P.nonneg _) (densYZ_pos P h)
  have hn₂z : ∀ᵐ z : Fin d → ℝ, ∫⁻ x, ENNReal.ofReal (densXZ P x z / densZ P z) = 1 := by
    filter_upwards [ae_integral_densXZ P] with z ⟨hi, he, hpos⟩
    rw [← he] at hpos ⊢
    exact lintegral_ofReal_div_integral hi (fun x => densXZ_nonneg P x z) hpos
  have hn₂ : ∀ᵐ zy : (Fin d → ℝ) × ℝ,
      ∫⁻ x, ENNReal.ofReal (densXZ P x zy.1 / densZ P zy.1) = 1 :=
    Measure.quasiMeasurePreserving_fst.ae hn₂z
  have hn₃ : ∀ᵐ z : Fin d → ℝ, ∫⁻ y, ENNReal.ofReal (densYZ P y z / densZ P z) = 1 := by
    filter_upwards [ae_integral_densYZ P] with z ⟨hi, he, hpos⟩
    rw [← he] at hpos ⊢
    exact lintegral_ofReal_div_integral hi (fun y => densYZ_nonneg P y z) hpos
  have hn₄ := ae_lintegral_q_eq_one P
  -- the measures of `(Z, Y)` and of `Z`
  set A : Measure ((Fin d → ℝ) × ℝ) :=
    volume.withDensity fun zy => ENNReal.ofReal (densYZ P zy.2 zy.1) with hA_def
  set B : Measure ((Fin d → ℝ) × ℝ) :=
    volume.withDensity fun zy => ENNReal.ofReal (densZ P zy.1 * q P zy.2 zy.1) with hB_def
  set C : Measure (Fin d → ℝ) := volume.withDensity fun z => ENNReal.ofReal (densZ P z)
    with hC_def
  have hC : lawZ P = C := lawZ_eq P
  have hmA : Measurable fun zy : (Fin d → ℝ) × ℝ => ENNReal.ofReal (densYZ P zy.2 zy.1) :=
    ((measurable_densYZ P).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
  have hmB : Measurable fun zy : (Fin d → ℝ) × ℝ =>
      ENNReal.ofReal (densZ P zy.1 * q P zy.2 zy.1) :=
    (((measurable_densZ P).comp measurable_fst).mul
      ((measurable_q P).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  have hmC : Measurable fun z : Fin d → ℝ => ENNReal.ofReal (densZ P z) :=
    (measurable_densZ P).ennreal_ofReal
  -- the composition-products
  have hA : (jointLaw P).map eZYX = A ⊗ₘ κ₁ := by
    rw [jointLaw, map_withDensity_eZYX]
    symm
    refine compProd_eq_withDensity volume volume hmA hG₁ (fun _ _ => ENNReal.ofReal_ne_top) κ₁
      hκ₁ hn₁ ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_integrable_sectionX P)] with v hv
    rw [← ENNReal.ofReal_mul (densYZ_nonneg P _ _), mul_div_cancel₀ _ (densYZ_pos P hv).ne']
  have hB : (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)).map eZYX =
      B ⊗ₘ κ₂ := by
    rw [map_withDensity_eZYX]
    symm
    refine compProd_eq_withDensity volume volume hmB hG₂ (fun _ _ => ENNReal.ofReal_ne_top) κ₂
      hκ₂ hn₂ ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_densZ_pos P))] with v hv
    rw [← ENNReal.ofReal_mul (mul_nonneg (densZ_nonneg P _) (q_nonneg P _ _))]
    congr 1
    simp only [edgeDeletionDensityXY]
    field_simp
  have hCI : (ciLaw P).map eZYX = A ⊗ₘ κ₂ := by
    rw [ciLaw, map_withDensity_eZYX]
    symm
    refine compProd_eq_withDensity volume volume hmA hG₂ (fun _ _ => ENNReal.ofReal_ne_top) κ₂
      hκ₂ hn₂ (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (densYZ_nonneg P _ _)]
    congr 1
    ring
  have hA' : A = C ⊗ₘ κ₃ := by
    symm
    refine compProd_eq_withDensity volume volume hmC hG₃ (fun _ _ => ENNReal.ofReal_ne_top) κ₃
      hκ₃ hn₃ ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_densZ_pos P)] with v hv
    rw [← ENNReal.ofReal_mul (densZ_nonneg P _), mul_div_cancel₀ _ hv.ne']
  have hB' : B = C ⊗ₘ κ₄ := by
    symm
    refine compProd_eq_withDensity volume volume hmC hG₄ (fun _ _ => ENNReal.ofReal_ne_top) κ₄
      hκ₄ (ae_lintegral_q_eq_one P) (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (densZ_nonneg P _)]
  -- finiteness
  have : IsProbabilityMeasure C := hC ▸ inferInstance
  have : IsProbabilityMeasure A := hA' ▸ inferInstance
  have : IsProbabilityMeasure B := hB' ▸ inferInstance
  have : IsProbabilityMeasure
      (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)) := by
    have : IsProbabilityMeasure ((volume.withDensity fun w =>
        ENNReal.ofReal (edgeDeletionDensityXY P w)).map eZYX) := hB ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map eZYX.measurable.aemeasurable
  have : IsProbabilityMeasure (ciLaw P) := by
    have : IsProbabilityMeasure ((ciLaw P).map eZYX) := hCI ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map eZYX.measurable.aemeasurable
  refine ⟨inferInstance, inferInstance, ?_⟩
  -- the chain rule
  rw [← klDiv_map_measurableEquiv eZYX, hA, hB, klDiv_compProd_eq_add, ← hA, ← hCI,
    klDiv_map_measurableEquiv eZYX, hA', hB', klDiv_compProd_eq_lintegral, add_comm]
  congr 1
  rw [condKLY, hC]
  refine lintegral_congr_ae ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hn₃,
    (withDensity_absolutelyContinuous _ _).ae_le hn₄] with z h₃ h₄
  rw [hκ₃ z h₃, hκ₄ z h₄]

theorem klDiv_edgeDeletionXY :
    klDiv (jointLaw P) (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)) =
      klDiv (jointLaw P) (ciLaw P) + condKLY P :=
  (klDiv_edgeDeletionXY_aux P).2.2

instance : IsProbabilityMeasure
    (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P w)) :=
  (klDiv_edgeDeletionXY_aux P).1

instance : IsProbabilityMeasure (ciLaw P) :=
  (klDiv_edgeDeletionXY_aux P).2.1

end EdgeDeletion

/-! ### Conditional mutual information as a divergence of densities -/

section CMI

-- For almost every `z`, almost every section of the density in `y` at `z` is integrable.
lemma ae_ae_integrable_sectionY :
    ∀ᵐ z : Fin d → ℝ, ∀ᵐ x : ℝ, Integrable fun y => P.p (x, y, z) :=
  Measure.ae_ae_of_ae_prod (ae_integrable_sectionY P)

-- For almost every `z`, almost every section of the density in `x` at `z` is integrable.
lemma ae_ae_integrable_sectionX :
    ∀ᵐ z : Fin d → ℝ, ∀ᵐ y : ℝ, Integrable fun x => P.p (x, y, z) :=
  Measure.ae_ae_of_ae_prod (ae_integrable_sectionX P)

-- `CMI(X; Y | Z) = KL(p ‖ p(x, z) p(y, z) / p(z))`.
theorem cmi_eq_klDiv_ciLaw : cmi P = klDiv (jointLaw P) (ciLaw P) := by
  have hG : Measurable (Function.uncurry fun (z : Fin d → ℝ) (xy : ℝ × ℝ) =>
      P.p (xy.1, xy.2, z) / densZ P z) :=
    (P.measurable.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
      measurable_fst))).div ((measurable_densZ P).comp measurable_fst)
  obtain ⟨κ, _, hκ⟩ := Kernel.exists_isMarkovKernel_eq_withDensity (volume : Measure (ℝ × ℝ))
    (G := fun z xy => ENNReal.ofReal (P.p (xy.1, xy.2, z) / densZ P z)) hG.ennreal_ofReal
  have hn : ∀ᵐ z : Fin d → ℝ,
      ∫⁻ xy : ℝ × ℝ, ENNReal.ofReal (P.p (xy.1, xy.2, z) / densZ P z) = 1 := by
    filter_upwards [ae_integrable_sectionXY P] with z h
    exact lintegral_ofReal_div_integral h (fun _ => P.nonneg _) (densZ_pos P h)
  set C : Measure (Fin d → ℝ) := volume.withDensity fun z => ENNReal.ofReal (densZ P z)
    with hC_def
  have hC : lawZ P = C := lawZ_eq P
  have : IsProbabilityMeasure C := hC ▸ inferInstance
  have hmC : Measurable fun z : Fin d → ℝ => ENNReal.ofReal (densZ P z) :=
    (measurable_densZ P).ennreal_ofReal
  have hQ : (jointLaw P).map eZXY = C ⊗ₘ κ := by
    rw [jointLaw, map_withDensity_eZXY]
    symm
    refine compProd_eq_withDensity volume volume hmC hG.ennreal_ofReal
      (fun _ _ => ENNReal.ofReal_ne_top) κ hκ hn ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_densZ_pos P)] with v hv
    rw [← ENNReal.ofReal_mul (densZ_nonneg P _), mul_div_cancel₀ _ hv.ne']
  have hQfst : ((jointLaw P).map eZXY).fst = C := by rw [hQ, Measure.fst_compProd]
  -- the marginal kernels
  have hmz : ∀ z, Measurable fun xy : ℝ × ℝ => P.p (xy.1, xy.2, z) / densZ P z := fun z =>
    hG.comp (measurable_prodMk_left (x := z))
  have hfst : ∀ᵐ z ∂C,
      κ.fst z = volume.withDensity fun x => ENNReal.ofReal (densXZ P x z / densZ P z) := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hn,
      (withDensity_absolutelyContinuous _ _).ae_le (ae_ae_integrable_sectionY P)] with z hz hsec
    rw [Kernel.fst_apply, hκ z hz, Measure.volume_eq_prod,
      map_fst_withDensity_ofReal_prod _ _ (hmz z)
        (fun _ => div_nonneg (P.nonneg _) (densZ_nonneg P _))
        (hsec.mono fun x hx => hx.div_const _)]
    simp only [densXZ, integral_div]
  have hsnd : ∀ᵐ z ∂C,
      κ.snd z = volume.withDensity fun y => ENNReal.ofReal (densYZ P y z / densZ P z) := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hn,
      (withDensity_absolutelyContinuous _ _).ae_le (ae_ae_integrable_sectionX P)] with z hz hsec
    rw [Kernel.snd_apply, hκ z hz, Measure.volume_eq_prod,
      Measure.map_snd_withDensity_prod _ _ (hmz z).ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [hsec] with y hy
    rw [densYZ, ← integral_div, ofReal_integral_eq_lintegral_ofReal (hy.div_const _)
      (ae_of_all _ fun x => div_nonneg (P.nonneg _) (densZ_nonneg P _))]
  have hG' : Measurable (Function.uncurry fun (z : Fin d → ℝ) (xy : ℝ × ℝ) =>
      ENNReal.ofReal (densXZ P xy.1 z / densZ P z) *
        ENNReal.ofReal (densYZ P xy.2 z / densZ P z)) :=
    ((((measurable_densXZ P).comp (measurable_snd.fst.prodMk measurable_fst)).div
      ((measurable_densZ P).comp measurable_fst)).ennreal_ofReal).mul
    ((((measurable_densYZ P).comp (measurable_snd.snd.prodMk measurable_fst)).div
      ((measurable_densZ P).comp measurable_fst)).ennreal_ofReal)
  have hprod : C ⊗ₘ (κ.fst ×ₖ κ.snd) = (ciLaw P).map eZXY := by
    rw [Measure.withDensity_compProd_eq_withDensity_prod volume volume hmC hG'
      (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) _ ?_,
      ciLaw, map_withDensity_eZXY]
    · refine withDensity_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_densZ_pos P)] with v hv
      rw [← ENNReal.ofReal_mul (div_nonneg (densXZ_nonneg P _ _) (densZ_nonneg P _)),
        ← ENNReal.ofReal_mul (densZ_nonneg P _)]
      congr 1
      field_simp
    · filter_upwards [hfst, hsnd] with z h1 h2
      have hf₁ : Measurable fun x => ENNReal.ofReal (densXZ P x z / densZ P z) :=
        (((measurable_densXZ P).comp (measurable_id.prodMk measurable_const)).div_const
          _).ennreal_ofReal
      have hf₂ : Measurable fun y => ENNReal.ofReal (densYZ P y z / densZ P z) :=
        (((measurable_densYZ P).comp (measurable_id.prodMk measurable_const)).div_const
          _).ennreal_ofReal
      rw [Kernel.prod_apply, h1, h2, prod_withDensity hf₁ hf₂]
      rfl
  calc cmi P = conditionalMutualInformation ((jointLaw P).map eZXY) := rfl
    _ = klDiv ((jointLaw P).map eZXY) (((jointLaw P).map eZXY).fst ⊗ₘ (κ.fst ×ₖ κ.snd)) :=
        conditionalMutualInformation_eq_klDiv_of_disintegration _ κ (by rw [hQfst]; exact hQ)
    _ = klDiv (jointLaw P) (ciLaw P) := by rw [hQfst, hprod, klDiv_map_measurableEquiv]

end CMI

/-! ### Exchanging `X` and `Y` -/

section Swap

lemma jointLaw_swap : jointLaw P.swap = (jointLaw P).map swapXY := by
  unfold jointLaw
  rw [map_withDensity_swapXY]
  rfl

lemma jointLaw_eq_map_swap : jointLaw P = (jointLaw P.swap).map swapXY := by
  unfold jointLaw
  rw [map_withDensity_swapXY]
  rfl

lemma densZ_swap (z : Fin d → ℝ) : densZ P.swap z = densZ P z :=
  integral_prod_swap fun xy : ℝ × ℝ => P.p (xy.1, xy.2, z)

lemma lawZ_swap : lawZ P.swap = lawZ P := by
  rw [lawZ, jointLaw_swap, Measure.map_map (by fun_prop) swapXY.measurable]
  rfl

lemma edgeDeletionYX_eq_map :
    (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityYX P w)) =
      (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityXY P.swap w)).map
        swapXY := by
  rw [map_withDensity_swapXY]
  rfl

lemma ciLaw_swap : ciLaw P.swap = (ciLaw P).map swapXY := by
  rw [ciLaw, ciLaw, map_withDensity_swapXY]
  congr 1
  funext w
  rw [densZ_swap, mul_comm]
  rfl

lemma cmi_swap : cmi P.swap = cmi P := by
  rw [cmi_eq_klDiv_ciLaw, cmi_eq_klDiv_ciLaw, jointLaw_swap, ciLaw_swap,
    klDiv_map_measurableEquiv]

lemma condKLY_swap : condKLY P.swap = condKLX P := by
  rw [condKLY, lawZ_swap, condKLX]
  refine lintegral_congr fun z => ?_
  rw [densZ_swap]
  rfl

-- `KL(p ‖ p_{Y → X}) = KL(p ‖ p(x, z) p(y, z) / p(z)) + E_Z KL(p(· | Z) ‖ r(· | Z))`.
theorem klDiv_edgeDeletionYX :
    klDiv (jointLaw P) (volume.withDensity fun w => ENNReal.ofReal (edgeDeletionDensityYX P w)) =
      klDiv (jointLaw P) (ciLaw P) + condKLX P := by
  have h := klDiv_edgeDeletionXY P.swap
  rw [← cmi_eq_klDiv_ciLaw, cmi_swap, condKLY_swap] at h
  rw [← cmi_eq_klDiv_ciLaw, ← h, edgeDeletionYX_eq_map, jointLaw_eq_map_swap P,
    klDiv_map_measurableEquiv]

end Swap

/-! ### The decomposition -/

section Decomposition

lemma cmi2_eq_cmi_add : cmi2 P = cmi P + condKLY P / 2 + condKLX P / 2 := by
  rw [cmi2, klDiv_edgeDeletionXY, klDiv_edgeDeletionYX, ← cmi_eq_klDiv_ciLaw, ENNReal.add_div,
    ENNReal.add_div, ENNReal.add_div,
    show cmi P / 2 + condKLY P / 2 + (cmi P / 2 + condKLX P / 2) =
      (cmi P / 2 + cmi P / 2) + condKLY P / 2 + condKLX P / 2 by ring, ENNReal.add_halves]

lemma cmi_le_cmi2 : cmi P ≤ cmi2 P := by
  rw [cmi2_eq_cmi_add, add_assoc]
  exact le_self_add

end Decomposition

/-! ### Independence of `Z` -/

section Independence

lemma condKLX_swap : condKLX P.swap = condKLY P := by
  rw [condKLX, lawZ_swap, condKLY]
  refine lintegral_congr fun z => ?_
  rw [densZ_swap]
  rfl

lemma lawX_eq : (jointLaw P).map Prod.fst =
    volume.withDensity fun x => ENNReal.ofReal (densX P x) := by
  rw [jointLaw, Measure.volume_eq_prod]
  exact map_fst_withDensity_ofReal_prod _ _ P.measurable P.nonneg P.integrable.prod_right_ae

lemma lawY_eq : (jointLaw P).map (fun w => w.2.1) =
    volume.withDensity fun y => ENNReal.ofReal (densY P y) := by
  have h := lawX_eq P.swap
  rwa [jointLaw_swap, Measure.map_map measurable_fst swapXY.measurable] at h

lemma lawZY_eq : (jointLaw P).map (fun w => (w.2.2, w.2.1)) =
    volume.withDensity fun zy : (Fin d → ℝ) × ℝ => ENNReal.ofReal (densYZ P zy.2 zy.1) := by
  have hmap : (jointLaw P).map (fun w => (w.2.2, w.2.1)) =
      ((jointLaw P).map eZYX).map Prod.fst :=
    (Measure.map_map (μ := jointLaw P) measurable_fst eZYX.measurable).symm
  have hF : Measurable fun v : ((Fin d → ℝ) × ℝ) × ℝ => P.p (v.2, v.1.2, v.1.1) :=
    P.measurable.comp (measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst))
  rw [hmap, jointLaw, map_withDensity_eZYX, Measure.volume_eq_prod]
  exact map_fst_withDensity_ofReal_prod _ _ hF (fun _ => P.nonneg _) (ae_integrable_sectionX P)

-- If `Y` is independent of `Z`, then `p(y, z) = p(z) p(y)` almost everywhere.
lemma ae_densYZ_eq_of_indepFun
    (h : (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw P] fun w => w.2.2) :
    ∀ᵐ zy : (Fin d → ℝ) × ℝ, densYZ P zy.2 zy.1 = densZ P zy.1 * densY P zy.2 := by
  have h' := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp h.symm
  rw [lawZY_eq, ← lawZ, lawZ_eq, lawY_eq, prod_withDensity (measurable_densZ P).ennreal_ofReal
    (measurable_densY P).ennreal_ofReal, ← Measure.volume_eq_prod] at h'
  have hf : AEMeasurable (fun zy : (Fin d → ℝ) × ℝ => ENNReal.ofReal (densYZ P zy.2 zy.1)) :=
    ((measurable_densYZ P).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal.aemeasurable
  have hg : AEMeasurable (fun zy : (Fin d → ℝ) × ℝ =>
      ENNReal.ofReal (densZ P zy.1) * ENNReal.ofReal (densY P zy.2)) :=
    (((measurable_densZ P).comp measurable_fst).ennreal_ofReal.mul
      ((measurable_densY P).comp measurable_snd).ennreal_ofReal).aemeasurable
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hf hg).mp h'] with zy hzy
  rw [← ENNReal.ofReal_mul (densZ_nonneg P _)] at hzy
  exact (ENNReal.ofReal_eq_ofReal_iff (densYZ_nonneg P _ _)
    (mul_nonneg (densZ_nonneg P _) (densY_nonneg P _))).mp hzy

-- If `Y` is independent of `Z`, then `r(x | z) = p(x | z)` for every `x` and almost every `z`.
lemma ae_r_eq_of_indepFun
    (h : (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw P] fun w => w.2.2) :
    ∀ᵐ z : Fin d → ℝ, ∀ x, r P x z = densXZ P x z / densZ P z := by
  have h1 := Measure.ae_ae_of_ae_prod (ae_densYZ_eq_of_indepFun P h)
  filter_upwards [h1, ae_ae_integrable_sectionX P] with z hz hsec x
  rw [r, densXZ, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hz, hsec] with y hy hint
  have hpos := densYZ_pos P hint
  rw [hy] at hpos ⊢
  have hY : densY P y ≠ 0 := right_ne_zero_of_mul hpos.ne'
  field_simp

-- If `Y` is independent of `Z`, then the correction term in `x` vanishes.
lemma condKLX_eq_zero_of_indepFun
    (h : (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw P] fun w => w.2.2) :
    condKLX P = 0 := by
  rw [condKLX, lawZ_eq]
  refine (lintegral_congr_ae ?_).trans (lintegral_zero)
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_r_eq_of_indepFun P h)] with z hz
  simp_rw [hz]
  exact klDiv_self _

lemma indepFun_swap_iff :
    ((fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw P.swap] fun w => w.2.2) ↔
      (fun w : ℝ × ℝ × (Fin d → ℝ) => w.1) ⟂ᵢ[jointLaw P] fun w => w.2.2 := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), jointLaw_swap,
    Measure.map_map (by fun_prop) swapXY.measurable, Measure.map_map (by fun_prop)
      swapXY.measurable, Measure.map_map (by fun_prop) swapXY.measurable]
  rfl

-- If `X` is independent of `Z`, then `q(y | z) = p(y | z)` for every `y` and almost every `z`.
lemma ae_q_eq_of_indepFun
    (h : (fun w : ℝ × ℝ × (Fin d → ℝ) => w.1) ⟂ᵢ[jointLaw P] fun w => w.2.2) :
    ∀ᵐ z : Fin d → ℝ, ∀ y, q P y z = densYZ P y z / densZ P z := by
  have h' := ae_r_eq_of_indepFun P.swap ((indepFun_swap_iff P).mpr h)
  filter_upwards [h'] with z hz y
  rw [← densZ_swap]
  exact hz y

-- If `X` is independent of `Z`, then the correction term in `y` vanishes.
lemma condKLY_eq_zero_of_indepFun
    (h : (fun w : ℝ × ℝ × (Fin d → ℝ) => w.1) ⟂ᵢ[jointLaw P] fun w => w.2.2) :
    condKLY P = 0 := by
  rw [← condKLX_swap]
  exact condKLX_eq_zero_of_indepFun P.swap ((indepFun_swap_iff P).mpr h)

end Independence

/-! ### Without `Z` -/

section NoZ

-- Lebesgue measure on `Fin 0 → ℝ` is the Dirac mass at its only point.
lemma volume_fin_zero :
    (volume : Measure (Fin 0 → ℝ)) = Measure.dirac fun i => i.elim0 := by
  rw [volume_pi, Measure.pi_of_empty]
  congr 1

-- `(y, z) ↦ y`, an equivalence when `Z` is absent.
noncomputable def dropZ₁ : ℝ × (Fin 0 → ℝ) ≃ᵐ ℝ :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → ℝ) PUnit.{1})).trans
    (MeasurableEquiv.prodPUnit : ℝ × PUnit.{1} ≃ᵐ ℝ)

-- `(x, (y, z)) ↦ (x, y)` when `Z` is absent.
noncomputable def dropZ : ℝ × ℝ × (Fin 0 → ℝ) ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) dropZ₁

@[simp] lemma dropZ_apply (w : ℝ × ℝ × (Fin 0 → ℝ)) : dropZ w = (w.1, w.2.1) := rfl

lemma dropZ_symm_apply (v : ℝ × ℝ) : dropZ.symm v = (v.1, v.2, fun i => i.elim0) := by
  refine dropZ.injective ?_
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

lemma measurePreserving_dropZ₁ : MeasurePreserving dropZ₁ volume volume := by
  refine ⟨dropZ₁.measurable, ?_⟩
  rw [Measure.volume_eq_prod, volume_fin_zero, Measure.prod_dirac,
    Measure.map_map (f := fun x : ℝ => (x, fun i : Fin 0 => i.elim0)) dropZ₁.measurable
      (by fun_prop)]
  exact Measure.map_id

lemma measurePreserving_dropZ : MeasurePreserving dropZ volume volume :=
  (MeasurePreserving.id volume).prod measurePreserving_dropZ₁

variable (P : JointDensity 0)

lemma densX_eq_densXZ (x : ℝ) (z : Fin 0 → ℝ) : densX P x = densXZ P x z := by
  have hz : z = fun i => i.elim0 := funext fun i => i.elim0
  have h := (measurePreserving_dropZ₁.symm).integral_comp' fun yz => P.p (x, yz)
  rw [densX, ← h, densXZ, hz]
  rfl

lemma densY_eq_densYZ (y : ℝ) (z : Fin 0 → ℝ) : densY P y = densYZ P y z := by
  have hz : z = fun i => i.elim0 := funext fun i => i.elim0
  have h := (measurePreserving_dropZ₁.symm).integral_comp' fun xz : ℝ × (Fin 0 → ℝ) =>
    P.p (xz.1, y, xz.2)
  rw [densY, ← h, densYZ, hz]
  rfl

lemma densZ_eq_one (z : Fin 0 → ℝ) : densZ P z = 1 := by
  have hz : z = fun i => i.elim0 := funext fun i => i.elim0
  have h := (measurePreserving_dropZ.symm).integral_comp' P.p
  rw [← P.integral_eq_one, ← h, densZ, hz]
  rfl

-- When `Z` is absent, `p(x, z) p(y, z) / p(z) = p(x) p(y)`.
lemma map_ciLaw_dropZ :
    (ciLaw P).map dropZ = ((jointLaw P).map Prod.fst).prod ((jointLaw P).map fun w => w.2.1) := by
  rw [ciLaw, MetaMathlibExt.map_withDensity_measurableEquiv, measurePreserving_dropZ.map_eq,
    lawX_eq, lawY_eq, prod_withDensity (measurable_densX P).ennreal_ofReal
      (measurable_densY P).ennreal_ofReal, ← Measure.volume_eq_prod]
  congr 1
  funext v
  simp only [Function.comp_apply, dropZ_symm_apply]
  rw [densZ_eq_one, div_one, ← densX_eq_densXZ, ← densY_eq_densYZ,
    ENNReal.ofReal_mul (densX_nonneg P _)]

-- When `Z` is absent, `CMI2` is the mutual information of `X` and `Y`.
theorem cmi2_eq_klDiv_of_fin_zero :
    cmi2 P = klDiv ((jointLaw P).map fun w => (w.1, w.2.1))
      (((jointLaw P).map Prod.fst).prod ((jointLaw P).map fun w => w.2.1)) := by
  have hZ : (fun w : ℝ × ℝ × (Fin 0 → ℝ) => w.2.2) = fun _ => fun i => i.elim0 :=
    funext fun w => funext fun i => i.elim0
  have hX : (fun w : ℝ × ℝ × (Fin 0 → ℝ) => w.1) ⟂ᵢ[jointLaw P] fun w => w.2.2 := by
    rw [hZ]
    exact indepFun_const_right _ _
  have hY : (fun w : ℝ × ℝ × (Fin 0 → ℝ) => w.2.1) ⟂ᵢ[jointLaw P] fun w => w.2.2 := by
    rw [hZ]
    exact indepFun_const_right _ _
  rw [cmi2_eq_cmi_add, condKLY_eq_zero_of_indepFun P hX, condKLX_eq_zero_of_indepFun P hY,
    ENNReal.zero_div, add_zero, add_zero, cmi_eq_klDiv_ciLaw, ← map_ciLaw_dropZ,
    ← klDiv_map_measurableEquiv dropZ]
  rfl

end NoZ

/-! ### Conditional mutual information as an expectation -/

section Expectation

-- `w ↦ (z, x)` is quasi-measure-preserving.
lemma quasiMeasurePreserving_zx :
    QuasiMeasurePreserving (fun w : ℝ × ℝ × (Fin d → ℝ) => (w.2.2, w.1)) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_eZYX.comp measurePreserving_swapXY).quasiMeasurePreserving

-- `w ↦ (z, y)` is quasi-measure-preserving.
lemma quasiMeasurePreserving_zy :
    QuasiMeasurePreserving (fun w : ℝ × ℝ × (Fin d → ℝ) => (w.2.2, w.2.1)) volume
      volume :=
  Measure.quasiMeasurePreserving_fst.comp measurePreserving_eZYX.quasiMeasurePreserving

-- `w ↦ z` is quasi-measure-preserving.
lemma quasiMeasurePreserving_z :
    QuasiMeasurePreserving (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.2) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp (quasiMeasurePreserving_zy (d := d))

-- Almost everywhere, `p(x, z)`, `p(y, z)` and `p(z)` are positive.
lemma ae_marginals_pos :
    ∀ᵐ w : ℝ × ℝ × (Fin d → ℝ), 0 < densXZ P w.1 w.2.2 ∧ 0 < densYZ P w.2.1 w.2.2 ∧
      0 < densZ P w.2.2 := by
  filter_upwards [quasiMeasurePreserving_zx.ae (ae_integrable_sectionY P),
    quasiMeasurePreserving_zy.ae (ae_integrable_sectionX P),
    quasiMeasurePreserving_z.ae (ae_densZ_pos P)] with w h1 h2 h3
  exact ⟨densXZ_pos P h1, densYZ_pos P h2, h3⟩

-- The log-likelihood ratio of the joint law against `p(x, z) p(y, z) / p(z)` is
-- `log (p(x, y | z) / (p(x | z) p(y | z)))`.
lemma llr_jointLaw_ciLaw :
    llr (jointLaw P) (ciLaw P) =ᵐ[jointLaw P] fun w => Real.log (P.p w / densZ P w.2.2 /
      (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2))) := by
  have hg : Measurable fun w : ℝ × ℝ × (Fin d → ℝ) =>
      densXZ P w.1 w.2.2 * densYZ P w.2.1 w.2.2 / densZ P w.2.2 :=
    (((measurable_densXZ P).comp (measurable_fst.prodMk measurable_snd.snd)).mul
      ((measurable_densYZ P).comp measurable_snd)).div
      ((measurable_densZ P).comp measurable_snd.snd)
  have hpos : ∀ᵐ w : ℝ × ℝ × (Fin d → ℝ),
      0 < densXZ P w.1 w.2.2 * densYZ P w.2.1 w.2.2 / densZ P w.2.2 := by
    filter_upwards [ae_marginals_pos P] with w ⟨h1, h2, h3⟩
    positivity
  have h1 := Measure.rnDeriv_withDensity_right (jointLaw P) volume hg.ennreal_ofReal.aemeasurable
    (by filter_upwards [hpos] with w hw using ENNReal.ofReal_ne_zero_iff.mpr hw)
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity volume P.measurable.ennreal_ofReal
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [h1, h2, hpos, ae_marginals_pos P] with w hw1 hw2 hw hm
  obtain ⟨hxz, hyz, hz⟩ := hm
  rw [llr, ciLaw, hw1, jointLaw, hw2, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal (P.nonneg w)]
  congr 1
  field_simp

-- `CMI(X; Y | Z) = E log (p(X, Y | Z) / (p(X | Z) p(Y | Z)))` when the logarithm is integrable,
-- and `∞` otherwise; the expectation is nonnegative.
theorem cmi_eq_integral :
    (Integrable (fun w => Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2))))
        (jointLaw P) →
      cmi P = ENNReal.ofReal (∫ w, Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2)))
          ∂(jointLaw P))) ∧
    (¬ Integrable (fun w => Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2))))
        (jointLaw P) → cmi P = ∞) ∧
    0 ≤ ∫ w, Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2)))
          ∂(jointLaw P) := by
  have hllr := llr_jointLaw_ciLaw P
  have hac : jointLaw P ≪ ciLaw P := by
    have hg : AEMeasurable (fun w : ℝ × ℝ × (Fin d → ℝ) => ENNReal.ofReal
        (densXZ P w.1 w.2.2 * densYZ P w.2.1 w.2.2 / densZ P w.2.2)) :=
      ((((measurable_densXZ P).comp (measurable_fst.prodMk measurable_snd.snd)).mul
        ((measurable_densYZ P).comp measurable_snd)).div
        ((measurable_densZ P).comp measurable_snd.snd)).ennreal_ofReal.aemeasurable
    refine (withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous' hg ?_)
    filter_upwards [ae_marginals_pos P] with w ⟨h1, h2, h3⟩
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  refine ⟨fun hint => ?_, fun hint => ?_, ?_⟩
  · have hint' : Integrable (llr (jointLaw P) (ciLaw P)) (jointLaw P) :=
      (integrable_congr hllr).mpr hint
    rw [cmi_eq_klDiv_ciLaw, klDiv_of_ac_of_integrable hac hint', integral_congr_ae hllr]
    simp
  · have hint' : ¬ Integrable (llr (jointLaw P) (ciLaw P)) (jointLaw P) := fun h =>
      hint ((integrable_congr hllr).mp h)
    rw [cmi_eq_klDiv_ciLaw, klDiv_of_not_integrable hint']
  · by_cases hint : Integrable (fun w => Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2))))
        (jointLaw P)
    · have hint' : Integrable (llr (jointLaw P) (ciLaw P)) (jointLaw P) :=
        (integrable_congr hllr).mpr hint
      have h := integral_llr_add_sub_measure_univ_nonneg hac hint'
      rw [integral_congr_ae hllr] at h
      simpa using h
    · rw [integral_undef hint]

end Expectation

/-! ### The decomposition and its consequences -/

/-- **CMI2 model: decomposition of conditional mutual inclusive information.** Let `p` be a
positive joint density of `(X, Y, Z)` on `ℝ × ℝ × ℝ^d` (`JointDensity`), with marginal densities
`p(x, z) = ∫ p(x, y, z) dy`, `p(y, z) = ∫ p(x, y, z) dx`, `p(z) = ∫ p(x, y, z) d(x, y)`,
`p(x) = ∫ p(x, y, z) d(y, z)` and `p(y) = ∫ p(x, y, z) d(x, z)`, conditional densities
`p(y | x, z) = p(x, y, z) / p(x, z)`, `p(x | y, z) = p(x, y, z) / p(y, z)`,
`p(y | z) = p(y, z) / p(z)` and `p(x | z) = p(x, z) / p(z)`, and

  `q(y | z) = ∫ p(y | x', z) p(x') dx'`,  `r(x | z) = ∫ p(x | y', z) p(y') dy'`;

integrals are Bochner integrals against Lebesgue measure, which vanish on non-integrable
integrands, and `a / 0 = 0`. Let `CMI(X; Y | Z)` be the conditional mutual information of the law
of `(Z, (X, Y))` (`InformationTheory.conditionalMutualInformation`), and let
`K_q = E_Z D_KL(p(· | Z) ‖ q(· | Z))` and `K_r = E_Z D_KL(p(· | Z) ‖ r(· | Z))` be the integrals,
against the law of `Z`, of Mathlib's Kullback–Leibler divergence between the measures with
densities `p(· | z)` and `q(· | z)` in `y`, and `p(· | z)` and `r(· | z)` in `x`. Then, as an
identity in `[0, ∞]`, in nats, with `CMI2(X; Y | Z)` as in `cmi2`,

  `CMI2(X; Y | Z) = CMI(X; Y | Z) + K_q / 2 + K_r / 2`,

and:

* `CMI(X; Y | Z) ≤ CMI2(X; Y | Z)`;
* if `log (p(X, Y | Z) / (p(X | Z) p(Y | Z)))` is integrable under `p`, then `CMI(X; Y | Z)` is
  its expectation; otherwise `CMI(X; Y | Z) = ∞`; and that expectation is nonnegative;
* if `X` is independent of `Z` under `p`, then `q(y | z) = p(y | z)` for every `y` and
  Lebesgue-almost every `z`;
* if `Y` is independent of `Z`, then `r(x | z) = p(x | z)` for every `x` and almost every `z`;
* if `X` and `Y` are both independent of `Z`, then `CMI2(X; Y | Z) = CMI(X; Y | Z)`;
* if `Z` is absent (`d = 0`), then `CMI2(X; Y | Z) = D_KL(p_{XY} ‖ p_X ⊗ p_Y)`, the mutual
  information of `X` and `Y`, where `p_{XY}`, `p_X` and `p_Y` are the laws of `(X, Y)`, `X` and
  `Y`.

Source: X. Zhang, J. Zhao, J.-K. Hao, X.-M. Zhao and L. Chen, "Conditional mutual inclusive
information enables accurate quantification of associations in gene regulatory networks", Nucleic
Acids Research 43 (2015), e31, Materials and Methods, Eqs. (5)–(8), with the proof of Eq. (8) in
the Supplementary Data, Eq. (S5). -/
theorem cmi2_decomposition :
    cmi2 P = cmi P + condKLY P / 2 + condKLX P / 2 ∧
    cmi P ≤ cmi2 P ∧
    (Integrable (fun w => Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2))))
        (jointLaw P) →
      cmi P = ENNReal.ofReal (∫ w, Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2)))
          ∂(jointLaw P))) ∧
    (¬ Integrable (fun w => Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2))))
        (jointLaw P) → cmi P = ∞) ∧
    0 ≤ ∫ w, Real.log (P.p w / densZ P w.2.2 /
        (densXZ P w.1 w.2.2 / densZ P w.2.2 * (densYZ P w.2.1 w.2.2 / densZ P w.2.2)))
          ∂(jointLaw P) ∧
    ((fun w : ℝ × ℝ × (Fin d → ℝ) => w.1) ⟂ᵢ[jointLaw P] (fun w => w.2.2) →
      ∀ᵐ z : Fin d → ℝ, ∀ y, q P y z = densYZ P y z / densZ P z) ∧
    ((fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw P] (fun w => w.2.2) →
      ∀ᵐ z : Fin d → ℝ, ∀ x, r P x z = densXZ P x z / densZ P z) ∧
    ((fun w : ℝ × ℝ × (Fin d → ℝ) => w.1) ⟂ᵢ[jointLaw P] (fun w => w.2.2) →
      (fun w : ℝ × ℝ × (Fin d → ℝ) => w.2.1) ⟂ᵢ[jointLaw P] (fun w => w.2.2) →
      cmi2 P = cmi P) ∧
    (d = 0 → cmi2 P = klDiv ((jointLaw P).map fun w => (w.1, w.2.1))
      (((jointLaw P).map Prod.fst).prod ((jointLaw P).map fun w => w.2.1))) := by
  obtain ⟨h1, h2, h3⟩ := cmi_eq_integral P
  refine ⟨cmi2_eq_cmi_add P, cmi_le_cmi2 P, h1, h2, h3, ae_q_eq_of_indepFun P,
    ae_r_eq_of_indepFun P, fun hX hY => ?_, fun hd => ?_⟩
  · rw [cmi2_eq_cmi_add, condKLY_eq_zero_of_indepFun P hX, condKLX_eq_zero_of_indepFun P hY,
      ENNReal.zero_div, add_zero, add_zero]
  · subst hd
    exact cmi2_eq_klDiv_of_fin_zero P

end Domains.Biology.Omics.ConditionalMutualInclusiveInformation
