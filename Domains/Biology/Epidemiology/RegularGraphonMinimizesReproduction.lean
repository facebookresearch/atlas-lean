/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Regular graphons minimize the reproduction number at fixed mean degree

Consider the kernel SIS model on a probability space `(Ω, ℱ, μ)` with transmission
kernel in graphon form `κ(x, dy) = β W(x, y) θ μ(dy)`, where `W : Ω × Ω → [0, 1]`
is a symmetric measurable graphon and the susceptibility `β > 0`, infectiousness
`θ > 0` and recovery rate `γ > 0` are constants. Write
`deg_W(x) = ∫_Ω W(x, y) μ(dy)` (`graphonDegree`) and `d_W = ∫_Ω deg_W dμ`
(`meanDegree`), and `R₀[W] = r(T_{k/γ})` with `k = β W θ`.

Corollary (Delmas, Dronnier and Zitt, Corollary 1.8): fix `p ∈ [0, 1]`. Among all
graphons `W` with mean degree `d_W ≥ p`, the smallest value of `R₀[W]` is attained
by graphons of constant degree `deg_W ≡ p`, for which `R₀[W] = β θ p / γ`. So, at
a given average contact intensity, degree heterogeneity can only raise the
reproduction number; the homogeneous (regular) contact structure is the least
favourable to an outbreak. The bounds are Lemma 6.2 (degree bounds on `R₀`) via
the Collatz–Wielandt inequality (Proposition 3.3).

`R₀` is formalized as Mathlib's Gelfand radius `gelfandRadius K` (the spectral
radius) of the next-generation operator `K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` with
`(K φ)(x) = (β θ / γ) ∫_Ω W(x, y) φ(y) μ(dy)` (`hK`), the `L²` form natural for
symmetric kernels; the source's `R₀` is independent of the `Lᵖ` space. `IsGraphon`
is joint measurability, symmetry and range in `[0, 1]`, generalizing the
real-plane `IsGraphon` to a general probability space. Regularity is
`∀ x, graphonDegree μ W x = p` (everywhere, as `≡` states); the constant graphon
`W ≡ p` witnesses that the bound is attained, with mean `p`.

This module declares `IsGraphon`, `graphonDegree` and `meanDegree`, and proves
`minimizes_R0_of_constantDegree`. The lower bound shows the next-generation
operator is self-adjoint on `L²` by Fubini and symmetry of the graphon, hence the
squared norms along the orbit of the constant-one function double at even
iterates; this yields `(β θ / γ) * p ≤ ‖K ^ 2 ^ k‖ ^ ((2 ^ k : ℝ))⁻¹` for every
`k`, and the Gelfand limit along this subsequence gives the bound. At constant
degree the mean degree equals `p`, and a Cauchy–Schwarz estimate for the bilinear
form gives `‖K‖ ≤ (β θ / γ) * p`, whence equality with the lower bound.

## References

* Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "An
  Infinite-Dimensional SIS Model", arXiv (2020), Corollary 1.8, Lemma 6.2
  (degree bounds on `R₀`) and Proposition 3.3 (Collatz–Wielandt inequality),
  https://doi.org/10.48550/arXiv.2006.08241. Published version: Journal of
  Differential Equations 313 (2022), 1–53,
  https://doi.org/10.1016/j.jde.2021.12.024; locators above refer to the arXiv
  version.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RegularGraphonMinimizesReproductionWanted

open MeasureTheory

/-- **Graphon on a general space.** A graphon is a function `W : Ω → Ω → ℝ` that
is jointly measurable (measurable as a function on `Ω × Ω`), symmetric
(`W x y = W y x` for all `x, y`) and takes values in `[0, 1]` everywhere. This
generalizes the real-plane graphon to the probability space of the kernel SIS
model. -/
def IsGraphon {Ω : Type*} [MeasurableSpace Ω] (W : Ω → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry W) ∧ (∀ x y, W x y = W y x) ∧
    ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1

/-- **Graphon degree.** For a measure `μ` on a measurable space `Ω` and a function `W : Ω → Ω → ℝ`,
`deg_W(x) = ∫_Ω W(x, y) μ(dy)`, the mean contact intensity from `x`, with the integral read as `0`
when `y ↦ W(x, y)` is not `μ`-integrable. Delmas, Dronnier and Zitt (2020, eq. (6)) define `deg_W`
for a graphon `W` on a probability space `(Ω, ℱ, μ)`, where the two values agree. -/
noncomputable def graphonDegree {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, W x y ∂μ

/-- **Mean degree.** For a measure `μ` on a measurable space `Ω` and a function `W : Ω → Ω → ℝ`,
`d_W = ∫_Ω deg_W dμ`, the average contact intensity, where `deg_W` is the graphon degree
(`graphonDegree`) and the integral is read as `0` when `deg_W` is not `μ`-integrable. Delmas,
Dronnier and Zitt (2020, eq. (6)) define `d_W` for a graphon `W` on a probability space `(Ω, ℱ, μ)`,
where the two values agree. -/
noncomputable def meanDegree {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Ω → ℝ) : ℝ :=
  ∫ x, graphonDegree μ W x ∂μ

/-- The real inner product on `ℝ` is multiplication. -/
private theorem real_inner_mul (x y : ℝ) : inner ℝ x y = x * y := by
  simp [RCLike.inner_apply, mul_comm]

/-- A probability measure is nonzero. -/
private theorem prob_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : μ ≠ 0 := by
  intro h
  have h1 : μ Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [h] at h1
  simp at h1

/-- Nonnegativity of a graphon, pointwise. -/
private theorem W_nonneg {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Ω → ℝ}
    (hW : IsGraphon W) (x y : Ω) : 0 ≤ W x y :=
  (Set.mem_Icc.mp (hW.2.2 x y)).1

/-- Upper bound of a graphon, pointwise. -/
private theorem W_le_one {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Ω → ℝ}
    (hW : IsGraphon W) (x y : Ω) : W x y ≤ 1 :=
  (Set.mem_Icc.mp (hW.2.2 x y)).2

/-- The constant-one element of `L²`, used as the test function. -/
private noncomputable def constOneLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (1 : ℝ)).toLp _

/-- The constant-one element equals `1` almost everywhere. -/
private theorem coe_constOneLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ((constOneLp : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun _ => 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- The constant-one element has norm one on a probability space. -/
private theorem norm_constOneLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : ‖(constOneLp : Lp ℝ 2 μ)‖ = 1 := by
  unfold constOneLp
  rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) prob_ne_zero,
    IsProbabilityMeasure.measure_univ]
  simp [eNorm_one]

/-- The squared `L²` norm is the integral of the squared function. -/
private theorem norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (((u : Lp ℝ 2 μ) : Ω → ℝ) x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [real_inner_mul, pow_two])

/-- Cauchy–Schwarz for integrals, squared form. -/
private theorem integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤
      (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hFG : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, real_inner_mul]
  have hF : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_mul, pow_two]
  have hG : ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, real_inner_mul, pow_two]
  have habs : |inner ℝ (hf.toLp f) (hg.toLp g)| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
    rwa [Real.norm_eq_abs] at h
  have hsq : (inner ℝ (hf.toLp f) (hg.toLp g)) ^ 2 ≤
      (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
  rw [hFG] at hsq
  refine hsq.trans ?_
  rw [mul_pow, hF, hG]

/-- The graphon is almost everywhere strongly measurable on the product. -/
private theorem W_aeSM_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : Ω → Ω → ℝ) (hW : IsGraphon W) :
    AEStronglyMeasurable (fun q : Ω × Ω => W q.1 q.2) (μ.prod μ) :=
  hW.1.aestronglyMeasurable

/-- The graphon is bounded by one on the product. -/
private theorem W_bdd_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : Ω → Ω → ℝ) (hW : IsGraphon W) :
    ∀ᵐ q : Ω × Ω ∂(μ.prod μ), ‖W q.1 q.2‖ ≤ 1 := by
  refine Filter.Eventually.of_forall fun q => ?_
  have h := Set.mem_Icc.mp (hW.2.2 q.1 q.2)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- First-marginal composition preserves `L²` membership on a product. -/
private theorem marg_fst_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (u : Lp ℝ 2 μ) :
    MemLp (((u : Lp ℝ 2 μ) : Ω → ℝ) ∘ Prod.fst) 2 (μ.prod μ) :=
  (Lp.memLp u).comp_measurePreserving measurePreserving_fst

/-- Second-marginal composition preserves `L²` membership on a product. -/
private theorem marg_snd_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (v : Lp ℝ 2 μ) :
    MemLp (((v : Lp ℝ 2 μ) : Ω → ℝ) ∘ Prod.snd) 2 (μ.prod μ) :=
  (Lp.memLp v).comp_measurePreserving measurePreserving_snd

/-- The squared first marginal is integrable on the product. -/
private theorem sq_fst_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (u : Lp ℝ 2 μ) :
    Integrable (fun q : Ω × Ω => (((u : Lp ℝ 2 μ) : Ω → ℝ) q.1) ^ 2)
      (μ.prod μ) := by
  have hu2 : MemLp (fun x => (((u : Lp ℝ 2 μ) : Ω → ℝ) x) ^ 2) 1 μ :=
    memLp_one_iff_integrable.mpr
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
  have hfst : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h := hu2.comp_measurePreserving hfst
  exact memLp_one_iff_integrable.mp h

/-- The squared second marginal is integrable on the product. -/
private theorem sq_snd_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (v : Lp ℝ 2 μ) :
    Integrable (fun q : Ω × Ω => (((v : Lp ℝ 2 μ) : Ω → ℝ) q.2) ^ 2)
      (μ.prod μ) := by
  have hv2 : MemLp (fun y => (((v : Lp ℝ 2 μ) : Ω → ℝ) y) ^ 2) 1 μ :=
    memLp_one_iff_integrable.mpr
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))
  have hsnd : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have h := hv2.comp_measurePreserving hsnd
  exact memLp_one_iff_integrable.mp h

/-- The graphon times a product of marginals is jointly integrable. -/
private theorem swap_joint_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (hW : IsGraphon W)
    (ψ φ : Lp ℝ 2 μ) :
    Integrable
      (Function.uncurry fun x y =>
        W x y * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y)))
      (μ.prod μ) := by
  have hmul : MemLp
      ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) ∘ Prod.fst) *
        (((φ : Lp ℝ 2 μ) : Ω → ℝ) ∘ Prod.snd)) 1 (μ.prod μ) :=
    (marg_fst_memLp ψ).mul (marg_snd_memLp φ)
  have h1 : Integrable
      (fun q : Ω × Ω =>
        (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
      (μ.prod μ) :=
    memLp_one_iff_integrable.mp hmul
  exact Integrable.bdd_mul h1 (W_aeSM_prod W hW) (W_bdd_prod W hW)

/-- The inner product with `K φ` as a scaled double integral. -/
private theorem inner_K_eq_double {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ : ℝ) (_hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (ψ φ : Lp ℝ 2 μ) :
    inner ℝ ψ (K φ) =
      (β * θ / γ) * ∫ x, ∫ y,
        W x y * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y))
        ∂μ ∂μ := by
  have e1 : (∫ x, inner ℝ (((ψ : Lp ℝ 2 μ) : Ω → ℝ) x)
      (((K φ : Lp ℝ 2 μ) : Ω → ℝ) x) ∂μ)
      = ∫ x, (β * θ / γ) * (∫ y,
          W x y * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) *
            (((φ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hK φ] with x hx
    rw [real_inner_mul, hx]
    have h1 : (((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) *
        (∫ y, W x y * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y) ∂μ)
        = ∫ y, W x y * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) *
          (((φ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only []
      ring
    calc (((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) *
        ((β * θ / γ) * ∫ y, W x y * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y) ∂μ)
        = (β * θ / γ) * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) *
          ∫ y, W x y * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y) ∂μ) := by ring
      _ = (β * θ / γ) * ∫ y, W x y * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) *
          (((φ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ := by rw [h1]
  rw [L2.inner_def]
  exact e1.trans (integral_const_mul _ _)

/-- The next-generation operator is self-adjoint on `L²`. -/
private theorem inner_symm_K {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ : ℝ) (hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (ψ φ : Lp ℝ 2 μ) : inner ℝ (K ψ) φ = inner ℝ ψ (K φ) := by
  obtain ⟨hWm, hWs, hWb⟩ := hW
  rw [real_inner_comm, inner_K_eq_double W β θ γ ⟨hWm, hWs, hWb⟩ K hK φ ψ,
    inner_K_eq_double W β θ γ ⟨hWm, hWs, hWb⟩ K hK ψ φ]
  congr 1
  have hswap : (∫ x, ∫ y, W x y *
        ((((φ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ ∂μ)
      = ∫ y, ∫ x, W x y *
        ((((φ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ ∂μ :=
    integral_integral_swap (swap_joint_integrable W ⟨hWm, hWs, hWb⟩ φ ψ)
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only []
  rw [hWs x y]
  ring

/-- Moving powers of `K` across the inner product. -/
private theorem inner_pow_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ : ℝ) (hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (e : Lp ℝ 2 μ) (i j : ℕ) :
    inner ℝ ((K ^ i) e) ((K ^ j) e) = inner ℝ e ((K ^ (i + j)) e) := by
  induction i generalizing j with
  | zero =>
    rw [pow_zero, one_apply_eq_self, zero_add]
  | succ i ih =>
    have hpow : ∀ n : ℕ, ∀ u : Lp ℝ 2 μ, (K ^ (n + 1)) u = K ((K ^ n) u) :=
      fun n u => by rw [pow_succ', mul_apply_eq_comp]
    rw [hpow i e, inner_symm_K W β θ γ hW K hK ((K ^ i) e) ((K ^ j) e),
      ← hpow j e, ih (j + 1)]
    have hadd : i + (j + 1) = (i + 1) + j := by omega
    rw [hadd]

/-- The doubling identity along the orbit of `e`. -/
private theorem inner_pow_double {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ : ℝ) (hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (e : Lp ℝ 2 μ) (m : ℕ) :
    inner ℝ e ((K ^ (2 * m)) e) = ‖(K ^ m) e‖ ^ 2 := by
  have h := inner_pow_add W β θ γ hW K hK e m m
  rw [real_inner_self_eq_norm_sq] at h
  have h2m : 2 * m = m + m := by ring
  rw [h2m]
  exact h.symm

/-- Inner product against a unit vector bounds the norm. -/
private theorem inner_le_norm_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (e ψ : Lp ℝ 2 μ) (he : ‖e‖ = 1) : inner ℝ e ψ ≤ ‖ψ‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) e ψ
  rw [he, one_mul] at h
  calc inner ℝ e ψ ≤ |inner ℝ e ψ| := le_abs_self _
    _ = ‖inner ℝ e ψ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ψ‖ := h

/-- The inner product of the constant-one orbit start with its image. -/
private theorem inner_e_Ke {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ : ℝ) (hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (e : Lp ℝ 2 μ) (he : ((e : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun _ => 1) :
    inner ℝ e (K e) = (β * θ / γ) * meanDegree μ W := by
  rw [inner_K_eq_double W β θ γ hW K hK e e]
  congr 1
  have hinner : ∀ x : Ω, (∫ y, W x y *
      ((((e : Lp ℝ 2 μ) : Ω → ℝ) x) * (((e : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ)
      = (((e : Lp ℝ 2 μ) : Ω → ℝ) x) * graphonDegree μ W x := by
    intro x
    have e1 : (∫ y, W x y *
        ((((e : Lp ℝ 2 μ) : Ω → ℝ) x) * (((e : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ)
        = ∫ y, W x y * ((((e : Lp ℝ 2 μ) : Ω → ℝ) x) * 1) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [he] with y hy
      rw [hy]
    have e2 : (∫ y, W x y * ((((e : Lp ℝ 2 μ) : Ω → ℝ) x) * 1) ∂μ)
        = (((e : Lp ℝ 2 μ) : Ω → ℝ) x) * ∫ y, W x y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only []
      ring
    calc (∫ y, W x y *
        ((((e : Lp ℝ 2 μ) : Ω → ℝ) x) * (((e : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ)
        = (((e : Lp ℝ 2 μ) : Ω → ℝ) x) * ∫ y, W x y ∂μ := e1.trans e2
      _ = (((e : Lp ℝ 2 μ) : Ω → ℝ) x) * graphonDegree μ W x := rfl
  have e3 : (∫ x, ∫ y, W x y *
      ((((e : Lp ℝ 2 μ) : Ω → ℝ) x) * (((e : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ ∂μ)
      = ∫ x, (((e : Lp ℝ 2 μ) : Ω → ℝ) x) * graphonDegree μ W x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => hinner x)
  rw [e3]
  have e4 : (∫ x, (((e : Lp ℝ 2 μ) : Ω → ℝ) x) * graphonDegree μ W x ∂μ)
      = ∫ x, 1 * graphonDegree μ W x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  rw [e4, integral_const_mul, one_mul]
  rfl

/-- Lower bound on `R₀` from the mean degree. -/
private theorem gelfandRadius_lower_of_mean_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ p : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hγ : 0 < γ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hW : IsGraphon W) (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (hmean : meanDegree μ W ≥ p) : (β * θ / γ) * p ≤ gelfandRadius K := by
  have hc0 : 0 < β * θ / γ := by positivity
  have hp0 : 0 ≤ p := (Set.mem_Icc.mp hp).1
  have hM0 : 0 ≤ meanDegree μ W := le_trans hp0 hmean
  have hcM : 0 ≤ (β * θ / γ) * meanDegree μ W := by positivity
  have hbase : (β * θ / γ) * meanDegree μ W ≤ ‖K constOneLp‖ := by
    have hCS := inner_le_norm_right constOneLp (K constOneLp) norm_constOneLp
    rw [inner_e_Ke W β θ γ hW K hK constOneLp coe_constOneLp] at hCS
    exact hCS
  have hdoub : ∀ m : ℕ,
      (‖(K ^ m) constOneLp‖) ^ 2 ≤ ‖(K ^ (2 * m)) constOneLp‖ := by
    intro m
    have h := inner_le_norm_right constOneLp ((K ^ (2 * m)) constOneLp)
      norm_constOneLp
    rw [inner_pow_double W β θ γ hW K hK constOneLp m] at h
    exact h
  have hgrowth : ∀ k : ℕ, ((β * θ / γ) * meanDegree μ W) ^ (2 ^ k) ≤
      ‖(K ^ (2 ^ k)) constOneLp‖ := by
    intro k
    induction k with
    | zero =>
      simpa using hbase
    | succ k ih =>
      have h1 : ((β * θ / γ) * meanDegree μ W) ^ (2 ^ (k + 1))
          = (((β * θ / γ) * meanDegree μ W) ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have h2 : (2 : ℕ) ^ (k + 1) = 2 * (2 ^ k) := by rw [pow_succ, mul_comm]
      rw [h1, h2]
      calc (((β * θ / γ) * meanDegree μ W) ^ (2 ^ k)) ^ 2
          ≤ (‖(K ^ (2 ^ k)) constOneLp‖) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hcM _) ih 2
        _ ≤ ‖(K ^ (2 * (2 ^ k))) constOneLp‖ := hdoub (2 ^ k)
  have hcp : (β * θ / γ) * p ≤ (β * θ / γ) * meanDegree μ W :=
    mul_le_mul_of_nonneg_left hmean hc0.le
  have hnorm : ∀ k : ℕ, ((β * θ / γ) * p) ^ (2 ^ k) ≤ ‖K ^ (2 ^ k)‖ := by
    intro k
    have h1 : ((β * θ / γ) * p) ^ (2 ^ k) ≤
        ((β * θ / γ) * meanDegree μ W) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by positivity) hcp (2 ^ k)
    have h3 : ‖(K ^ (2 ^ k)) constOneLp‖ ≤ ‖K ^ (2 ^ k)‖ * ‖constOneLp‖ :=
      (K ^ (2 ^ k)).le_opNorm constOneLp
    rw [norm_constOneLp, mul_one] at h3
    exact (h1.trans (hgrowth k)).trans h3
  have hsub := (tendsto_gelfandRadius K).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  refine ge_of_tendsto' hsub fun k => ?_
  simp only [Function.comp_apply]
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) (norm_nonneg _)
    (Nat.cast_pos.mpr (pow_pos (by norm_num) k))]
  rw [Real.rpow_natCast]
  exact hnorm k

/-- Joint integrability of the graphon times a squared first marginal. -/
private theorem W_mul_sq_fst_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (hW : IsGraphon W)
    (u : Lp ℝ 2 μ) :
    Integrable (fun q : Ω × Ω =>
      W q.1 q.2 * ((((u : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2) (μ.prod μ) :=
  Integrable.bdd_mul (sq_fst_integrable u) (W_aeSM_prod W hW) (W_bdd_prod W hW)

/-- Joint integrability of the graphon times a squared second marginal. -/
private theorem W_mul_sq_snd_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (hW : IsGraphon W)
    (v : Lp ℝ 2 μ) :
    Integrable (fun q : Ω × Ω =>
      W q.1 q.2 * ((((v : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2) (μ.prod μ) :=
  Integrable.bdd_mul (sq_snd_integrable v) (W_aeSM_prod W hW) (W_bdd_prod W hW)

/-- Product integral against a squared function at constant degree, first marginal. -/
private theorem prod_W_mul_sq_fst {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (p : ℝ) (hW : IsGraphon W)
    (hdeg : ∀ x, graphonDegree μ W x = p) (u : Lp ℝ 2 μ) :
    (∫ q, W q.1 q.2 * ((((u : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2 ∂(μ.prod μ))
      = p * ∫ x, ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ := by
  have hprod : (∫ q, W q.1 q.2 * ((((u : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2
      ∂(μ.prod μ))
      = ∫ x, ∫ y, W x y * ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ ∂μ :=
    integral_prod _ (W_mul_sq_fst_integrable W hW u)
  rw [hprod]
  have hsec : ∀ x : Ω, (∫ y, W x y * ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ)
      = ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * graphonDegree μ W x := by
    intro x
    have e1 : (∫ y, W x y * ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ)
        = ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * ∫ y, W x y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only []
      ring
    calc (∫ y, W x y * ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ)
        = ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * ∫ y, W x y ∂μ := e1
      _ = ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * graphonDegree μ W x := rfl
  have houter : (∫ x, ∫ y, W x y * ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ ∂μ)
      = ∫ x, ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * graphonDegree μ W x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => hsec x)
  rw [houter]
  have hdeg' : (∫ x, ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * graphonDegree μ W x ∂μ)
      = ∫ x, ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * p ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only []
      rw [hdeg x])
  refine hdeg'.trans ?_
  calc (∫ x, ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 * p ∂μ)
      = ∫ x, p * ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only []
          ring)
    _ = p * ∫ x, ((((u : Lp ℝ 2 μ) : Ω → ℝ) x)) ^ 2 ∂μ :=
        integral_const_mul _ _

/-- Product integral against a squared function at constant degree, second marginal. -/
private theorem prod_W_mul_sq_snd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (p : ℝ) (hW : IsGraphon W)
    (hdeg : ∀ x, graphonDegree μ W x = p) (v : Lp ℝ 2 μ) :
    (∫ q, W q.1 q.2 * ((((v : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2 ∂(μ.prod μ))
      = p * ∫ y, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ := by
  obtain ⟨hWm, hWs, hWb⟩ := hW
  have hJ : Integrable (Function.uncurry fun x y =>
      W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2) (μ.prod μ) :=
    W_mul_sq_snd_integrable W ⟨hWm, hWs, hWb⟩ v
  have hprod : (∫ q, W q.1 q.2 * ((((v : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2
      ∂(μ.prod μ))
      = ∫ x, ∫ y, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ ∂μ :=
    integral_prod _ hJ
  rw [hprod]
  have hswap : (∫ x, ∫ y, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ ∂μ)
      = ∫ y, ∫ x, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ ∂μ :=
    integral_integral_swap hJ
  rw [hswap]
  have hsec : ∀ y : Ω, (∫ x, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ)
      = ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * graphonDegree μ W y := by
    intro y
    have e1 : (∫ x, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ)
        = ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * ∫ x, W y x ∂μ := by
      have e0 : (∫ x, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ)
          = ∫ x, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * W y x ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only []
          rw [hWs x y]
          ring)
      rw [e0, integral_const_mul]
    calc (∫ x, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ)
        = ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * ∫ x, W y x ∂μ := e1
      _ = ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * graphonDegree μ W y := rfl
  have houter : (∫ y, ∫ x, W x y * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ ∂μ)
      = ∫ y, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * graphonDegree μ W y ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => hsec y)
  rw [houter]
  have hdeg' : (∫ y, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * graphonDegree μ W y ∂μ)
      = ∫ y, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * p ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only []
      rw [hdeg y])
  refine hdeg'.trans ?_
  calc (∫ y, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 * p ∂μ)
      = ∫ y, p * ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by
          simp only []
          ring)
    _ = p * ∫ y, ((((v : Lp ℝ 2 μ) : Ω → ℝ) y)) ^ 2 ∂μ :=
        integral_const_mul _ _

/-- Bilinear estimate for `K` at constant degree. -/
private theorem inner_K_le_of_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ p : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hγ : 0 < γ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hW : IsGraphon W) (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (hdeg : ∀ x, graphonDegree μ W x = p) (ψ φ : Lp ℝ 2 μ) :
    inner ℝ ψ (K φ) ≤ ((β * θ / γ) * p) * ‖ψ‖ * ‖φ‖ := by
  have hc0 : 0 ≤ β * θ / γ := by positivity
  have hp0 : 0 ≤ p := (Set.mem_Icc.mp hp).1
  have hWnn : ∀ x y : Ω, 0 ≤ W x y := fun x y => W_nonneg hW x y
  have hsqrt_meas : Measurable (fun q : Ω × Ω => Real.sqrt (W q.1 q.2)) :=
    Real.continuous_sqrt.measurable.comp hW.1
  have hsqrt_ae : AEStronglyMeasurable (fun q : Ω × Ω => Real.sqrt (W q.1 q.2))
      (μ.prod μ) :=
    hsqrt_meas.aestronglyMeasurable
  have hFae : AEStronglyMeasurable
      (fun q : Ω × Ω =>
        Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1))
      (μ.prod μ) :=
    hsqrt_ae.mul (marg_fst_memLp ψ).aestronglyMeasurable
  have hF2 : Integrable
      (fun q : Ω × Ω =>
        (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2)
      (μ.prod μ) := by
    have hcongr : (fun q : Ω × Ω =>
          (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2)
        = fun q => W q.1 q.2 * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2 := by
      funext q
      rw [mul_pow, Real.sq_sqrt (hWnn q.1 q.2)]
    rw [hcongr]
    exact W_mul_sq_fst_integrable W hW ψ
  have hF : MemLp
      (fun q : Ω × Ω =>
        Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1))
      2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hFae).mpr hF2
  have hGae : AEStronglyMeasurable
      (fun q : Ω × Ω =>
        Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
      (μ.prod μ) :=
    hsqrt_ae.mul (marg_snd_memLp φ).aestronglyMeasurable
  have hG2 : Integrable
      (fun q : Ω × Ω =>
        (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2)
      (μ.prod μ) := by
    have hcongr : (fun q : Ω × Ω =>
          (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2)
        = fun q => W q.1 q.2 * ((((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2 := by
      funext q
      rw [mul_pow, Real.sq_sqrt (hWnn q.1 q.2)]
    rw [hcongr]
    exact W_mul_sq_snd_integrable W hW φ
  have hG : MemLp
      (fun q : Ω × Ω =>
        Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
      2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hGae).mpr hG2
  have hCS := integral_mul_sq_le _ _ hF hG
  have hFGint : (∫ q,
        (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) *
          (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
        ∂(μ.prod μ))
      = ∫ x, ∫ y, W x y *
        ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y))
        ∂μ ∂μ := by
    have e1 : (∫ q,
          (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) *
            (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
          ∂(μ.prod μ))
        = ∫ q, W q.1 q.2 *
          ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1) *
            (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
          ∂(μ.prod μ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only []
      have hsq : Real.sqrt (W q.1 q.2) * Real.sqrt (W q.1 q.2) = W q.1 q.2 :=
        Real.mul_self_sqrt (hWnn q.1 q.2)
      calc (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) *
          (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2))
          = (Real.sqrt (W q.1 q.2) * Real.sqrt (W q.1 q.2)) *
            ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1) *
              (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) := by ring
        _ = W q.1 q.2 * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1) *
            (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) := by rw [hsq]
    rw [e1]
    exact integral_prod _ (swap_joint_integrable W hW ψ φ)
  have hF2int : (∫ q,
        (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2
        ∂(μ.prod μ))
      = p * ‖ψ‖ ^ 2 := by
    have e1 : (∫ q,
          (Real.sqrt (W q.1 q.2) * (((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2
          ∂(μ.prod μ))
        = ∫ q, W q.1 q.2 * ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) q.1)) ^ 2
          ∂(μ.prod μ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only []
      rw [mul_pow, Real.sq_sqrt (hWnn q.1 q.2)]
    rw [e1, prod_W_mul_sq_fst W p hW hdeg ψ, norm_sq_eq_integral ψ]
  have hG2int : (∫ q,
        (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2
        ∂(μ.prod μ))
      = p * ‖φ‖ ^ 2 := by
    have e1 : (∫ q,
          (Real.sqrt (W q.1 q.2) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2
          ∂(μ.prod μ))
        = ∫ q, W q.1 q.2 * ((((φ : Lp ℝ 2 μ) : Ω → ℝ) q.2)) ^ 2
          ∂(μ.prod μ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only []
      rw [mul_pow, Real.sq_sqrt (hWnn q.1 q.2)]
    rw [e1, prod_W_mul_sq_snd W p hW hdeg φ, norm_sq_eq_integral φ]
  rw [inner_K_eq_double W β θ γ hW K hK ψ φ]
  have hle : (∫ x, ∫ y, W x y *
      ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ ∂μ)
      ≤ Real.sqrt ((p * ‖ψ‖ ^ 2) * (p * ‖φ‖ ^ 2)) := by
    have hX : (∫ x, ∫ y, W x y *
        ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y))
        ∂μ ∂μ) ^ 2
        ≤ (p * ‖ψ‖ ^ 2) * (p * ‖φ‖ ^ 2) := by
      rw [← hFGint, ← hF2int, ← hG2int]
      exact hCS
    calc (∫ x, ∫ y, W x y *
        ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y))
        ∂μ ∂μ)
        ≤ |(∫ x, ∫ y, W x y *
          ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y))
          ∂μ ∂μ)| := le_abs_self _
      _ = Real.sqrt ((∫ x, ∫ y, W x y *
          ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y))
          ∂μ ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((p * ‖ψ‖ ^ 2) * (p * ‖φ‖ ^ 2)) :=
          Real.sqrt_le_sqrt hX
  have hsqrt : Real.sqrt ((p * ‖ψ‖ ^ 2) * (p * ‖φ‖ ^ 2)) = p * ‖ψ‖ * ‖φ‖ := by
    have e : (p * ‖ψ‖ ^ 2) * (p * ‖φ‖ ^ 2) = (p * ‖ψ‖ * ‖φ‖) ^ 2 := by ring
    rw [e, Real.sqrt_sq (by positivity)]
  calc (β * θ / γ) * (∫ x, ∫ y, W x y *
      ((((ψ : Lp ℝ 2 μ) : Ω → ℝ) x) * (((φ : Lp ℝ 2 μ) : Ω → ℝ) y)) ∂μ ∂μ)
      ≤ (β * θ / γ) * Real.sqrt ((p * ‖ψ‖ ^ 2) * (p * ‖φ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hc0
    _ = ((β * θ / γ) * p) * ‖ψ‖ * ‖φ‖ := by rw [hsqrt]; ring

/-- Operator norm bound at constant degree. -/
private theorem opNorm_le_of_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (β θ γ p : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hγ : 0 < γ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hW : IsGraphon W) (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x =>
        (β * θ / γ) * ∫ y, W x y * φ y ∂μ)
    (hdeg : ∀ x, graphonDegree μ W x = p) : ‖K‖ ≤ (β * θ / γ) * p := by
  have hc0p : 0 ≤ (β * θ / γ) * p := by
    have hc0 : 0 < β * θ / γ := by positivity
    have hp0 : 0 ≤ p := (Set.mem_Icc.mp hp).1
    positivity
  refine ContinuousLinearMap.opNorm_le_bound K hc0p fun φ => ?_
  have hbil := inner_K_le_of_const W β θ γ p hβ hθ hγ hp hW K hK hdeg (K φ) φ
  rw [real_inner_self_eq_norm_sq] at hbil
  by_cases h0 : ‖K φ‖ = 0
  · rw [h0]
    exact mul_nonneg hc0p (norm_nonneg _)
  · have hpos : 0 < ‖K φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 : ‖K φ‖ * ‖K φ‖ ≤ ‖K φ‖ * (((β * θ / γ) * p) * ‖φ‖) := by
      calc ‖K φ‖ * ‖K φ‖ = ‖K φ‖ ^ 2 := (pow_two _).symm
        _ ≤ (((β * θ / γ) * p) * ‖K φ‖) * ‖φ‖ := hbil
        _ = ‖K φ‖ * (((β * θ / γ) * p) * ‖φ‖) := by ring
    exact le_of_mul_le_mul_left h2 hpos

/-- The mean degree at constant degree. -/
private theorem meanDegree_eq_of_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ) (p : ℝ)
    (hdeg : ∀ x, graphonDegree μ W x = p) : meanDegree μ W = p := by
  have e1 : (∫ x, graphonDegree μ W x ∂μ) = ∫ _ : Ω, p ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => hdeg x)
  calc meanDegree μ W = ∫ x, graphonDegree μ W x ∂μ := rfl
    _ = ∫ _ : Ω, p ∂μ := e1
    _ = p := by simp [integral_const]

/-- **Regular graphons minimize `R₀` at fixed mean degree** (Delmas, Dronnier and Zitt, Corollary
1.8 via Lemma 6.2 and Proposition 3.3). Fix `p ∈ [0, 1]` and constants `β, θ, γ > 0`. For a graphon
`W` on a probability space with next-generation operator `K` of kernel `β θ W / γ`, if the mean
degree satisfies `d_W ≥ p` then `R₀ = gelfandRadius K ≥ β θ p / γ`; if moreover `deg_W ≡ p`
(constant degree `p` everywhere) then `R₀ = β θ p / γ`. Hence the homogeneous (regular) contact
structure attains the smallest reproduction number among graphons of mean degree at least `p`; the
constant graphon `W ≡ p` is such a minimizer, since it is a graphon with `deg_W ≡ p`.

Sources: Delmas, Dronnier and Zitt (2020), Corollary 1.8; Lemma 6.2 (degree
bounds on `R₀`), Remark 6.4 (the value at constant degree), Proposition 3.3 (Collatz–Wielandt
inequality). -/
public theorem minimizes_R0_of_constantDegree {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Ω → Ω → ℝ) (β θ γ p : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (hγ : 0 < γ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x => (β * θ / γ) * ∫ y, W x y * φ y ∂μ) :
    (meanDegree μ W ≥ p → β * θ * p / γ ≤ gelfandRadius K) ∧
    ((∀ x, graphonDegree μ W x = p) → gelfandRadius K = β * θ * p / γ) := by
  have heq : β * θ * p / γ = (β * θ / γ) * p := by ring
  constructor
  · intro hmean
    rw [heq]
    exact gelfandRadius_lower_of_mean_ge W β θ γ p hβ hθ hγ hp hW K hK hmean
  · intro hdeg
    have hmean : meanDegree μ W = p := meanDegree_eq_of_const W p hdeg
    have hlo : (β * θ / γ) * p ≤ gelfandRadius K :=
      gelfandRadius_lower_of_mean_ge W β θ γ p hβ hθ hγ hp hW K hK
        (le_of_eq hmean.symm)
    have hhi : gelfandRadius K ≤ (β * θ / γ) * p :=
      (gelfandRadius_le_norm K).trans
        (opNorm_le_of_const W β θ γ p hβ hθ hγ hp hW K hK hdeg)
    rw [heq]
    exact le_antisymm hhi hlo

end WantedExt.Biology.Epidemiology.RegularGraphonMinimizesReproductionWanted
