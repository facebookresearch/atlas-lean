/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringPatterns
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Probability.BayesianInverse.GaussianForward
public import MathlibExt.Probability.HellingerMap
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# Identifying isotropic growth from a Schnakenberg pattern

The reference-domain diffusion and dilution coefficients are derived separately. The no-flux
system is specified by testing its conservation law on the initial domain without a boundary
term. The terminal observation consists of both concentrations, modulo equality almost
everywhere. A continuous log-rate parameter enforces positivity and both known sizes without
asking a nondegenerate Gaussian measure on a vector space to be supported on positive functions.
-/

@[expose] public section

namespace Biology.BayesianSchnakenbergGrowth

open MeasureTheory ProbabilityTheory Metric Set
open MathlibExt.Biology.Dynamics.TuringPatterns (schnakenberg)
open MathlibExt.Probability.BayesianInverse MathlibExt.Probability.HellingerDistance
open scoped ContDiff Topology

noncomputable section

/-- For a twice continuously differentiable scalar concentration on a finite-dimensional real
inner product space and a positive dilation `s`, the physical Laplacian at `s • x` is the
reference Laplacian of the pullback at `x`, divided by `s²`.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), equation (3), diffusion term.
-/
theorem laplacian_dilation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) {s : ℝ} (hs : 0 < s) (x : E) :
    Laplacian.laplacian f (s • x) = Laplacian.laplacian (fun z ↦ f (s • z)) x / s ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hs.ne')]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_const_smul s hf, smul_apply, smul_eq_mul,
    ← Finset.mul_sum, mul_comm _ (s ^ 2)]

/-- In dimension `m`, at a time when the isotropic scale has derivative `v` and positive value
`ρ(t)`, the derivative of the volume multiplier `ρᵐ`, divided by that multiplier, is `m v/ρ`.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), equation (3), dilution term.
-/
theorem relativeVolumeRate (m : ℕ) {ρ : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt ρ v t)
    (hp : 0 < ρ t) : deriv (fun τ ↦ ρ τ ^ m) t / ρ t ^ m = m * v / ρ t := by
  cases m with
  | zero => simp
  | succ n =>
    rw [(h.fun_pow (n + 1)).deriv]
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hp.ne']

/-- At a material point `x` of an `m`-dimensional isotropic dilation, suppose `ρ(t)>0`, `ρ`
has derivative `s` there, the physical field is spatially `C²` at that time (on the ambient
space), and its value along the material trajectory has derivative `v`. Then conservation of
`ρᵐ u` with physical diffusivity `D` and reaction `F` is equivalent to the reference equation
with dilution `m s/ρ` and diffusion coefficient `D/ρ²`. Apply once per species, with `D=1,d`
and its respective Schnakenberg reaction.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), equations (3)–(4).
-/
theorem material_balance_iff {m : ℕ} {ρ : ℝ → ℝ} {t s v : ℝ} (hρ : HasDerivAt ρ s t)
    (hpos : 0 < ρ t) (x : EuclideanSpace ℝ (Fin m)) {u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hspace : ContDiff ℝ 2 (u t)) (htime : HasDerivAt (fun τ ↦ u τ (ρ τ • x)) v t) (D F : ℝ) :
    deriv (fun τ ↦ ρ τ ^ m * u τ (ρ τ • x)) t = ρ t ^ m *
        (D * Laplacian.laplacian (u t) (ρ t • x) + F) ↔
      v + m * s / ρ t * u t (ρ t • x) =
        D / ρ t ^ 2 * Laplacian.laplacian (fun z ↦ u t (ρ t • z)) x + F := by
  let J := ρ t ^ m
  have hJ : J ≠ 0 := pow_ne_zero _ hpos.ne'
  have hd := hρ.fun_pow m
  have hlog := relativeVolumeRate m hρ hpos
  rw [hd.deriv, div_eq_iff hJ] at hlog
  have hmass : deriv (fun τ ↦ ρ τ ^ m * u τ (ρ τ • x)) t =
      (m * ρ t ^ (m - 1) * s) * u t (ρ t • x) + J * v := (hd.mul htime).deriv
  rw [hmass, hlog, laplacian_dilation hspace hpos x]
  change _ * J * _ + J * v = J * _ ↔ _
  constructor <;> intro h
  · apply (mul_left_cancel₀ hJ)
    linear_combination h
  · linear_combination J * h

/-- For a continuous log-rate coordinate on `[0,1]`, `Q(s)` integrates its constant extension
from `0` to `s` (with the oriented interval convention).
Sources: derived here to parametrize the fixed endpoint sizes of Campillo-Funollet, Venkataraman
and Madzvamuse (2019), Proposition 2.
-/
def logPrimitive (q : C(unitInterval, ℝ)) (s : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..s, q (projIcc 0 1 zero_le_one z)

/-- For horizon `T` and terminal size `R`, let `s = t/T` and `Q(s) = ∫₀ˢ q` for a continuous
log-rate coordinate on `[0,1]`, constantly extended beyond the endpoints. The scale is
`exp (s log R + Q(s) - s Q(1))`. For the physical interpretation `T,R > 0`.
Sources: endpoint and positivity constraints in Campillo-Funollet, Venkataraman and Madzvamuse
(2019), immediately before Proposition 2; this continuous log-rate parametrization is derived here.
-/
def growthScale (T R : ℝ) (q : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  Real.exp (t / T * Real.log R + logPrimitive q (t / T) - t / T * logPrimitive q 1)

/-- At zero log-rate coordinate the growth is `exp ((t/T) log R)`, including the stationary
case `R = 1`. No positivity assumptions are needed for the identity of total real functions.
Sources: derived here from the fixed-endpoint parametrization for Campillo-Funollet,
Venkataraman and Madzvamuse (2019), Proposition 2.
-/
theorem growthScale_zeroCoordinate (T R t : ℝ) :
    growthScale T R 0 t = Real.exp (t / T * Real.log R) := by
  simp [growthScale, logPrimitive]

/-- For positive horizon and final size and any continuous log-rate coordinate, the growth is
`C¹`, is strictly positive at every time, starts at one, and ends at the prescribed size.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), assumptions of Proposition 2;
the verification for the log-rate coordinates is derived here.
-/
theorem growthScale_admissible {T R : ℝ} (hT : 0 < T) (hR : 0 < R) (q : C(unitInterval, ℝ)) :
    ContDiff ℝ 1 (growthScale T R q) ∧ (∀ t, 0 < growthScale T R q t) ∧
      growthScale T R q 0 = 1 ∧ growthScale T R q T = R := by
  have hq : Continuous (fun s : ℝ ↦ q (projIcc 0 1 zero_le_one s)) :=
    q.continuous.comp continuous_projIcc
  have hprim : ContDiff ℝ 1 (logPrimitive q) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun s ↦ (hq.integral_hasStrictDerivAt 0 s).hasDerivAt.differentiableAt, ?_⟩
    have hd : deriv (logPrimitive q) = fun s ↦ q (projIcc 0 1 zero_le_one s) :=
      funext fun s ↦ (hq.integral_hasStrictDerivAt 0 s).hasDerivAt.deriv
    rwa [hd]
  refine ⟨?_, fun _ ↦ Real.exp_pos _, ?_, ?_⟩
  · unfold growthScale
    fun_prop
  · simp [growthScale, logPrimitive]
  · simp [growthScale, hT.ne', Real.exp_log hR]

/-- Every positive `C¹` scale on `[0,T]` with `T > 0`, initial value one and final size `R`
is represented on the whole interval by a continuous log-rate coordinate. This is surjectivity
onto the physical profiles, not uniqueness of the coordinate (adding a constant does not change
the scale).
Sources: derived here by integrating the derivative of the logarithm; the admissible profiles
are those of Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 2, with `C¹`
regularity up to the endpoints. This does not cover merely interior-`C¹` profiles such as
`1 + √t` with an unbounded derivative at zero.
-/
theorem exists_growthScale_eqOn {T R : ℝ} (hT : 0 < T) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < ρ t)
    (h₀ : ρ 0 = 1) (h₁ : ρ T = R) :
    ∃ q : C(unitInterval, ℝ), EqOn (growthScale T R q) ρ (Icc 0 T) := by
  let L := fun s : ℝ ↦ Real.log (ρ (T * s))
  have hm : MapsTo (fun s : ℝ ↦ T * s) unitInterval (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hT.le).trans_eq (mul_one _)⟩
  have hL : ContDiffOn ℝ 1 L unitInterval :=
    (hρ.comp (contDiff_const.mul contDiff_id).contDiffOn hm).log fun s hs ↦ (hp _ (hm hs)).ne'
  have hu : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  let q : C(unitInterval, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp
    (hL.continuousOn_derivWithin hu le_rfl)⟩
  have hq := q.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hQ (s : ℝ) (hs : s ∈ unitInterval) : logPrimitive q s = L s - L 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hL.continuousOn.mono (Icc_subset_Icc_right hs.2)) _ (hq.intervalIntegrable _ _)
    intro x hx
    have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hs.2⟩
    have hxn : unitInterval ∈ 𝓝 x := Icc_mem_nhds hxi.1 hxi.2
    have hxc : x ∈ unitInterval := ⟨hxi.1.le, hxi.2.le⟩
    change HasDerivAt L (q (projIcc 0 1 zero_le_one x)) x
    rw [projIcc_of_mem _ hxc]
    exact ((hL.differentiableOn one_ne_zero x hxc).hasDerivWithinAt).hasDerivAt hxn
  refine ⟨q, fun t ht ↦ ?_⟩
  have hs : t / T ∈ unitInterval := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have ht' : T * (t / T) = t := by field_simp
  simp [growthScale, hQ (t / T) hs, hQ 1 unitInterval.one_mem, L, ht', h₀, h₁,
    Real.exp_log (hp t ht)]

/-- For `T,R > 0`, send a continuous log-rate coordinate to its physical scale, restricted to
`[0,T]` as a continuous function. The image has fixed endpoints, is positive, and is `C¹` up to
both endpoints; values of the extension outside the experiment are not observed.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 2; this restriction
uses the parametrization of `growthScale_admissible`.
-/
def physicalGrowthProfile {T R : ℝ} (hT : 0 < T) (hR : 0 < R) (q : C(unitInterval, ℝ)) :
    C(Icc 0 T, ℝ) :=
  ⟨fun t ↦ growthScale T R q t,
    (growthScale_admissible hT hR q).1.continuous.comp continuous_subtype_val⟩

/-- For positive horizon and prescribed final size, the map from continuous log-rate coordinates
to physical profiles on the experimental interval is Borel measurable in the uniform topology.
Sources: derived here for the growth identification in Campillo-Funollet, Venkataraman and
Madzvamuse (2019), Proposition 2.
-/
theorem measurable_physicalGrowthProfile {T R : ℝ} (hT : 0 < T) (hR : 0 < R) :
    Measurable (physicalGrowthProfile hT hR) := by
  have hm (s : ℝ) : Measurable (fun q ↦ logPrimitive q s) := by
    have hc : Continuous (fun z : C(unitInterval, ℝ) × ℝ ↦ z.1 (projIcc 0 1 zero_le_one z.2)) := by
      fun_prop
    simp only [logPrimitive, intervalIntegral.intervalIntegral_eq_integral_uIoc]
    have hk : Measurable (fun _ : C(unitInterval, ℝ) ↦ (if 0 ≤ s then 1 else -1 : ℝ)) :=
      measurable_const
    exact hk.smul
      (hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (uIoc 0 s))).measurable
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun q ↦ Real.exp (_ + logPrimitive q _ - _ * logPrimitive q 1))
  exact Real.measurable_exp.comp ((measurable_const.add (hm _)).sub (measurable_const.mul (hm 1)))

local notation:max "Space" m:arg => EuclideanSpace ℝ (Fin m)

open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- On a bounded Lipschitz reference domain `Ω` in `ℝᵐ`, with `ρ` the dilation, `D` the diffusion
coefficient and `F` the full reaction, this is the zero-flux balance for a scalar concentration
`w` on `[0,T]`. Concentrations are nonnegative and square integrable; at interior times they are
spatially `C¹` on `Ω` with square-integrable gradient. Every smooth compactly supported ambient
test `ψ` has continuous reference mass `ρᵐ ∫Ω wψ` through both endpoints, and its derivative is
`ρᵐ (∫Ω Fψ - D/ρ² ∫Ω ∇w·∇ψ)`, with integrable terms. Tests need not vanish on the boundary.
The one-sided Lipschitz boundary hypothesis excludes interior slits with two coincident faces.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), equation (3); integrated
conservation form of its homogeneous Neumann problem.
-/
def NoFluxBalance {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) (T D : ℝ) (ρ : ℝ → ℝ)
    (w F : ℝ → Space m → ℝ) : Prop :=
  IsBoundedLipschitzDomain Ω ∧
  (∀ t ∈ Icc 0 T, MemLp (w t) 2 (volume.restrict Ω) ∧ ∀ x ∈ Ω, 0 ≤ w t x) ∧
  (∀ t ∈ Ioo 0 T, ContDiffOn ℝ 1 (w t) Ω ∧ MemLp (gradient (w t)) 2 (volume.restrict Ω)) ∧
  ∀ ψ : Space m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    let mass := fun t ↦ ρ t ^ m * ∫ x in Ω, w t x * ψ x
    ContinuousOn mass (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T,
      let flux := fun x ↦ inner ℝ (gradient (w t) x) (gradient ψ x)
      let prod := fun x ↦ F t x * ψ x
      IntegrableOn flux Ω ∧ IntegrableOn prod Ω ∧
      HasDerivAt mass (ρ t ^ m * ((∫ x in Ω, prod x) - D / ρ t ^ 2 * ∫ x in Ω, flux x)) t

/-- For fixed reference domain `Ω`, horizon `T`, parameters `a,b,d,γ`, initial fields `u₀,v₀`,
and physical growth `ρ`, the terminal pair `z` in `L²(Ω)²` is attainable if two fields obey
the zero-flux balances with diffusion coefficients `1,d` and reactions `γ(a-u+u²v), γ(b-u²v)`,
start at the initial fields, and end at `z`, both equalities almost everywhere on `Ω`.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), equations (3)–(4) and Example 1.
-/
def IsTerminalValue {m : ℕ} (Ω : Set (Space m)) (T a b d γ : ℝ) (u₀ v₀ : Space m → ℝ)
    (ρ : ℝ → ℝ) (z : Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  ∃ u v : ℝ → Space m → ℝ,
    NoFluxBalance Ω T 1 ρ u (fun t x ↦ γ * schnakenberg a b ![u t x, v t x] 0) ∧
    NoFluxBalance Ω T d ρ v (fun t x ↦ γ * schnakenberg a b ![u t x, v t x] 1) ∧
    u 0 =ᵐ[volume.restrict Ω] u₀ ∧ v 0 =ᵐ[volume.restrict Ω] v₀ ∧
    u T =ᵐ[volume.restrict Ω] ⇑z.1 ∧ v T =ᵐ[volume.restrict Ω] ⇑z.2

/-- For the specified domain, times, rates and initial data, `G` gives the unique attainable
terminal pair for each physical growth represented by `q`: for every profile `ρ` agreeing with
its scale on `[0,T]`, a pair `z` is attained if and only if `z = G q`. In particular the
criterion requires a solution, not just agreement between solutions if any happen to exist.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), §2 (a well-defined observation
operator) and Proposition 2 (domain growth).
-/
def IsTerminalPattern {m : ℕ} (Ω : Set (Space m)) (T R a b d γ : ℝ) (u₀ v₀ : Space m → ℝ)
    (G : C(unitInterval, ℝ) → Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  ∀ q ρ, EqOn ρ (growthScale T R q) (Icc 0 T) → ∀ z,
    IsTerminalValue Ω T a b d γ u₀ v₀ ρ z ↔ z = G q

/-- For fixed model parameters, domain and initial data, if `G` gives the unique attainable
terminal pair and two log-rate coordinates give the same growth on `[0,T]`, their observations
are equal as pairs of `L²(Ω)` fields.
Sources: derived here from the physical forward operator in Campillo-Funollet, Venkataraman
and Madzvamuse (2019), Proposition 2.
-/
theorem IsTerminalPattern.eq_of_profile {m : ℕ} {Ω : Set (Space m)} {T R a b d γ : ℝ}
    {u₀ v₀ : Space m → ℝ} {G : C(unitInterval, ℝ) →
      Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)}
    (hG : IsTerminalPattern Ω T R a b d γ u₀ v₀ G) {p q : C(unitInterval, ℝ)}
    (h : EqOn (growthScale T R p) (growthScale T R q) (Icc 0 T)) : G p = G q :=
  (hG q _ h _).mp ((hG p _ (fun _ _ ↦ rfl) _).mpr rfl)

/-- Let `G` be the pair of terminal concentration fields in `L²(Ω)`, with a subexponential
quadratic bound at every positive exponent and a Lipschitz constant on each parameter ball.
For a Borel Gaussian prior on continuous log-rate coordinates and any bounded linear observation
`B` of the terminal fields (including whitening), the posterior for `‖y-B(G(q))‖²` has positive
normalizer and mass one at every datum, and is Hellinger Lipschitz on bounded data balls.
The conclusion needs only the two estimates, not the equation that supplied them.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Propositions 1–2; composition
with a bounded linear observation is derived here.
-/
theorem terminalPattern_posterior {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure C(unitInterval, ℝ)) [IsGaussian μ]
    {G : C(unitInterval, ℝ) → Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)}
    (B : (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) →L[ℝ] Y)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p, ‖G p‖ ≤ Real.exp (ε * ‖p‖ ^ 2 + M))
    (hl : ∀ r : ℝ, 0 < r → ∃ K, LipschitzOnWith K G (ball 0 r)) :
    (∀ y : Y, 0 < normalizer μ (fun p ↦ ‖y - B (G p)‖ ^ 2) ∧
      IsProbabilityMeasure (posterior μ fun p ↦ ‖y - B (G p)‖ ^ 2)) ∧
    ∀ r : ℝ, 0 ≤ r → ∃ C ≥ 0, ∀ y y' : Y, ‖y‖ ≤ r → ‖y'‖ ≤ r →
      hellingerDist (posterior μ fun p ↦ ‖y - B (G p)‖ ^ 2)
        (posterior μ fun p ↦ ‖y' - B (G p)‖ ^ 2) ≤ C * ‖y - y'‖ := by
  apply gaussian_squaredMisfit_wellPosed μ (G := fun p ↦ B (G p))
  · intro ε hε
    obtain ⟨M, hM⟩ := hg ε hε
    refine ⟨M + ‖B‖, fun p ↦ (B.le_opNorm _).trans ?_⟩
    rw [← add_assoc, Real.exp_add]
    exact (mul_le_mul (le_trans (by linarith : ‖B‖ ≤ ‖B‖ + 1) (Real.add_one_le_exp _))
      (hM p) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  · intro r hr
    obtain ⟨K, hK⟩ := hl r hr
    exact ⟨_, B.lipschitzWith.comp_lipschitzOnWith hK⟩

/-- Suppose the horizon and final size are positive, the log-rate coordinates have a Borel
Gaussian prior, and the terminal `L²` pattern map has the subexponential bound at every positive
exponent and is Lipschitz on parameter balls. With any bounded linear observation `B`, push the
posterior proportional to `exp (-‖y-B(G q)‖²)` through the physical growth map on `[0,T]`.
This law on paths, not coordinates, has mass one for every datum and is Hellinger Lipschitz
on bounded data balls, even when several coordinates represent the same trajectory. The
paths modeled here are positive `C¹[0,T]` profiles with prescribed endpoint sizes.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Propositions 1–2; passage to
the law on physical profiles uses Hellinger contraction under a measurable map.
-/
theorem physicalGrowth_posterior {m : ℕ} {Ω : Set (Space m)} {T R : ℝ}
    (hT : 0 < T) (hR : 0 < R) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure C(unitInterval, ℝ)) [IsGaussian μ]
    {G : C(unitInterval, ℝ) → Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)}
    (B : (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) →L[ℝ] Y)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p, ‖G p‖ ≤ Real.exp (ε * ‖p‖ ^ 2 + M))
    (hl : ∀ r : ℝ, 0 < r → ∃ K, LipschitzOnWith K G (ball 0 r)) :
    let law := fun y : Y ↦ (posterior μ (fun p ↦ ‖y - B (G p)‖ ^ 2)).map
      (physicalGrowthProfile hT hR)
    (∀ y, IsProbabilityMeasure (law y)) ∧ ∀ r : ℝ, 0 ≤ r → ∃ C ≥ 0, ∀ y y' : Y,
      ‖y‖ ≤ r → ‖y'‖ ≤ r → hellingerDist (law y) (law y') ≤ C * ‖y - y'‖ := by
  let P := fun y : Y ↦ posterior μ (fun p ↦ ‖y - B (G p)‖ ^ 2)
  obtain ⟨hprob, hdist⟩ := terminalPattern_posterior μ B hg hl
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨K, hK⟩ := hl (‖p‖ + 1) (by positivity)
    have hp : p ∈ ball (0 : C(unitInterval, ℝ)) (‖p‖ + 1) := by simp
    exact (hK.continuousOn p hp).continuousAt (isOpen_ball.mem_nhds hp)
  have hm := measurable_physicalGrowthProfile hT hR
  have hμ (y : Y) : μ ≪ P y := by
    have hΦ : Measurable (fun p ↦ ‖y - B (G p)‖ ^ 2) :=
      ((continuous_const.sub (B.continuous.comp hG)).norm.pow 2).measurable
    apply withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp hΦ.neg).div_const _)).aemeasurable
    exact Filter.Eventually.of_forall fun p ↦ (ENNReal.ofReal_pos.mpr
      (div_pos (Real.exp_pos _) (hprob y).1)).ne'
  refine ⟨fun y ↦ (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (hprob y).2,
    fun r hr ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hdist r hr
  refine ⟨C, hC, fun y y' hy hy' ↦ ?_⟩
  let _ : IsProbabilityMeasure (P y) := (hprob y).2
  let _ : IsProbabilityMeasure (P y') := (hprob y').2
  have hac : P y ≪ P y' := (withDensity_absolutelyContinuous μ _).trans (hμ y')
  exact (hellingerDist_map_le_of_ac hac hm).trans (h y y' hy hy')

end

end Biology.BayesianSchnakenbergGrowth
