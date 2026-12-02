/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive bounded trajectories and the Cohen–Grossberg Lyapunov function

For a finite Cohen–Grossberg system satisfying `StandingHypotheses`, with continuously
differentiable signal functions on `(0, ∞)` and positive lower integration limits,
`hasDerivAt_lyapunov` computes the derivative of the Lyapunov function along a solution at any
time at which every coordinate is positive. The derivative is a sum of nonpositive terms.

`pos_and_bounded` shows that any forward solution with positive initial coordinates stays
positive and bounded under `StandingHypotheses` and `BoundaryHypotheses`. A first contact
with zero contradicts either an inward-pointing velocity or divergence of the integral
of the reciprocal amplification. Above a common threshold, each coordinate decreases.

## References

* Michael A. Cohen and Stephen Grossberg, *Absolute stability of global pattern formation and
  parallel memory storage by competitive neural networks*, IEEE Transactions on Systems, Man,
  and Cybernetics SMC-13(5) (1983), 815–826. Eq. (1) and hypotheses a)–d), p. 819;
  Eqs. (21)–(22), p. 818; Lemma 1 and Eqs. (33)–(38), p. 819; Proposition 1 and Eq. (39),
  and the positive lower limits of Proposition 2, p. 820.
  https://sites.bu.edu/steveg/files/2016/06/CohGro1983IEEE.pdf
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.CohenGrossbergWanted

open Filter MeasureTheory Topology

variable {ι : Type*} [Fintype ι]

/-- Hypotheses e) and f) of Theorem 1 of Cohen and Grossberg (1983, Eqs. (33)–(36)): for each
`i`, `b_i(ξ) - c_ii d_i(ξ)` is eventually at most some negative constant as `ξ → ∞` (negative
upper limit); and either `b_i(ξ) → ∞` as `ξ → 0⁺`, or `b_i` has a finite limit at `0⁺` and
`∫_0^ε dξ / a_i(ξ) = ∞` for some `ε > 0`. -/
structure BoundaryHypotheses (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) : Prop where
  limsup_neg : ∀ i, ∃ c < 0, ∀ᶠ ξ in atTop, b i ξ - C i i * d i ξ ≤ c
  boundary : ∀ i, Tendsto (b i) (𝓝[>] 0) atTop ∨
    ((∃ L, Tendsto (b i) (𝓝[>] 0) (𝓝 L)) ∧
      ∃ ε > 0, ∫⁻ ξ in Set.Ioc 0 ε, ENNReal.ofReal (1 / a i ξ) = ⊤)

end WantedExt.Biology.Neuroscience.CohenGrossbergWanted

namespace Domains.Biology.Neuroscience.CohenGrossberg

open Filter MeasureTheory Set Topology

variable {ι : Type*} [Fintype ι]

/-- The vector field of the Cohen–Grossberg system (Eq. (1)):
`x_i' = a_i(x_i) [b_i(x_i) - ∑_k c_ik d_k(x_k)]`. -/
noncomputable def field (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => a i (x i) * (b i (x i) - ∑ k, C i k * d k (x k))

/-- The Cohen–Grossberg Lyapunov function with lower limits `λ_i` (Eqs. (21)–(22) and
Proposition 2): `V(x) = -∑_i ∫_{λ_i}^{x_i} b_i d_i' + (1/2) ∑_{j,k} c_jk d_j(x_j) d_k(x_k)`. -/
noncomputable def lyapunov (b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (lowerLimit : ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  -(∑ i, ∫ ξ in lowerLimit i..x i, b i ξ * deriv (d i) ξ) +
    (1 / 2) * ∑ j, ∑ k, C j k * d j (x j) * d k (x k)

/- **Coordinate velocity via matrix multiplication.** The interaction input to coordinate `i`
is the `i`th entry of the product of `C` with the vector of signal values. -/
theorem field_apply (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    field a b d C x i = a i (x i) * (b i (x i) - C.mulVec (fun k => d k (x k)) i) := rfl

/- **Lyapunov function as an integral term plus a quadratic form.** The interaction energy is
half the dot product of the signal vector with its image under `C`. -/
theorem lyapunov_eq (b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (lowerLimit x : ι → ℝ) :
    lyapunov b d C lowerLimit x =
      -(∑ i, ∫ ξ in lowerLimit i..x i, b i ξ * deriv (d i) ξ) +
        (1 / 2) * dotProduct (fun i => d i (x i)) (C.mulVec fun i => d i (x i)) := by
  simp only [lyapunov, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm]

/-- Hypotheses a)–d) of Theorem 1 of Cohen and Grossberg (1983): `C` is symmetric with
nonnegative entries; each `a_i` is continuous on `[0, ∞)` and positive on `(0, ∞)`; each `b_i`
is continuous on `(0, ∞)`; each `d_i` is nonnegative, differentiable and nondecreasing on
`[0, ∞)`. The source's c) states `d_i(ξ) ≥ 0` for every real `ξ`; here nonnegativity is assumed
only on the modeled ray `[0, ∞)`. -/
structure StandingHypotheses (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) : Prop where
  symm : ∀ i j, C i j = C j i
  nonneg : ∀ i j, 0 ≤ C i j
  continuousOn_a : ∀ i, ContinuousOn (a i) (Set.Ici 0)
  pos_a : ∀ i ξ, 0 < ξ → 0 < a i ξ
  continuousOn_b : ∀ i, ContinuousOn (b i) (Set.Ioi 0)
  nonneg_d : ∀ i ξ, 0 ≤ ξ → 0 ≤ d i ξ
  differentiableOn_d : ∀ i, DifferentiableOn ℝ (d i) (Set.Ici 0)
  monotoneOn_d : ∀ i, MonotoneOn (d i) (Set.Ici 0)

/-- **The Lyapunov identity** (Cohen and Grossberg 1983, Proposition 1, Eqs. (21)–(22), with
the lower limits of Proposition 2). Assume hypotheses a)–d) (`StandingHypotheses`) and that each
`d_i` is continuously differentiable on `(0, ∞)`. Let `λ_i > 0`, and let `x` be a solution of
Eq. (1) at time `t` (`x` has derivative `field (x t)` at `t`) with every coordinate of `x t`
positive. Then `t ↦ V(x t)` has derivative
`-∑_i a_i(x_i) d_i'(x_i) [b_i(x_i) - ∑_k c_ik d_k(x_k)]²` at `t`, and this derivative is `≤ 0`.

Source: Cohen and Grossberg (1983), Proposition 1. -/
theorem hasDerivAt_lyapunov (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ)
    (hstd : StandingHypotheses a b d C) (hd : ∀ i, ContDiffOn ℝ 1 (d i) (Set.Ioi 0))
    (lowerLimit : ι → ℝ) (hlow : ∀ i, 0 < lowerLimit i) (x : ℝ → ι → ℝ) (t : ℝ)
    (hx : HasDerivAt x (field a b d C (x t)) t) (hxt : ∀ i, 0 < x t i) :
    HasDerivAt (fun s => lyapunov b d C lowerLimit (x s))
        (-∑ i, a i (x t i) * deriv (d i) (x t i) *
          (b i (x t i) - ∑ k, C i k * d k (x t k)) ^ 2) t ∧
      -∑ i, a i (x t i) * deriv (d i) (x t i) *
          (b i (x t i) - ∑ k, C i k * d k (x t k)) ^ 2 ≤ 0 := by
  classical
  let v := field a b d C (x t)
  let p (i : ι) := deriv (d i) (x t i)
  let z (s : ℝ) (i : ι) := d i (x s i)
  have hcoord (i : ι) : HasDerivAt (fun s => x s i) (v i) t := (hasDerivAt_pi.mp hx) i
  have hz (i : ι) : HasDerivAt (fun s => z s i) (p i * v i) t := by
    have hdi := (hd i).differentiableOn one_ne_zero (x t i) (hxt i)
    exact (hdi.differentiableAt (isOpen_Ioi.mem_nhds (hxt i))).hasDerivAt.comp t (hcoord i)
  have hint (i : ι) : HasDerivAt (fun s => ∫ ξ in lowerLimit i..x s i, b i ξ * deriv (d i) ξ)
      (b i (x t i) * p i * v i) t := by
    have hc : ContinuousOn (fun ξ => b i ξ * deriv (d i) ξ) (Ioi 0) :=
      (hstd.continuousOn_b i).mul ((hd i).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
    have hsub : uIcc (lowerLimit i) (x t i) ⊆ Ioi (0 : ℝ) := by
      intro ξ hξ
      exact (lt_min (hlow i) (hxt i)).trans_le hξ.1
    have hct := hc.continuousAt (isOpen_Ioi.mem_nhds (hxt i))
    exact (intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ (hxt i)) hct).comp t (hcoord i)
  have hprod (j k : ι) : HasDerivAt (fun s => C j k * z s j * z s k)
      (C j k * (p j * v j) * z t k + C j k * z t j * (p k * v k)) t :=
    ((hz j).const_mul (C j k)).mul (hz k)
  -- Symmetry makes the two terms from the product rule have the same sum.
  have hswap : (∑ j, ∑ k, C j k * z t j * (p k * v k)) =
      ∑ j, ∑ k, C j k * (p j * v j) * z t k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hstd.symm k j]
    ring
  have hquad : (1 / 2 : ℝ) *
      (∑ j, ∑ k, (C j k * (p j * v j) * z t k + C j k * z t j * (p k * v k))) =
      ∑ j, (p j * v j) * ∑ k, C j k * z t k := by
    calc
      _ = ∑ j, ∑ k, C j k * (p j * v j) * z t k := by
        simp only [Finset.sum_add_distrib, hswap]
        ring
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  have hvalue : -(∑ i, b i (x t i) * p i * v i) +
      (∑ i, (p i * v i) * ∑ k, C i k * z t k) =
      -∑ i, a i (x t i) * p i * (b i (x t i) - ∑ k, C i k * z t k) ^ 2 := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [v, z]
    rw [field_apply, Matrix.mulVec_apply_eq_sum]
    ring
  constructor
  · have hI := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hint i
    have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hprod j k
    rw [← hvalue, ← hquad]
    simpa only [lyapunov_eq, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm, z] using hI.fun_neg.fun_add (hQ.const_mul (1 / 2))
  · refine neg_nonpos.mpr (Finset.sum_nonneg fun i _ => ?_)
    have hp : 0 ≤ deriv (d i) (x t i) := by
      rw [← derivWithin_of_isOpen isOpen_Ioi (hxt i)]
      exact ((hstd.monotoneOn_d i).mono Ioi_subset_Ici_self).derivWithin_nonneg
    exact mul_nonneg (mul_nonneg (hstd.pos_a i _ (hxt i)).le hp) (sq_nonneg _)

open WantedExt.Biology.Neuroscience.CohenGrossbergWanted (BoundaryHypotheses)

private theorem no_zero_of_reciprocal_lintegral {a y : ℝ → ℝ} {s T ε K : ℝ}
    (ha : ContinuousOn a (Ioi 0)) (ha_pos : ∀ r > 0, 0 < a r)
    (hsT : s < T) (hε : 0 < ε) (hK : 0 ≤ K)
    (hy : ContinuousOn y (Icc s T)) (hyT : y T = 0)
    (hy_pos : ∀ r ∈ Ico s T, 0 < y r)
    (hderiv : ∀ r ∈ Ioo s T, ∃ g : ℝ, -K ≤ g ∧ HasDerivAt y (a (y r) * g) r)
    (hinf : ∫⁻ z in Ioc 0 ε, ENNReal.ofReal (1 / a z) = ⊤) : False := by
  -- Integrate only away from zero. The finite rate bound controls all positive cutoffs.
  let f : ℝ → ℝ := fun z => 1 / a z
  let H : ℝ → ℝ := fun u => ∫ z in u..ε, f z
  have hf : ContinuousOn f (Ioi 0) := continuousOn_const.div ha fun z hz => (ha_pos z hz).ne'
  have hsub (l : ℝ) (hl : 0 < l) : uIcc l ε ⊆ Ioi (0 : ℝ) := fun _ hz =>
    (lt_min hl hε).trans_le hz.1
  have hH (l : ℝ) (hl : 0 < l) : HasDerivAt H (-f l) l :=
    intervalIntegral.integral_hasDerivAt_left (hf.mono (hsub l hl)).intervalIntegrable
      (hf.stronglyMeasurableAtFilter isOpen_Ioi _ hl)
      (hf.continuousAt (isOpen_Ioi.mem_nhds hl))
  have hbound (r : ℝ) (hr : r ∈ Ico s T) : H (y r) ≤ H (y s) + K * (T - s) := by
    have hcont : ContinuousOn (fun z => H (y z) - K * z) (Icc s r) := by
      have hHy : ContinuousOn (fun z => H (y z)) (Icc s r) := by
        intro z hz
        have hzy := (hy z ⟨hz.1, hz.2.trans hr.2.le⟩).mono (Icc_subset_Icc_right hr.2.le)
        exact (hH _ (hy_pos z ⟨hz.1, hz.2.trans_lt hr.2⟩)).continuousAt.comp_continuousWithinAt hzy
      exact hHy.sub (continuous_const.mul continuous_id).continuousOn
    have hcomp (z : ℝ) (hz : z ∈ Ioo s r) :
        ∃ g ≥ -K, HasDerivAt (fun u => H (y u) - K * u) (-g - K) z := by
      have hp := hy_pos z ⟨hz.1.le, hz.2.trans hr.2⟩
      obtain ⟨g, hge, hg⟩ := hderiv z ⟨hz.1, hz.2.trans hr.2⟩
      refine ⟨g, hge, ?_⟩
      have hd : HasDerivAt (fun u => H (y u) - K * u)
          (-f (y z) * (a (y z) * g) - K * 1) z :=
        ((hH _ hp).comp z hg).fun_sub ((hasDerivAt_id' z).const_mul K)
      dsimp only [f] at hd
      rwa [mul_one, neg_mul, one_div, ← mul_assoc, inv_mul_cancel₀ (ha_pos _ hp).ne', one_mul] at hd
    have hanti : AntitoneOn (fun z => H (y z) - K * z) (Icc s r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s r) hcont ?_ ?_
      · intro z hz
        rw [interior_Icc] at hz
        obtain ⟨_, _, hg⟩ := hcomp z hz
        exact hg.differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        obtain ⟨g, hge, hg⟩ := hcomp z hz
        rw [hg.deriv]
        linarith
    have hs := hanti (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
    dsimp at hs
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le s) hK]
  have hcut (l : ℝ) (hl : 0 < l) (hle : l ≤ ε) :
      (∫⁻ z in Ioc l ε, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal (H (y s) + K * (T - s)) := by
    have hspos := hy_pos s ⟨le_rfl, hsT⟩
    let q := min l (y s / 2)
    have hq : 0 < q := lt_min hl (by positivity)
    have hq' : q < y s := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨r, hr, hval⟩ := intermediate_value_Ioo' hsT.le hy
      (show q ∈ Ioo (y T) (y s) from ⟨hyT.symm ▸ hq, hq'⟩)
    have hqr : q ≤ ε := (min_le_left _ _).trans hle
    have hmono : (∫⁻ z in Ioc l ε, ENNReal.ofReal (f z)) ≤
        (∫⁻ z in Ioc q ε, ENNReal.ofReal (f z)) :=
      lintegral_mono_set (Ioc_subset_Ioc_left (min_le_left l (y s / 2)))
    refine hmono.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hqr]
    · exact ENNReal.ofReal_le_ofReal (by simpa only [hval] using hbound r ⟨hr.1.le, hr.2⟩)
    · exact ((hf.mono (hsub q hq)).intervalIntegrable (μ := volume)).1.integrable
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz =>
        div_nonneg zero_le_one (ha_pos z (hq.trans hz.1)).le
  let cut (n : ℕ) : ℝ := ε / (n + 1)
  have hc_pos (n : ℕ) : 0 < cut n := by dsimp [cut]; positivity
  have hc_le (n : ℕ) : cut n ≤ ε := by
    exact div_le_self hε.le (by simp)
  have hanti : Antitone cut := by
    intro m n hmn
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by gcongr)
  have hU : (⋃ n, Ioc (cut n) ε) = Ioc 0 ε := by
    ext z
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨n, hn, hle⟩
      exact ⟨(hc_pos n).trans hn, hle⟩
    · rintro ⟨hz, hle⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < z / ε by positivity)
      refine ⟨n, ?_, hle⟩
      calc
        cut n = (1 / ((n : ℝ) + 1)) * ε := by simp [cut, div_eq_inv_mul, mul_comm]
        _ < z / ε * ε := mul_lt_mul_of_pos_right hn hε
        _ = z := div_mul_cancel₀ z hε.ne'
  change (∫⁻ z in Ioc 0 ε, ENNReal.ofReal (f z)) = ⊤ at hinf
  rw [← hU, setLIntegral_iUnion_of_directed (fun z => ENNReal.ofReal (f z))] at hinf
  · have hfin : (⨆ n, ∫⁻ z in Ioc (cut n) ε, ENNReal.ofReal (f z)) ≤
        ENNReal.ofReal (H (y s) + K * (T - s)) := iSup_le fun n => hcut _ (hc_pos n) (hc_le n)
    rw [hinf, top_le_iff] at hfin
    exact ENNReal.ofReal_ne_top hfin
  · exact (show Monotone (fun n => Ioc (cut n) ε) from
      fun _ _ h => Ioc_subset_Ioc_left (hanti h)).directed_le

private theorem all_pos (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ)
    (hstd : StandingHypotheses a b d C) (hbdry : BoundaryHypotheses a b d C) (x : ℝ → ι → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (field a b d C (x t)) (Ici 0) t)
    (hx0 : ∀ i, 0 < x 0 i) : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := by
  let y (i : ι) (t : ℝ) := x t i
  have hx_c : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt
  have hc (i : ι) : ContinuousOn (y i) (Ici 0) := (continuous_apply i).comp_continuousOn hx_c
  have hd (i : ι) (r : ℝ) (hr : 0 < r) : HasDerivAt (y i)
      (a i (x r i) * (b i (x r i) - ∑ k, C i k * d k (x r k))) r := by
    rw [← Matrix.mulVec_apply_eq_sum, ← field_apply]
    exact ((hasDerivWithinAt_pi.mp (hx r hr.le)) i).hasDerivAt (Ici_mem_nhds hr)
  intro t ht j
  by_contra! hbad
  let S : Set ℝ := Icc 0 t ∩ ⋃ i, (y i ∘ fun r => max 0 r) ⁻¹' {0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_singleton.preimage ((hc i).comp_continuous (continuous_const.max continuous_id)
      (fun _ => le_max_left _ _)))
  have hn (r : ℝ) (hr : r ∈ S) : ∃ i, y i r = 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr.2
    exact ⟨i, by simpa only [mem_preimage, mem_singleton_iff, Function.comp_apply,
      max_eq_right hr.1.1] using hi⟩
  have hm (r : ℝ) (hr : r ∈ Icc 0 t) (i : ι) (hi : y i r = 0) : r ∈ S := by
    exact ⟨hr, mem_iUnion.mpr ⟨i, by simpa only [mem_preimage, mem_singleton_iff,
      Function.comp_apply, max_eq_right hr.1] using hi⟩⟩
  obtain ⟨r, hr, hj⟩ := intermediate_value_Icc' ht ((hc j).mono Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Icc (y j t) (y j 0) from ⟨hbad, (hx0 j).le⟩)
  obtain ⟨T, hT⟩ := hS.exists_isLeast ⟨r, hm r hr j hj⟩
  have hTs : T ∈ Icc 0 t := hT.1.1
  obtain ⟨i, hi⟩ := hn T hT.1
  have hTpos : 0 < T := lt_of_le_of_ne hTs.1 (fun e => (hx0 i).ne' (e ▸ hi))
  have hbefore (k : ι) (r : ℝ) (hr : r ∈ Ico 0 T) : 0 < y k r := by
    by_contra! hneg
    obtain ⟨z, hz, hv⟩ := intermediate_value_Icc' hr.1 ((hc k).mono Icc_subset_Ici_self)
      (show (0 : ℝ) ∈ Icc (y k r) (y k 0) from ⟨hneg, (hx0 k).le⟩)
    exact (not_le_of_gt (hz.2.trans_lt hr.2)) (hT.2 (hm z ⟨hz.1, hz.2.trans
      (hr.2.le.trans hTs.2)⟩ k hv))
  have hnonneg (k : ι) : ∀ r ∈ Icc 0 T, 0 ≤ y k r := by
    intro r hr
    by_contra! hneg
    obtain ⟨z, hz, hv⟩ := intermediate_value_Ioo' hr.1 ((hc k).mono Icc_subset_Ici_self)
      (show (0 : ℝ) ∈ Ioo (y k r) (y k 0) from ⟨hneg, hx0 k⟩)
    exact (not_le_of_gt (hz.2.trans_le hr.2)) (hT.2 (hm z ⟨hz.1.le, hz.2.le.trans
      (hr.2.trans hTs.2)⟩ k hv))
  let input : ℝ → ℝ := fun r => ∑ k, C i k * d k (x r k)
  have hinput : ContinuousOn input (Icc 0 T) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (((hstd.differentiableOn_d k).continuousOn).comp
      ((hc k).mono Icc_subset_Ici_self) (hnonneg k))
  obtain ⟨B, hB⟩ := (isCompact_Icc.bddAbove_image hinput)
  have hinput_le (r : ℝ) (hr : r ∈ Icc 0 T) : input r ≤ B := hB (mem_image_of_mem _ hr)
  have hleft : Tendsto (y i) (𝓝[<] T) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← hi, ← nhdsWithin_Ioo_eq_nhdsLT hTpos]
      exact ((hc i) T hTpos.le).mono fun _ hr => hr.1.le
    · exact mem_of_superset (Ioo_mem_nhdsLT hTpos) fun r (hr : r ∈ Ioo 0 T) =>
        hbefore i r ⟨hr.1.le, hr.2⟩
  have hnear (p : ℝ → Prop) (hp : ∀ᶠ r in 𝓝[<] T, p r) :
      ∃ s ∈ Ioo 0 T, ∀ r ∈ Ioo s T, p r := by
    obtain ⟨l, hl, h⟩ := (nhdsLT_basis_of_exists_lt ⟨0, hTpos⟩).eventually_iff.mp hp
    obtain ⟨s, hs, hsT⟩ := exists_between (max_lt hTpos hl)
    exact ⟨s, ⟨(le_max_left _ _).trans_lt hs, hsT⟩,
      fun r hr => h ⟨(le_max_right _ _).trans_lt (hs.trans hr.1), hr.2⟩⟩
  rcases hbdry.boundary i with hb | ⟨⟨L, hL⟩, ε, hε, hInt⟩
  · have hlarge : ∀ᶠ r in 𝓝[<] T, B ≤ b i (y i r) :=
      (tendsto_atTop.1 (hb.comp hleft)) B
    obtain ⟨s, hs, hsB⟩ := hnear _ hlarge
    have hmono : MonotoneOn (y i) (Icc s T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s T)
        (f' := fun r => a i (x r i) * (b i (x r i) - input r))
        ((hc i).mono (fun _ hr => hs.1.le.trans hr.1)) ?_ ?_
      · intro r hr
        rw [interior_Icc] at hr
        exact (hd i r (hs.1.trans hr.1)).hasDerivWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        exact mul_nonneg (hstd.pos_a i _ (hbefore i r ⟨(hs.1.trans hr.1).le, hr.2⟩)).le
          (sub_nonneg.mpr ((hinput_le r ⟨(hs.1.trans hr.1).le, hr.2.le⟩).trans (hsB r hr)))
    have hle := hmono (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2.le
    exact (hbefore i s ⟨hs.1.le, hs.2⟩).not_ge (hi ▸ hle)
  · have hlow : ∀ᶠ r in 𝓝[<] T, L - 1 < b i (y i r) :=
      (hL.comp hleft).eventually (Ioi_mem_nhds (sub_lt_self _ zero_lt_one))
    obtain ⟨s, hs, hsL⟩ := hnear _ hlow
    let K := max 0 (B - (L - 1))
    refine no_zero_of_reciprocal_lintegral (K := K)
      ((hstd.continuousOn_a i).mono Ioi_subset_Ici_self) (hstd.pos_a i) hs.2 hε
      (le_max_left _ _) ((hc i).mono (fun _ hr => hs.1.le.trans hr.1)) hi
      (fun r hr => hbefore i r ⟨hs.1.le.trans hr.1, hr.2⟩) ?_ hInt
    intro r hr
    refine ⟨b i (y i r) - input r, ?_, hd i r (hs.1.trans hr.1)⟩
    linarith [le_max_right 0 (B - (L - 1)), hsL r hr,
      hinput_le r ⟨(hs.1.trans hr.1).le, hr.2.le⟩]


end Domains.Biology.Neuroscience.CohenGrossberg

namespace WantedExt.Biology.Neuroscience.CohenGrossbergWanted

open Domains.Biology.Neuroscience.CohenGrossberg
open Filter MeasureTheory Set Topology

variable {ι : Type*} [Fintype ι]

/-- **Positivity and boundedness** (Cohen and Grossberg 1983, Lemma 1). Assume hypotheses a)–d)
(`StandingHypotheses`) and e)–f) (`BoundaryHypotheses`). Let `x` be a forward solution of
Eq. (1) on `[0, ∞)` (derivative `field (x t)` within `[0, ∞)` at every `t ≥ 0`, one-sided at
`0`) with every coordinate of `x 0` positive. Then every coordinate of `x t` is positive for all
`t ≥ 0`, and the trajectory is bounded: there is `M` with `x t i ≤ M` for all `t ≥ 0` and all
`i`.

Source: Cohen and Grossberg (1983), Lemma 1. -/
theorem pos_and_bounded (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ)
    (hstd : StandingHypotheses a b d C) (hbdry : BoundaryHypotheses a b d C) (x : ℝ → ι → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (field a b d C (x t)) (Set.Ici 0) t)
    (hx0 : ∀ i, 0 < x 0 i) :
    (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧ ∃ M, ∀ t, 0 ≤ t → ∀ i, x t i ≤ M := by
  classical
  have hpos := all_pos a b d C hstd hbdry x hx hx0
  choose c hc hcut using hbdry.limsup_neg
  exact ⟨hpos, by
    choose A hA using fun i => eventually_atTop.1 (hcut i)
    let M := 1 + ∑ i, (|A i| + |x 0 i|)
    have hM (i : ι) : max (A i) (x 0 i) < M := by
      have hs := Finset.single_le_sum (f := fun j => |A j| + |x 0 j|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      exact max_lt (by dsimp [M]; linarith [le_abs_self (A i), abs_nonneg (x 0 i)])
        (by dsimp [M]; linarith [le_abs_self (x 0 i), abs_nonneg (A i)])
    refine ⟨M, ?_⟩
    intro T hT i
    let y : ℝ → ℝ := fun r => x r i
    have hy : ContinuousOn y (Ici 0) := (continuous_apply i).comp_continuousOn
      (fun r hr => (hx r hr).continuousWithinAt)
    by_contra! hlarge
    have hy0 : y 0 < M := (le_max_right _ _).trans_lt (hM i)
    let S := Icc 0 T ∩ (y ∘ fun r => max 0 r) ⁻¹' {M}
    have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage
      (hy.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _)))
    have hm (r : ℝ) (hr : r ∈ Icc 0 T) (he : y r = M) : r ∈ S :=
      ⟨hr, by simpa only [mem_preimage, mem_singleton_iff, Function.comp_apply,
        max_eq_right hr.1] using he⟩
    obtain ⟨r, hr, hrM⟩ := intermediate_value_Icc hT (hy.mono Icc_subset_Ici_self)
      (show M ∈ Icc (y 0) (y T) from ⟨hy0.le, hlarge.le⟩)
    -- After the last contact with M, the coordinate stays above M until T.
    obtain ⟨s, hs⟩ := hS.exists_isGreatest ⟨r, hm r hr hrM⟩
    have hsI : s ∈ Icc 0 T := hs.1.1
    have hsM : y s = M := by
      simpa only [mem_preimage, mem_singleton_iff, Function.comp_apply,
        max_eq_right hsI.1] using hs.1.2
    have hcross (r : ℝ) (hr : r ∈ Ioo s T) : M < y r := by
      by_contra! hnot
      obtain ⟨z, hz, hv⟩ := intermediate_value_Icc hr.2.le (hy.mono
        (fun _ hz => hsI.1.trans (hr.1.le.trans hz.1)))
        (show M ∈ Icc (y r) (y T) from ⟨hnot, hlarge.le⟩)
      exact (not_le_of_gt (hr.1.trans_le hz.1)) (hs.2 (hm z
        ⟨hsI.1.trans (hr.1.le.trans hz.1), hz.2⟩ hv))
    have hanti : AntitoneOn y (Icc s T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T)
        (hy.mono (fun _ hz => hsI.1.trans hz.1))
        (f' := fun r => field a b d C (x r) i) ?_ ?_
      · intro r hr
        exact ((hasDerivWithinAt_pi.mp (hx r (hsI.1.trans (interior_subset hr).1))) i).mono
          (interior_subset.trans (fun _ hz => hsI.1.trans hz.1))
      · intro r hr
        rw [interior_Icc] at hr
        have hr0 := hsI.1.trans hr.1.le
        have hdiag : C i i * d i (x r i) ≤ ∑ k, C i k * d k (x r k) :=
          Finset.single_le_sum (fun k _ => mul_nonneg (hstd.nonneg i k)
            (hstd.nonneg_d k _ (hpos r hr0 k).le)) (Finset.mem_univ i)
        rw [field_apply, Matrix.mulVec_apply_eq_sum]
        refine mul_nonpos_of_nonneg_of_nonpos (hstd.pos_a i _ (hpos r hr0 i)).le ?_
        have hh := hA i _ (((le_max_left _ _).trans (hM i).le).trans (hcross r hr).le)
        linarith [hc i]
    have hle := hanti (left_mem_Icc.mpr hsI.2) (right_mem_Icc.mpr hsI.2) hsI.2
    rw [hsM] at hle
    exact hlarge.not_ge hle⟩

end WantedExt.Biology.Neuroscience.CohenGrossbergWanted
