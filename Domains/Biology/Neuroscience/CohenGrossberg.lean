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
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.TietzeExtension
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences

/-!
# Convergence of Cohen–Grossberg neural networks

For a finite Cohen–Grossberg system satisfying `StandingHypotheses`, with continuously
differentiable signal functions on `(0, ∞)` and positive lower integration limits,
`hasDerivAt_lyapunov` computes the derivative of the Lyapunov function along a solution at any
time at which every coordinate is positive. The derivative is a sum of nonpositive terms.

`pos_and_bounded` shows that any forward solution with positive initial coordinates stays
positive and bounded under `StandingHypotheses` and `BoundaryHypotheses`. A first contact
with zero contradicts either an inward-pointing velocity or divergence of the integral
of the reciprocal amplification. Above a common threshold, each coordinate decreases.
The result assumes a forward solution; it does not prove existence. It weakens
hypothesis c) of the paper by requiring nonnegative signals only on `[0, ∞)`.

`WantedExt.Biology.Neuroscience.CohenGrossbergWanted.tendsto_equilibrium` proves convergence
when the subsystem equilibria above threshold are countable and no input level set contains an
open interval. On each active interval we integrate the input as a function of the signal,
so continuity of the signal derivatives is not needed. Limits of time-translated solutions
show that every active coordinate has zero velocity at a cluster point. Countability then forces
each signal to converge. With convergent interaction inputs, a coordinate cannot oscillate across
a level where its limiting velocity is nonzero.

## References

* [M. A. Cohen and S. Grossberg, *Absolute stability of global pattern formation and parallel
  memory storage by competitive neural networks* (Eq. (1), Lemma 1, Propositions 1–2, Eq. (48),
  and Theorem 3)][cohen1983stability]. The model, positivity bound, energy identity and convergence
  statement come from this paper; the signal-coordinate primitive and limit-arc argument below
  give a proof for differentiable signals without assuming a locally Lipschitz field.
-/

namespace Domains.Biology.Neuroscience.CohenGrossberg

open Filter MeasureTheory Set Topology

variable {ι : Type*} [Fintype ι]

-- The two product-rule sums coincide by symmetry of the coupling.
private lemma quadratic_deriv {z : ℝ → ι → ℝ} {w : ι → ℝ} {S : Set ℝ} {t : ℝ}
    {C : Matrix ι ι ℝ} (hs : ∀ i j, C i j = C j i)
    (hz : ∀ i, HasDerivWithinAt (fun r => z r i) (w i) S t) :
    HasDerivWithinAt (fun r => (1 / 2) * ∑ i, ∑ j, C i j * z r i * z r j)
      (∑ i, w i * ∑ j, C i j * z t j) S t := by
  have h := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hz i).const_mul (C i j)).fun_mul (hz j)).const_mul (1 / 2)
  have hswap : (∑ i, ∑ j, C i j * z t i * w j) = ∑ i, ∑ j, C i j * w i * z t j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring
  convert h using 1
  simp only [Finset.sum_add_distrib, hswap, Finset.mul_sum]
  simp only [mul_left_comm, mul_comm]
  ring

@[expose] public section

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

/-- Hypotheses e) and f) of Theorem 1 of Cohen and Grossberg (1983, Eqs. (33)–(36)): for each
`i`, `b_i(ξ) - c_ii d_i(ξ)` is eventually at most some negative constant as `ξ → ∞` (negative
upper limit); and either `b_i(ξ) → ∞` as `ξ → 0⁺`, or `b_i` has a finite limit at `0⁺` and
`∫_0^ε dξ / a_i(ξ) = ∞` for some `ε > 0`. -/
structure BoundaryHypotheses (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) : Prop where
  limsup_neg : ∀ i, ∃ c < 0, ∀ᶠ ξ in atTop, b i ξ - C i i * d i ξ ≤ c
  boundary : ∀ i, Tendsto (b i) (𝓝[>] 0) atTop ∨
    ((∃ L, Tendsto (b i) (𝓝[>] 0) (𝓝 L)) ∧
      ∃ ε > 0, ∫⁻ ξ in Set.Ioc 0 ε, ENNReal.ofReal (1 / a i ξ) = ⊤)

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
    have hQ := (quadratic_deriv (S := Set.univ) hstd.symm
      (fun i => (hz i).hasDerivWithinAt)).hasDerivAt univ_mem
    rw [← hvalue]
    simpa only [lyapunov, z] using hI.fun_neg.fun_add hQ
  · refine neg_nonpos.mpr (Finset.sum_nonneg fun i _ => ?_)
    have hp : 0 ≤ deriv (d i) (x t i) := by
      rw [← derivWithin_of_isOpen isOpen_Ioi (hxt i)]
      exact ((hstd.monotoneOn_d i).mono Ioi_subset_Ici_self).derivWithin_nonneg
    exact mul_nonneg (mul_nonneg (hstd.pos_a i _ (hxt i)).le hp) (sq_nonneg _)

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
  rcases hbdry.boundary i with hb | ⟨⟨L, hL⟩, ε, _, hInt⟩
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
    let K := B - (L - 1)
    refine MathlibExt.Analysis.ODE.ComparisonBounds.ne_zero_of_lintegral_one_div_eq_top
      (K := K)
      ((hstd.continuousOn_a i).mono Ioi_subset_Ici_self) (hstd.pos_a i) hs.2
      ((hc i).mono (fun _ hr => hs.1.le.trans hr.1))
      (fun r hr => hbefore i r ⟨hs.1.le.trans hr.1, hr.2⟩) ?_ hInt hi
    intro r hr
    refine ⟨b i (y i r) - input r, ?_, hd i r (hs.1.trans hr.1)⟩
    dsimp [K]
    linarith [hsL r hr, hinput_le r ⟨(hs.1.trans hr.1).le, hr.2.le⟩]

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

end

end Domains.Biology.Neuroscience.CohenGrossberg

namespace WantedExt.Biology.Neuroscience.CohenGrossbergWanted

open Domains.Biology.Neuroscience.CohenGrossberg
open Filter MeasureTheory Set Topology

variable {ι : Type*} [Fintype ι]

-- A strict sign at a level prevents a crossing in the opposite direction.
private lemma stays_below {u v : ℝ → ℝ} {s z : ℝ}
    (hu : ∀ t ≥ s, HasDerivWithinAt u (v t) (Ici s) t) (hs : u s ≤ z)
    (hv : ∀ t ≥ s, u t = z → v t < 0) : ∀ t ≥ s, u t ≤ z := by
  intro t ht
  exact image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => z)
    (B' := fun _ => 0) (fun r hr => (hu r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (hu r hr.1).mono (Ici_subset_Ici.2 hr.1)) hs (fun _ => hasDerivAt_const _ _)
    (fun r hr he => hv r hr.1 he) ⟨ht, le_rfl⟩

private lemma stays_above {u v : ℝ → ℝ} {s z : ℝ}
    (hu : ∀ t ≥ s, HasDerivWithinAt u (v t) (Ici s) t) (hs : z ≤ u s)
    (hv : ∀ t ≥ s, u t = z → 0 < v t) : ∀ t ≥ s, z ≤ u t := by
  intro t ht
  exact neg_le_neg_iff.mp (stays_below (u := fun r => -u r) (v := fun r => -v r)
    (fun r hr => (hu r hr).neg) (neg_le_neg hs)
    (fun r hr he => neg_neg_of_pos (hv r hr (neg_injective he))) t ht)

-- In the finite-limit boundary case the divergent reciprocal forces a(0) = 0.
private lemma zero_amplification {a : ℝ → ℝ} (ha : ContinuousOn a (Ici 0))
    (hp : ∀ r > 0, 0 < a r) {ε : ℝ}
    (hdiv : ∫⁻ r in Ioc 0 ε, ENNReal.ofReal (1 / a r) = ⊤) : a 0 = 0 := by
  by_contra hne
  have hcont : ContinuousOn (fun r => 1 / a r) (Icc 0 ε) :=
    continuousOn_const.div (ha.mono Icc_subset_Ici_self) fun r hr =>
      hr.1.eq_or_lt.elim (fun he => he ▸ hne) (fun h => (hp r h).ne')
  have hint : IntegrableOn (fun r => 1 / a r) (Ioc 0 ε) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 ε)] fun r => 1 / a r :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => one_div_nonneg.mpr (hp r hr.1).le
  exact ((hasFiniteIntegral_iff_ofReal hnn).1 hint.hasFiniteIntegral).ne hdiv

-- Cut off a divergent input below a barrier the trajectory never reaches. In the
-- finite-limit case fill in its limit at zero; the amplification vanishes there.
private lemma regular_input {a b d : ι → ℝ → ℝ} {C : Matrix ι ι ℝ}
    (hs : StandingHypotheses a b d C) (hb : BoundaryHypotheses a b d C)
    {x : ℝ → ι → ℝ} (hx : ∀ t ≥ 0, HasDerivWithinAt x (field a b d C (x t)) (Ici 0) t)
    (hp : ∀ t ≥ 0, ∀ i, 0 < x t i) {M : ℝ} (hM : ∀ t ≥ 0, ∀ i, x t i ≤ M) (i : ι) :
    ∃ l : ℝ, ∃ B : ℝ → ℝ, 0 ≤ l ∧ (∀ t ≥ 0, l ≤ x t i) ∧ ContinuousOn B (Ici 0) ∧
      (∀ r ≥ l, 0 < r → B r = b i r) ∧ (l = 0 → a i 0 = 0) := by
  classical
  rcases hb.boundary i with h | ⟨⟨L, hL⟩, ε, _, hdiv⟩
  · let D := ∑ k, C i k * d k M
    obtain ⟨δ, hδ, hlarge⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
      (h.eventually (eventually_gt_atTop D))
    let l := min (δ / 2) (x 0 i)
    have hl : 0 < l := lt_min (half_pos hδ) (hp 0 le_rfl i)
    have hstay : ∀ t ≥ 0, l ≤ x t i := by
      refine stays_above (fun r hr => hasDerivWithinAt_pi.1 (hx r hr) i) (min_le_right _ _) ?_
      intro r hr he
      change 0 < a i (x r i) * (b i (x r i) - ∑ k, C i k * d k (x r k))
      apply mul_pos (hs.pos_a i _ (hp r hr i)) (sub_pos.2 _)
      calc ∑ k, C i k * d k (x r k) ≤ D := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left ((hs.monotoneOn_d k) (hp r hr k).le
              ((hp r hr k).le.trans (hM r hr k)) (hM r hr k)) (hs.nonneg i k)
        _ < b i (x r i) := hlarge ⟨he ▸ hl, he ▸ (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    exact ⟨l, fun z => b i (max l z), hl.le, hstay,
      (hs.continuousOn_b i).comp_continuous (continuous_const.max continuous_id)
        (fun z => hl.trans_le (le_max_left _ _)) |>.continuousOn,
      fun r hr _ => congrArg (b i) (max_eq_right hr), fun he => (hl.ne' he).elim⟩
  · refine ⟨0, Function.update (b i) 0 L, le_rfl, fun t ht => (hp t ht i).le, ?_,
      fun r _ hr => Function.update_of_ne hr.ne' .., fun _ =>
        zero_amplification (hs.continuousOn_a i) (hs.pos_a i) hdiv⟩
    simpa only [continuousOn_update_iff, Ici_sdiff_left] using
      And.intro (hs.continuousOn_b i) (fun _ : (0 : ℝ) ∈ Ici 0 => hL)

-- On the active interval the signal is injective. Express the input there as a
-- continuous function of the signal, so its primitive needs no continuity of d'.
private lemma signal_input {B d : ℝ → ℝ} {Γ M : ℝ} (hΓ : 0 ≤ Γ)
    (hB : ContinuousOn B (Ici 0)) (hd : DifferentiableOn ℝ d (Ici 0))
    (hsub : ∀ r, 0 ≤ r → r ≤ Γ → d r = 0) (hsupra : ∀ r > Γ, 0 < deriv d r) :
    ∃ G : C(ℝ, ℝ), ∀ r ∈ Icc 0 M,
      G (d r) = B r ∨ derivWithin d (Ici 0) r = 0 := by
  let S := Icc Γ M
  have hS : S ⊆ Ici 0 := fun _ hr => hΓ.trans hr.1
  have hstrict : StrictMonoOn d S := strictMonoOn_of_deriv_pos (convex_Icc Γ M)
    (hd.continuousOn.mono hS) fun r hr => by
      rw [interior_Icc] at hr
      exact hsupra r hr.1
  let f : C(S, ℝ) := ⟨S.domRestrict B, continuousOn_iff_continuous_domRestrict.1 (hB.mono hS)⟩
  let e : S → ℝ := S.domRestrict d
  have he : Continuous e := continuousOn_iff_continuous_domRestrict.1 (hd.continuousOn.mono hS)
  obtain ⟨G, hG⟩ := f.exists_extension' (he.isClosedEmbedding hstrict.strictMono.injective)
  refine ⟨G, fun r hr => ?_⟩
  rcases le_or_gt Γ r with h | h
  · exact Or.inl (congrFun hG ⟨r, h, hr.2⟩)
  · right
    have hz : d =ᶠ[𝓝[Ici 0] r] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
        with z hz hz' using hsub z hz (le_of_lt hz')
    simpa using hz.derivWithin_eq_of_mem hr.1

private noncomputable def signalEnergy (G : ι → C(ℝ, ℝ)) (d : ι → ℝ → ℝ)
    (C : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  -(∑ i, ∫ u in 0..d i (y i), G i u) +
    (1 / 2) * ∑ i, ∑ j, C i j * d i (y i) * d j (y j)

private lemma signalEnergy_cont {G : ι → C(ℝ, ℝ)} {d : ι → ℝ → ℝ} {C : Matrix ι ι ℝ}
    {K : Set (ι → ℝ)} (hd : ∀ i, ContinuousOn (fun y => d i (y i)) K) :
    ContinuousOn (signalEnergy G d C) K := by
  apply ContinuousOn.add (ContinuousOn.neg (continuousOn_finsetSum _ fun i _ => ?_))
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _
      fun j _ => (continuousOn_const.mul (hd i)).mul (hd j)))
  exact (intervalIntegral.differentiable_integral_of_continuous (a := 0)
    (G i).continuous).continuous.comp_continuousOn (hd i)

-- This chain rule also applies to a limit arc touching a face of the nonnegative box.
private lemma signalEnergy_deriv {a B d : ι → ℝ → ℝ} {C : Matrix ι ι ℝ}
    (hs : StandingHypotheses a B d C) {G : ι → C(ℝ, ℝ)} {M : ℝ}
    (hG : ∀ i r, r ∈ Icc 0 M → G i (d i r) = B i r ∨ derivWithin (d i) (Ici 0) r = 0)
    {x : ℝ → ι → ℝ} {t : ℝ} {S : Set ℝ} (ht : t ∈ S)
    (hm : ∀ r ∈ S, ∀ i, x r i ∈ Icc 0 M)
    (hx : HasDerivWithinAt x (field a B d C (x t)) S t) :
    HasDerivWithinAt (fun r => signalEnergy G d C (x r))
      (-∑ i, a i (x t i) * derivWithin (d i) (Ici 0) (x t i) *
        (B i (x t i) - ∑ j, C i j * d j (x t j)) ^ 2) S t := by
  let z := fun r i => d i (x r i)
  let w := fun i => derivWithin (d i) (Ici 0) (x t i) * field a B d C (x t) i
  have hz (i) : HasDerivWithinAt (fun r => z r i) (w i) S t :=
    ((hs.differentiableOn_d i _ (hm t ht i).1).hasDerivWithinAt).comp t
      (hasDerivWithinAt_pi.1 hx i) (fun r hr => (hm r hr i).1)
  have hI (i) : HasDerivWithinAt (fun r => ∫ u in 0..z r i, G i u)
      (G i (z t i) * w i) S t :=
    (intervalIntegral.integral_hasDerivAt_right ((G i).continuous.intervalIntegrable _ _)
      (G i).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      (G i).continuous.continuousAt).comp_hasDerivWithinAt t (hz i)
  convert (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hI i).fun_neg.fun_add
    (quadratic_deriv hs.symm hz) using 1
  · rfl
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [w, z, field]
  rcases hG i _ (hm t ht i) with he | he <;> rw [he] <;> ring

-- Time translates of one bounded solution have a limit arc through each cluster
-- point. This uses continuity of the field, not uniqueness of the initial value problem.
private lemma cluster_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {K : Set E} (hK : IsCompact K) {F : E → E} (hF : ContinuousOn F K) {x : ℝ → E}
    (hm : ∀ t ≥ 0, x t ∈ K) (hx : ∀ t ≥ 0, HasDerivWithinAt x (F (x t)) (Ici 0) t)
    {y : E} (hy : MapClusterPt y atTop x) :
    ∃ g : ℝ → E, g 0 = y ∧ HasDerivAt g (F y) 0 ∧ MapsTo g (Ioo (-1) 1) K ∧
      ∀ r ∈ Ioo (-1) 1, MapClusterPt (g r) atTop x := by
  obtain ⟨u, hxy, hu⟩ := hy.exists_seq_tendsto
  let T := fun n => max (u n) 2
  have heq : T =ᶠ[atTop] u := (hu.eventually_ge_atTop 2).mono fun _ h => max_eq_left h
  have hT := hu.congr' heq.symm
  have hTy : Tendsto (fun n => x (T n)) atTop (𝓝 y) := hxy.congr' (heq.fun_comp x).symm
  let f := fun n (r : ℝ) => x (T n + r)
  let D := Icc (-1 : ℝ) 1
  let J := Ioo (-1 : ℝ) 1
  have hpos (n) (r) (hr : r ∈ D) : 0 < T n + r := by linarith [le_max_right (u n) 2, hr.1]
  have hmem (n r) (hr : r ∈ D) : f n r ∈ K := hm _ (hpos n r hr).le
  have hd (n r) (hr : r ∈ D) : HasDerivAt (f n) (F (f n r)) r := by
    have h := (hx _ (hpos n r hr).le).hasDerivAt (Ici_mem_nhds (hpos n r hr))
    simpa [f, Function.comp_def] using h.scomp r ((hasDerivAt_id' r).const_add (T n))
  have h0 : (0 : ℝ) ∈ D := ⟨by norm_num, by norm_num⟩
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn hF).isBounded
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  obtain ⟨φ, hφ, g, hg⟩ :=
    MathlibExt.ArzelaAscoliSequences.exists_subseq_tendstoUniformlyOn_of_hasDerivWithinAt
      f (fun n r => F (f n r)) (fun n r hr => (hd n r hr).hasDerivWithinAt)
      ⟨A, fun n r hr => hA _ (mem_image_of_mem _ (hmem n r hr))⟩ 0 h0
      ⟨B, fun n => hB _ (hmem n 0 h0)⟩
  have hgK (r) (hr : r ∈ D) := hK.isClosed.mem_of_tendsto (hg.tendsto_at hr)
    (Eventually.of_forall fun n => hmem (φ n) r hr)
  have hgF : TendstoUniformlyOn (fun n r => F (f (φ n) r)) (fun r => F (g r)) atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ :=
      Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hF) ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg δ hδ] with n hn r hr
    exact h _ (hgK r hr) _ (hmem (φ n) r hr) (hn r hr)
  have hg0 : g 0 = y := tendsto_nhds_unique (hg.tendsto_at h0)
    (by simpa only [f, add_zero, Function.comp_def] using hTy.comp hφ.tendsto_atTop)
  refine ⟨g, hg0, ?_, fun r hr => hgK r (Ioo_subset_Icc_self hr), ?_⟩
  · rw [← hg0]
    exact hasDerivAt_of_tendstoUniformlyOn (s := J) isOpen_Ioo (hgF.mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun n r hr => hd (φ n) r (Ioo_subset_Icc_self hr))
      (fun r hr => hg.tendsto_at (Ioo_subset_Icc_self hr)) ⟨by norm_num, by norm_num⟩
  · intro r hr
    exact (hg.tendsto_at (Ioo_subset_Icc_self hr)).mapClusterPt.of_comp <|
      tendsto_atTop_add_const_right _ r (hT.comp hφ.tendsto_atTop)

-- A continuous observable has the same value at every cluster point if it
-- converges along the trajectory.
private lemma cluster_value {E : Type*} [PseudoMetricSpace E] {x : ℝ → E}
    {K : Set E} {V : E → ℝ} {L : ℝ} (hV : ContinuousOn V K)
    (hm : ∀ᶠ t in atTop, x t ∈ K) (hL : Tendsto (fun t => V (x t)) atTop (𝓝 L))
    {y : E} (hyK : y ∈ K) (hy : MapClusterPt y atTop x) : V y = L := by
  obtain ⟨u, hu, ht⟩ := hy.exists_seq_tendsto
  exact tendsto_nhds_unique ((hV y hyK).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hu, ht.eventually hm⟩)) (hL.comp ht)

private lemma active_stationary {a B d : ι → ℝ → ℝ} {C : Matrix ι ι ℝ}
    (hs : StandingHypotheses a B d C) (hB : ∀ i, ContinuousOn (B i) (Ici 0))
    {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hF : ContinuousOn (field a B d C) K) {M : ℝ} (hbox : ∀ y ∈ K, ∀ i, y i ∈ Icc 0 M)
    (ha : ∀ y ∈ K, ∀ i, 0 ≤ a i (y i)) {Γ : ι → ℝ} (hΓ : ∀ i, 0 ≤ Γ i)
    (hsub : ∀ i r, 0 ≤ r → r ≤ Γ i → d i r = 0) (hsupra : ∀ i r, Γ i < r → 0 < deriv (d i) r)
    {x : ℝ → ι → ℝ} (hm : ∀ t ≥ 0, x t ∈ K)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (field a B d C (x t)) (Ici 0) t) :
    ∀ y ∈ K, MapClusterPt y atTop x → ∀ i, Γ i < y i → field a B d C y i = 0 := by
  choose G hG using fun i => signal_input (M := M) (hΓ i)
    (hB i)
    (hs.differentiableOn_d i) (hsub i) (hsupra i)
  let V := signalEnergy G d C
  let W := fun (y : ι → ℝ) i => a i (y i) * derivWithin (d i) (Ici 0) (y i) *
    (B i (y i) - ∑ j, C i j * d j (y j)) ^ 2
  have hW (y) (hy : y ∈ K) (i) : 0 ≤ W y i := mul_nonneg
    (mul_nonneg (ha y hy i) (hs.monotoneOn_d i).derivWithin_nonneg) (sq_nonneg _)
  have hV : ContinuousOn V K := signalEnergy_cont fun i =>
    (hs.differentiableOn_d i).continuousOn.comp (continuous_apply i).continuousOn
      fun y hy => (hbox y hy i).1
  have hd (t) (ht : 0 ≤ t) : HasDerivWithinAt (fun r => V (x r)) (-∑ i, W (x t) i) (Ici 0) t :=
    signalEnergy_deriv hs hG ht (fun r hr => hbox _ (hm r hr)) (hx t ht)
  have hanti : AntitoneOn (fun t => V (x t)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht => neg_nonpos.2 (Finset.sum_nonneg fun i _ => hW _ (hm _ (interior_subset ht)) i))
  let v := fun t => V (x (max t 0))
  have hv : Antitone v := fun _ _ h =>
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max h le_rfl)
  obtain ⟨m, hmV⟩ := hK.bddBelow_image hV
  have hb : BddBelow (range v) := ⟨m, by
    rintro _ ⟨t, rfl⟩; exact hmV (mem_image_of_mem _ (hm _ (le_max_right t 0)))⟩
  have hlim : Tendsto (fun t => V (x t)) atTop (𝓝 (⨅ t, v t)) :=
    (tendsto_atTop_ciInf hv hb).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
      simp [v, max_eq_left ht])
  intro y hy hcl i hi
  obtain ⟨g, hg0, hg', hgK, hgcl⟩ := cluster_arc hK hF hm hx hcl
  let J := Ioo (-1 : ℝ) 1
  have h0 : 0 ∈ J := ⟨by norm_num, by norm_num⟩
  have heq : EqOn (fun r => V (g r)) (fun _ => ⨅ t, v t) J := fun r hr =>
    cluster_value hV ((eventually_ge_atTop _).mono hm) hlim (hgK hr) (hgcl r hr)
  have hzero := (hasDerivWithinAt_const (0 : ℝ) J (⨅ t, v t)).congr heq (heq h0)
  have hcalc : HasDerivWithinAt (fun r => V (g r)) (-∑ k, W (g 0) k) J 0 :=
    signalEnergy_deriv hs hG h0 (fun r hr => hbox _ (hgK hr)) (hg0 ▸ hg'.hasDerivWithinAt)
  have he := (hcalc.hasDerivAt (isOpen_Ioo.mem_nhds h0)).unique
    (hzero.hasDerivAt (isOpen_Ioo.mem_nhds h0))
  rw [hg0, neg_eq_zero] at he
  have hWi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hW y hy j)).1 he i (Finset.mem_univ i)
  have hpos := (hΓ i).trans_lt hi
  have hdpos : 0 < derivWithin (d i) (Ici 0) (y i) := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]; exact hsupra i _ hi
  have hres := (mul_eq_zero.mp hWi).resolve_left (mul_pos (hs.pos_a i _ hpos) hdpos).ne'
  simp only [field, (sq_eq_zero_iff.mp hres), mul_zero]

-- A continuous real observable visits every intermediate level arbitrarily late.
private lemma frequent_level {u : ℝ → ℝ} (hc : ContinuousOn u (Ici 0)) {p q z : ℝ}
    (hp : MapClusterPt p atTop u) (hq : MapClusterPt q atTop u) (hz : z ∈ Ioo p q) :
    ∃ᶠ t in atTop, u t = z := by
  intro hn
  obtain ⟨T, hT⟩ := eventually_atTop.1 hn
  obtain ⟨s, hs, hv⟩ := frequently_atTop.1 (hp.frequently (Iio_mem_nhds hz.1)) (max T 0)
  obtain ⟨r, hr, hw⟩ := frequently_atTop.1 (hq.frequently (Ioi_mem_nhds hz.2)) s
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hr
    (hc.mono fun _ h => (le_max_right _ _).trans (hs.trans h.1))
    (show z ∈ Icc (u s) (u r) from ⟨le_of_lt hv, le_of_lt hw⟩)
  exact hT t ((le_max_left _ _).trans (hs.trans ht.1)) he

private lemma observable_limit {E : Type*} [MetricSpace E] {x : ℝ → E} {K : Set E}
    (hK : IsCompact K) (hm : ∀ t ≥ 0, x t ∈ K) (hx : ContinuousOn x (Ici 0))
    {v : E → ℝ} (hv : ContinuousOn v K) {S : Set ℝ} (hS : S.Countable)
    (hval : ∀ y ∈ K, MapClusterPt y atTop x → v y ∈ S) {e : E} (he : e ∈ K)
    (hcl : MapClusterPt e atTop x) : Tendsto (v ∘ x) atTop (𝓝 (v e)) := by
  have hev := (eventually_ge_atTop (0 : ℝ)).mono hm
  have lift (z) (hz : MapClusterPt z atTop (v ∘ x)) : z ∈ S := by
    obtain ⟨u, hzu, hu⟩ := hz.exists_seq_tendsto
    obtain ⟨y, hy, φ, hφ, hyφ⟩ := hK.tendsto_subseq' (hu.eventually hev).frequently
    have hh := (hv y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyφ, (hu.comp hφ.tendsto_atTop).eventually hev⟩)
    have hyz : v y = z := tendsto_nhds_unique hh (hzu.comp hφ.tendsto_atTop)
    rw [← hyz]
    exact hval y hy (hyφ.mapClusterPt.of_comp (hu.comp hφ.tendsto_atTop))
  have le (p q) (hp : MapClusterPt p atTop (v ∘ x))
      (hq : MapClusterPt q atTop (v ∘ x)) : q ≤ p := by
    refine Cardinal.Real.Ioo_countable_iff.1 (hS.mono fun z hz => lift z ?_)
    exact mapClusterPt_iff_frequently.2 fun U hU =>
      (frequent_level (hv.comp hx hm) hp hq hz).mono fun t ht => ht ▸ mem_of_mem_nhds hU
  obtain ⟨u, heu, hu⟩ := hcl.exists_seq_tendsto
  have hecl : MapClusterPt (v e) atTop (v ∘ x) :=
    ((hv e he).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨heu, hu.eventually hev⟩)).mapClusterPt.of_comp hu
  exact (hK.image_of_continuousOn hv).tendsto_nhds_of_unique_mapClusterPt
    (hev.mono fun _ h => mem_image_of_mem _ h) fun z _ hz =>
      le_antisymm (le _ _ hecl hz) (le _ _ hz hecl)

-- Coordinates outside the active subsystem have zero signal, so projecting a
-- cluster point to that subsystem preserves the entire signal vector.
private lemma countable_signals {a b d : ι → ℝ → ℝ} {C : Matrix ι ι ℝ} {Γ : ι → ℝ}
    (hΓ : ∀ i, 0 ≤ Γ i) (hsub : ∀ i r, 0 ≤ r → r ≤ Γ i → d i r = 0)
    (hcount : ∀ U : Finset ι, Set.Countable {y : ι → ℝ |
      (∀ i ∈ U, Γ i < y i ∧ a i (y i) * (b i (y i) - ∑ k ∈ U, C i k * d k (y k)) = 0) ∧
        ∀ i ∉ U, y i = 0}) {A : Set (ι → ℝ)} (hp : ∀ y ∈ A, ∀ i, 0 ≤ y i)
    (hs : ∀ y ∈ A, ∀ i, Γ i < y i → field a b d C y i = 0) (j : ι) :
    ((fun y : ι → ℝ => d j (y j)) '' A).Countable := by
  classical
  refine ((countable_iUnion hcount).image (fun y => d j (y j))).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  let U := Finset.univ.filter fun k => Γ k < y k
  let z := fun k => if k ∈ U then y k else 0
  have hU (k) : k ∈ U ↔ Γ k < y k := by simp [U]
  have hz (k) : d k (z k) = d k (y k) := by
    by_cases hk : k ∈ U
    · simp [z, hk]
    · simp [z, hk, hsub k 0 le_rfl (hΓ k), hsub k _ (hp y hy k) (not_lt.mp (hk ∘ (hU k).2))]
  refine ⟨z, mem_iUnion.2 ⟨U, ?_⟩, hz j⟩
  refine ⟨fun i hi => ⟨by simpa [z, hi] using (hU i).1 hi, ?_⟩, fun k hk => by simp [z, hk]⟩
  have hsum : (∑ k ∈ U, C i k * d k (z k)) = ∑ k, C i k * d k (y k) := by
    simp only [hz]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [hsub k _ (hp y hy k) (not_lt.mp (hk ∘ (hU k).2)), mul_zero]
  simpa only [hsum, z, ite_eq_left hi] using! hs y hy i ((hU i).1 hi)

-- If the velocity at a level eventually has a strict fixed sign, two cluster
-- values cannot straddle that level.
private lemma no_straddling {u v : ℝ → ℝ} {p q z : ℝ}
    (hu : ∀ t ≥ 0, HasDerivWithinAt u (v t) (Ici 0) t)
    (hp : MapClusterPt p atTop u) (hq : MapClusterPt q atTop u) (hz : z ∈ Ioo p q)
    (hsign : (∀ᶠ t in atTop, u t = z → v t < 0) ∨ (∀ᶠ t in atTop, u t = z → 0 < v t)) : False := by
  have hlo := frequently_atTop.1 (hp.frequently (Iio_mem_nhds hz.1))
  have hhi := frequently_atTop.1 (hq.frequently (Ioi_mem_nhds hz.2))
  rcases hsign with hn | hn <;> obtain ⟨T, hT⟩ := eventually_atTop.1 hn
  · obtain ⟨s, hs, hsz⟩ := hlo (max 0 T)
    have hs0 := (le_max_left _ _).trans hs
    obtain ⟨t, ht, htz⟩ := hhi s
    exact (not_le_of_gt htz) <| stays_below
      (fun r hr => (hu r (hs0.trans hr)).mono (Ici_subset_Ici.2 hs0)) (le_of_lt hsz)
      (fun r hr => hT r ((le_max_right _ _).trans (hs.trans hr))) t ht
  · obtain ⟨s, hs, hsz⟩ := hhi (max 0 T)
    have hs0 := (le_max_left _ _).trans hs
    obtain ⟨t, ht, htz⟩ := hlo s
    exact (not_le_of_gt htz) <| stays_above
      (fun r hr => (hu r (hs0.trans hr)).mono (Ici_subset_Ici.2 hs0)) (le_of_lt hsz)
      (fun r hr => hT r ((le_max_right _ _).trans (hs.trans hr))) t ht

-- Once the interaction input has a limit, a nonconstant interval of coordinate
-- cluster values would contain a level that can only be crossed in one direction.
private lemma coordinate_le {a b d : ι → ℝ → ℝ} {C : Matrix ι ι ℝ} {i : ι}
    (ha : ∀ r > 0, 0 < a i r)
    (hlevel : ∀ c u v, 0 ≤ u → u < v → ∃ z ∈ Ioo u v, b i z ≠ c)
    {x : ℝ → ι → ℝ} (hx : ∀ t ≥ 0, HasDerivWithinAt x (field a b d C (x t)) (Ici 0) t)
    {c : ℝ} (hc : Tendsto (fun t => ∑ k, C i k * d k (x t k)) atTop (𝓝 c))
    {p q : ι → ℝ} (hp : MapClusterPt p atTop x) (hq : MapClusterPt q atTop x)
    (h0 : 0 ≤ p i) : q i ≤ p i := by
  by_contra! hlt
  obtain ⟨z, hz, hne⟩ := hlevel c _ _ h0 hlt
  have hz0 := ha z (h0.trans_lt hz.1)
  apply no_straddling (fun t ht => hasDerivWithinAt_pi.1 (hx t ht) i)
    (hp.continuousAt_comp (continuous_apply i).continuousAt)
    (hq.continuousAt_comp (continuous_apply i).continuousAt) hz
  rcases lt_or_gt_of_ne hne with h | h
  · left
    filter_upwards [hc.eventually (Ioi_mem_nhds h)] with t ht he
    change a i (x t i) * (b i (x t i) - _) < 0
    rw [he]
    exact mul_neg_of_pos_of_neg hz0 (sub_neg.2 ht)
  · right
    filter_upwards [hc.eventually (Iio_mem_nhds h)] with t ht he
    change 0 < a i (x t i) * (b i (x t i) - _)
    rw [he]
    exact mul_pos hz0 (sub_pos.2 ht)

/-- **Convergence to an equilibrium** (Cohen and Grossberg 1983, Theorem 3, "Global Pattern
Formation": "Let all the hypotheses of Theorem 1 hold. Also suppose that no level sets of the
functions b_i contain an open interval and that the subsystem suprathreshold equilibrium vectors
are countable. Then each admissible trajectory converges to an equilibrium point."). Assume
hypotheses a)–d) (`StandingHypotheses`) and e)–f) (`BoundaryHypotheses`) of Theorem 1, and give
each `d_i` the inhibitory signal threshold `Γ_i ≥ 0` that the notion of a suprathreshold value
presupposes (Eq. (48)): `d_i(ξ) = 0` for `0 ≤ ξ ≤ Γ_i` and `d_i'(ξ) > 0` for `ξ > Γ_i`. Assume
that no level set of any `b_i` contains an open interval of `(0, ∞)`, and that for every set `U`
of indices the suprathreshold equilibrium vectors of the subsystem on `U` form a countable set:
the vectors `y`, zero off `U`, with `y_i > Γ_i` and
`a_i(y_i) [b_i(y_i) - ∑_{k ∈ U} c_ik d_k(y_k)] = 0` for every `i ∈ U`, that is, the equilibria
with every variable above its threshold of the system obtained from Eq. (1) by eliminating the
variables outside `U` (Sections V–VII). Let `x` be a forward solution of Eq. (1) on `[0, ∞)`
(derivative `field (x t)` within `[0, ∞)` at every `t ≥ 0`, one-sided at `0`) with every
coordinate of `x 0` positive, an admissible trajectory by Lemma 1. Then there is an equilibrium
`e` of Eq. (1), with every coordinate nonnegative and `field e = 0`, such that `x t → e` as
`t → ∞`.

Source: Cohen and Grossberg (1983), Theorem 3, with the thresholds of Eq. (48). -/
public theorem tendsto_equilibrium (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ)
    (hstd : StandingHypotheses a b d C) (hbdry : BoundaryHypotheses a b d C)
    (Γ : ι → ℝ) (hΓ : ∀ i, 0 ≤ Γ i) (hsub : ∀ i ξ, 0 ≤ ξ → ξ ≤ Γ i → d i ξ = 0)
    (hsupra : ∀ i ξ, Γ i < ξ → 0 < deriv (d i) ξ)
    (hlevel : ∀ i (c u v : ℝ), 0 ≤ u → u < v → ∃ ξ ∈ Set.Ioo u v, b i ξ ≠ c)
    (hcount : ∀ U : Finset ι, Set.Countable {y : ι → ℝ |
      (∀ i ∈ U, Γ i < y i ∧ a i (y i) * (b i (y i) - ∑ k ∈ U, C i k * d k (y k)) = 0) ∧
        ∀ i ∉ U, y i = 0})
    (x : ℝ → ι → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (field a b d C (x t)) (Set.Ici 0) t)
    (hx0 : ∀ i, 0 < x 0 i) :
    ∃ e : ι → ℝ, (∀ i, 0 ≤ e i) ∧ field a b d C e = 0 ∧ Tendsto x atTop (𝓝 e) := by
  classical
  obtain ⟨hp, M, hM⟩ := pos_and_bounded a b d C hstd hbdry x hx hx0
  choose l B hl hlow hB hagree hzero using regular_input hstd hbdry hx hp hM
  let K := Icc l (fun _ : ι => M)
  have hK : IsCompact K := isCompact_Icc
  have hm (t) (ht : 0 ≤ t) : x t ∈ K := ⟨fun i => hlow i t ht, hM t ht⟩
  have hbox (y) (hy : y ∈ K) (i) : y i ∈ Icc 0 M := ⟨(hl i).trans (hy.1 i), hy.2 i⟩
  have haz (y) (hy : y ∈ K) (i) (hi : y i = 0) : a i (y i) = 0 := by
    rw [hi]
    exact hzero i (le_antisymm (hi ▸ hy.1 i) (hl i))
  have ha (y) (hy : y ∈ K) (i) : 0 ≤ a i (y i) := by
    rcases (hbox y hy i).1.eq_or_lt with he | h
    · exact (haz y hy i he.symm).ge
    · exact (hstd.pos_a i _ h).le
  have hag (y) (hy : y ∈ K) : field a B d C y = field a b d C y := by
    funext i
    rcases (hbox y hy i).1.eq_or_lt with he | h
    · simp [field, haz y hy i he.symm]
    · simp [field, hagree i _ (hy.1 i) h]
  have hs : StandingHypotheses a B d C :=
    { hstd with continuousOn_b := fun i => (hB i).mono Ioi_subset_Ici_self }
  have hd (i) : ContinuousOn (fun y => d i (y i)) K :=
    (hs.differentiableOn_d i).continuousOn.comp (continuous_apply i).continuousOn
      fun y hy => (hbox y hy i).1
  have hF : ContinuousOn (field a B d C) K := continuousOn_pi.2 fun i =>
    ((hs.continuousOn_a i).comp (continuous_apply i).continuousOn (fun y hy => (hbox y hy i).1)).mul
      (((hB i).comp (continuous_apply i).continuousOn (fun y hy => (hbox y hy i).1)).sub
        (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hd j)))
  have hxB (t) (ht : 0 ≤ t) : HasDerivWithinAt x (field a B d C (x t)) (Ici 0) t :=
    (hag _ (hm t ht)) ▸ hx t ht
  have hstat := active_stationary hs hB hK hF hbox ha hΓ hsub hsupra hm hxB
  let A := {y ∈ K | MapClusterPt y atTop x}
  obtain ⟨e, he, hecl⟩ := hK.exists_mapClusterPt_of_frequently
    (((eventually_ge_atTop (0 : ℝ)).mono hm).frequently)
  have hsig (j) : Tendsto (fun t => d j (x t j)) atTop (𝓝 (d j (e j))) := by
    refine observable_limit hK hm (fun t ht => (hx t ht).continuousWithinAt) (hd j)
      (countable_signals (A := A) hΓ hsub hcount (fun y hy i => (hbox y hy.1 i).1)
        (fun y hy i hi => hag y hy.1 ▸ hstat y hy.1 hy.2 i hi) j) ?_ he hecl
    exact fun y hy hc => ⟨y, ⟨hy, hc⟩, rfl⟩
  have hinput (i) : Tendsto (fun t => ∑ k, C i k * d k (x t k)) atTop
      (𝓝 (∑ k, C i k * d k (e k))) := tendsto_finsetSum _ fun k _ => (hsig k).const_mul _
  have hunique (y) (hy : y ∈ K) (hc : MapClusterPt y atTop x) : y = e := by
    funext i
    exact le_antisymm
      (coordinate_le (hstd.pos_a i) (hlevel i) hx (hinput i) hecl hc (hbox e he i).1)
      (coordinate_le (hstd.pos_a i) (hlevel i) hx (hinput i) hc hecl (hbox y hy i).1)
  refine ⟨e, fun i => (hbox e he i).1, ?_,
    hK.tendsto_nhds_of_unique_mapClusterPt ((eventually_ge_atTop _).mono hm) hunique⟩
  obtain ⟨g, _, hg, hgK, hgcl⟩ := cluster_arc hK hF hm hxB hecl
  have hconst : g =ᶠ[𝓝 0] fun _ => e := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with r hr
    exact hunique _ (hgK hr) (hgcl r hr)
  rw [← hag e he]
  exact hg.unique ((hasDerivAt_const 0 e).congr_of_eventuallyEq hconst)

end WantedExt.Biology.Neuroscience.CohenGrossbergWanted
