/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stoichiometric producer–grazer model with costly feeding effort

Biomasses `x, y` are measured in carbon units. Phosphorus is closed: `P - θy` is the
phosphorus in the producer, not a third dynamical variable. The open biomass rectangle is
not the smaller triangle `qx + θy ≤ P`: the nutrient ceiling is a limit on growth, not an
instantaneous constraint on every initial condition. Fixed effort and adaptive effort share
the same biomass rates. We use the continuous extension of ingestion times food quality at
zero producer biomass, rather than assigning a biological meaning to a quotient by zero.

O. Oladepo and A. Peace, *Nutrient-Driven Adaptive Evolution of Foraging Traits Impacts
Producer-Grazer Dynamics*, Bull. Math. Biol. 87 (2025), 102, doi:10.1007/s11538-025-01482-6.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace ProducerGrazer

/-- Positive constants of the closed phosphorus model: producer growth `b`, light ceiling `K`,
total phosphorus `P`, producer quota `q`, grazer quota `θ`, conversion efficiency `e`, encounter
rate `μ`, handling time `τ` and grazer loss `d`. Effort is supplied separately.

Sources: Oladepo and Peace (2025), System (1) and Eq. (2), doi:10.1007/s11538-025-01482-6. -/
structure Parameters where
  b : ℝ
  K : ℝ
  P : ℝ
  q : ℝ
  θ : ℝ
  e : ℝ
  μ : ℝ
  τ : ℝ
  d : ℝ
  b_pos : 0 < b
  K_pos : 0 < K
  P_pos : 0 < P
  q_pos : 0 < q
  θ_pos : 0 < θ
  e_pos : 0 < e
  μ_pos : 0 < μ
  τ_pos : 0 < τ
  d_pos : 0 < d

namespace Parameters

/-- For model parameters `p` and grazer biomass `y`, the effective producer ceiling is
`min(K, (P - θy)/q)`; at `y = 0` this is `k = min(K, P/q)`.

Sources: Oladepo and Peace (2025), System (1a) and Eq. (5). -/
def capacity (p : Parameters) (y : ℝ) : ℝ := min p.K ((p.P - p.θ * y) / p.q)

/-- Below the grazer ceiling `y < P/θ` the effective capacity is positive. For nonnegative `y`
it is at most the grazer-free capacity, and `q` times the capacity plus `θy` is at most `P`.

Sources: derived here from Oladepo and Peace (2025), System (1a) and Eq. (5). -/
theorem capacity_bounds (p : Parameters) {y : ℝ} (hy : 0 ≤ y) (hP : y < p.P / p.θ) :
    0 < p.capacity y ∧ p.capacity y ≤ p.capacity 0 ∧ p.q * p.capacity y + p.θ * y ≤ p.P := by
  have h : p.θ * y < p.P := by simpa [mul_comm] using (lt_div_iff₀ p.θ_pos).mp hP
  refine ⟨lt_min p.K_pos (div_pos (sub_pos.mpr h) p.q_pos), ?_, ?_⟩
  · unfold capacity
    apply min_le_min le_rfl
    apply div_le_div_of_nonneg_right _ p.q_pos.le
    simpa using mul_nonneg p.θ_pos.le hy
  · have hb := (le_div_iff₀ p.q_pos).mp (min_le_right p.K ((p.P - p.θ * y) / p.q))
    unfold capacity
    linarith only [hb, mul_comm p.q (min p.K ((p.P - p.θ * y) / p.q))]

/-- The Holling denominator at biomass `x` and effort `z` is `1 + μzτx`.

Sources: Oladepo and Peace (2025), Eq. (2). -/
def saturationDenominator (p : Parameters) (x z : ℝ) : ℝ := 1 + p.μ * z * p.τ * x

/-- Holling type II ingestion at producer biomass `x` and effort `z` is
`μzx/(1 + μzτx)`; the denominator is positive for nonnegative biomass and effort.

Sources: Oladepo and Peace (2025), Eq. (2). -/
def ingestion (p : Parameters) (x z : ℝ) : ℝ := p.μ * z * x / p.saturationDenominator x z

/-- The biomass usable at grazer quota `θ` is `min(x,(P-θy)/θ)`. For positive producer
biomass this is `x` times its food-quality factor.

Sources: derived here from Oladepo and Peace (2025), identity following Eq. (7). -/
def food (p : Parameters) (x y : ℝ) : ℝ := min x ((p.P - p.θ * y) / p.θ)

/-- The grazer per-capita rate is `e μz min(x,(P-θy)/θ)/(1+μzτx) - z - d`.
For `x > 0` this is ingestion times conversion efficiency times the food-quality factor,
less the separate effort and loss costs. The factored form extends to `x = 0`, `θy ≤ P`.

Sources: Oladepo and Peace (2025), Eqs. (1b), (7), (9b) and the identity following (7). -/
def fitness (p : Parameters) (x y z : ℝ) : ℝ :=
  p.e * (p.μ * z * p.food x y / p.saturationDenominator x z) - z - p.d

/-- At positive producer biomass `x`, for every grazer biomass `y` and effort `z`, the
regularized fitness agrees with `e min(1, ((P-θy)/x)/θ) f(x) - z - d`.

Sources: Oladepo and Peace (2025), Eqs. (1b), (2) and (9b). -/
theorem fitness_eq (p : Parameters) {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    p.fitness x y z = p.e * min 1 (((p.P - p.θ * y) / x) / p.θ) * p.ingestion x z - z - p.d := by
  have hm : min 1 (((p.P - p.θ * y) / x) / p.θ) * x = p.food x y := by
    rw [div_right_comm]
    rcases le_total x ((p.P - p.θ * y) / p.θ) with h | h
    · rw [min_eq_left ((one_le_div hx).mpr h), one_mul, food, min_eq_left h]
    · rw [min_eq_right ((div_le_one hx).mpr h), div_mul_cancel₀ _ hx.ne', food, min_eq_right h]
  unfold fitness ingestion
  rw [← hm]
  ring

/-- The producer per-capita rate at biomasses `x,y` and effort `z` is
`b(1-x/C) - μzy/(1+μzτx)` with `C = min(K,(P-θy)/q)`. It describes growth below `y=P/θ`.

Sources: Oladepo and Peace (2025), Eqs. (9a) and (13a). -/
def producerFactor (p : Parameters) (x y z : ℝ) : ℝ :=
  p.b * (1 - x / p.capacity y) - p.μ * z / p.saturationDenominator x z * y

/-- The biomass rates, in producer–grazer order, are `x(b(1-x/C)-μzy/(1+μzτx))` and
`y G(x,y,z)`, with `C = min(K,(P-θy)/q)` and `G` the grazer fitness. The model uses this
formula for `0 < x`, `0 ≤ y < P/θ`, positive effort `z`, and its extinction-axis extension.
Real division elsewhere is totalized; it does not describe the singular phosphorus boundary.

Sources: Oladepo and Peace (2025), Systems (1), (9) and (13). -/
def biomassRates (p : Parameters) (x y z : ℝ) : ℝ × ℝ :=
  (x * p.producerFactor x y z, y * p.fitness x y z)

private theorem den_pos (p : Parameters) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
      0 < p.saturationDenominator x z :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg (mul_nonneg p.μ_pos.le hz) p.τ_pos.le) hx)

/-- For nonnegative producer biomass `x` and `y < P/θ`, at any effort `z`, the producer
rate is `b x min(1-x/K, 1-x/((P-θy)/q)) - f(x)y`, where `f` is ingestion at effort `z`.

Sources: Oladepo and Peace (2025), System (1a). -/
theorem producerRate_eq (p : Parameters) {x y : ℝ} (hx : 0 ≤ x) (hy : y < p.P / p.θ) (z : ℝ) :
    (p.biomassRates x y z).1 = p.b * x * min (1 - x / p.K) (1 - x / ((p.P - p.θ * y) / p.q)) -
      p.ingestion x z * y := by
  have hy' := (lt_div_iff₀ p.θ_pos).mp hy
  have hc : 0 < (p.P - p.θ * y) / p.q := div_pos (by linarith only [hy', mul_comm y p.θ]) p.q_pos
  unfold biomassRates producerFactor capacity ingestion
  dsimp only
  rcases le_total p.K ((p.P - p.θ * y) / p.q) with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_left (div_le_div_of_nonneg_left hx p.K_pos h) 1)]
    ring
  · rw [min_eq_right h, min_eq_right (sub_le_sub_left (div_le_div_of_nonneg_left hx hc h) 1)]
    ring

/-- The selection gradient for effort is `e μ min(x,(P-θy)/θ)/(1+μzτx)² - 1`, at biomasses
`x,y` and effort `z`. It agrees with the fitness derivative for nonnegative `x,z`.

Sources: Oladepo and Peace (2025), Eqs. (3) and (13). -/
def gradient (p : Parameters) (x y z : ℝ) : ℝ :=
  p.e * (p.μ * p.food x y / (p.saturationDenominator x z) ^ 2) - 1

/-- At nonnegative biomass `x` and effort `z`, holding `x,y` fixed, the fitness derivative in
`z` is `e μ min(x,(P-θy)/θ)/(1+μzτx)² - 1`.

Sources: Oladepo and Peace (2025), Eqs. (3) and (13); differentiated here from (9b). -/
theorem hasDerivAt_fitness (p : Parameters) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (y : ℝ) :
    HasDerivAt (p.fitness x y)
      (p.e * (p.μ * p.food x y / (p.saturationDenominator x z) ^ 2) - 1) z := by
  have hn := (((hasDerivAt_id z).const_mul p.μ).mul_const (p.food x y))
  have hd := ((((hasDerivAt_id z).const_mul p.μ).mul_const p.τ).mul_const x).const_add 1
  have h₁ := ((hn.div hd (p.den_pos hx hz).ne').const_mul p.e).sub (hasDerivAt_id z)
  have h := h₁.sub_const p.d
  convert h using 1 <;> first | rfl | (dsimp [saturationDenominator]; ring)

/-- At variance `v`, effort bounds `l,u`, biomasses `x,y`, and effort `z`, the adaptive rate is
`v (u-z)(z-l) [e μ min(x,(P-θy)/θ)/(1+μzτx)² - 1]`. The bracket is the partial derivative
of fitness on the biological domain. In particular both effort endpoints give zero rate.

Sources: Oladepo and Peace (2025), Eq. (3) and Systems (4), (13). -/
def effortRate (p : Parameters) (v l u x y z : ℝ) : ℝ :=
  v * (u - z) * (z - l) * p.gradient x y z

private theorem capacity_zero_pos (p : Parameters) : 0 < p.capacity 0 :=
  (p.capacity_bounds le_rfl (div_pos p.P_pos p.θ_pos)).1

/-- On the grazer-free axis, for every real `x` and every effort `z`,
the biomass rates vanish exactly at total extinction `x = 0` or at `x = min(K,P/q)`.

Sources: Oladepo and Peace (2025), boundary equilibria preceding Theorem 2. -/
theorem grazerFree_equilibrium_iff (p : Parameters) (x z : ℝ) :
    p.biomassRates x 0 z = 0 ↔ x = 0 ∨ x = p.capacity 0 := by
  have hk := p.capacity_zero_pos
  simp [biomassRates, producerFactor, Prod.ext_iff, mul_eq_zero, p.b_pos.ne', sub_eq_zero,
    eq_comm (a := (1 : ℝ)), div_eq_one_iff_eq hk.ne']

/-- On the producer-free axis, for `y ≤ P/θ` and positive effort `z`, both biomass
rates vanish if and only if `y = 0`.

Sources: derived here from Oladepo and Peace (2025), System (9) and Theorem 2. -/
theorem producerFree_equilibrium_iff (p : Parameters) {y z : ℝ} (hy : y ≤ p.P / p.θ)
    (hz : 0 < z) : p.biomassRates 0 y z = 0 ↔ y = 0 := by
  have hy' := (le_div_iff₀ p.θ_pos).mp hy
  have ha : 0 ≤ (p.P - p.θ * y) / p.θ :=
      div_nonneg (by linarith only [hy', mul_comm y p.θ]) p.θ_pos.le
  have hcost : -z - p.d ≠ 0 := ne_of_lt (by linarith only [hz, p.d_pos])
  simp [biomassRates, fitness, food, min_eq_left ha, hcost, Prod.ext_iff]

/-- With nonzero variance `v`, a grazer-free state `(x,0,z)` is an adaptive equilibrium exactly
when `x` is zero or `min(K,P/q)` and `z` is an effort endpoint or the fitness gradient vanishes.

Sources: derived here from Oladepo and Peace (2025), System (13) preceding Theorem 5. -/
theorem adaptiveGrazerFree_equilibrium_iff (p : Parameters) {v : ℝ} (hv : v ≠ 0) (l u x z : ℝ) :
    (p.biomassRates x 0 z = 0 ∧ p.effortRate v l u x 0 z = 0) ↔
      (x = 0 ∨ x = p.capacity 0) ∧ (z = u ∨ z = l ∨
        p.e * (p.μ * p.food x 0 / (p.saturationDenominator x z) ^ 2) = 1) := by
  rw [p.grazerFree_equilibrium_iff]
  simp only [effortRate, gradient, mul_eq_zero, hv, false_or, sub_eq_zero]
  rw [eq_comm (a := u) (b := z), or_assoc]

/-- At positive biomasses `x,y` and positive effort `z`, with `y < P/θ`, coexistence is an
equilibrium exactly when the producer is strictly below its effective capacity, its per-capita
growth balances grazing, and the grazer's quality-adjusted ingestion balances its two loss
rates. The strict capacity inequality is a consequence of positive grazing.

Sources: derived here from Oladepo and Peace (2025), Eqs. (9a,b). -/
theorem coexistence_equilibrium_iff (p : Parameters) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hP : y < p.P / p.θ) : p.biomassRates x y z = 0 ↔
      x < p.capacity y ∧ p.b * (1 - x / p.capacity y) = p.μ * z / p.saturationDenominator x z * y ∧
      p.e * min 1 (((p.P - p.θ * y) / x) / p.θ) * p.ingestion x z = z + p.d := by
  simp only [biomassRates, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hx.ne', hy.ne',
    false_or, producerFactor, p.fitness_eq hx, sub_eq_iff_eq_add, zero_add]
  have hfeed := mul_pos (div_pos (mul_pos p.μ_pos hz) (p.den_pos hx.le hz.le)) hy
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(div_lt_one (p.capacity_bounds hy.le hP).1).mp ?_, h₁, by linarith only [h₂]⟩
    have h := pos_of_mul_pos_right (h₁ ▸ hfeed : 0 < p.b * (1 - x / p.capacity y)) p.b_pos.le
    linarith
  · exact fun ⟨_, h₁, h₂⟩ => ⟨h₁, by linarith only [h₂]⟩

private theorem linear_nonneg {a g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) (ha : ∀ t ∈ Icc 0 T, HasDerivAt a (g t * a t) t)
    (h0 : 0 ≤ a 0) : 0 ≤ a T := by
  by_contra! hn
  have hc : ContinuousOn a (Icc 0 T) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' hT hc (show 0 ∈ Icc (a T) (a 0) from ⟨hn.le, h0⟩)
  exact hn.ne (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc hg ha hs hzero
    T (right_mem_Icc.mpr hT))

private theorem firstExit {E : Type*} [TopologicalSpace E] {w : ℝ → E} {U : Set E} {T : ℝ}
    (hU : IsOpen U) (hT : 0 ≤ T) (hc : ContinuousOn w (Icc 0 T)) (h0 : w 0 ∈ U)
    (keep : ∀ t ∈ Ioc 0 T, (∀ s ∈ Ico 0 t, w s ∈ U) → w t ∈ U) : w T ∈ U := by
  by_contra hn
  let S := Icc 0 T ∩ w ⁻¹' Uᶜ
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl
  have hb : BddBelow S := ⟨0, fun _ h => h.1.1⟩
  have hm := hS.csInf_mem (show S.Nonempty from ⟨T, ⟨hT, le_rfl⟩, hn⟩) hb
  have hpos : 0 < sInf S := hm.1.1.lt_of_ne (fun he => hm.2 (he ▸ h0))
  refine hm.2 (keep _ ⟨hpos, hm.1.2⟩ ?_)
  intro s hs
  by_contra h
  exact hs.2.not_ge (csInf_le hb (show s ∈ S from ⟨⟨hs.1, hs.2.le.trans hm.1.2⟩, h⟩))

private theorem closedAtHit {a : ℝ → ℝ} {l u t : ℝ} (ht : 0 < t) (hc : ContinuousAt a t)
    (h : ∀ s ∈ Ico 0 t, a s ∈ Ioo l u) : a t ∈ Icc l u := by
  apply isClosed_Icc.mem_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs using Ioo_subset_Icc_self (h s ⟨hs.1.le, hs.2⟩)

private theorem effort_bounds {p : Parameters} {x y z : ℝ → ℝ} {v l u T : ℝ} (hT : 0 ≤ T)
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (hx : ∀ s ∈ Icc 0 T, 0 ≤ x s) (hz : ∀ s ∈ Icc 0 T, 0 ≤ z s)
    (dz : ∀ s ∈ Icc 0 T, HasDerivAt z (p.effortRate v l u (x s) (y s) (z s)) s)
    (h0 : z 0 ∈ Icc l u) : z T ∈ Icc l u := by
  have cn : ∀ s ∈ Icc 0 T, p.saturationDenominator (x s) (z s) ≠ 0 :=
      fun s hs => (p.den_pos (hx s hs) (hz s hs)).ne'
  have cg : ContinuousOn (fun s => p.gradient (x s) (y s) (z s)) (Icc 0 T) := by
    have cd : ContinuousOn (fun s => p.saturationDenominator (x s) (z s)) (Icc 0 T) := by
      unfold saturationDenominator
      fun_prop
    have cf : ContinuousOn (fun s => p.food (x s) (y s)) (Icc 0 T) := by unfold food; fun_prop
    exact (continuousOn_const.mul ((continuousOn_const.mul cf).div (cd.pow 2)
      (fun s hs => pow_ne_zero _ (cn s hs)))).sub continuousOn_const
  constructor
  · apply sub_nonneg.mp
    apply linear_nonneg (a := fun s => z s - l)
      (g := fun s => v * (u - z s) * p.gradient (x s) (y s) (z s)) hT
    · fun_prop
    · intro s hs
      exact ((dz s hs).sub_const l).congr_deriv (by unfold effortRate; ring)
    · exact sub_nonneg.mpr h0.1
  · apply sub_nonneg.mp
    apply linear_nonneg (a := fun s => u - z s)
      (g := fun s => -(v * (z s - l) * p.gradient (x s) (y s) (z s))) hT
    · fun_prop
    · intro s hs
      exact ((dz s hs).const_sub u).congr_deriv (by unfold effortRate; ring)
    · exact sub_nonneg.mpr h0.2

/-- **Invariant adaptive box.** Let `x,y,z` solve the two biomass equations and the adaptive
rate equation with variance `v` and effort bounds `l,u` on `[0,T]`, `T ≥ 0`. Suppose `l > 0`,
`0 < x(0) < min(K,P/q)`, `0 < y(0) < P/θ`, and `l ≤ z(0) ≤ u`. At `T` both strict biomass
bounds and both closed effort bounds still hold. This works for every real `v`, in particular
for the positive genetic variance of the adaptive model; zero variance recovers fixed effort.

Sources: Oladepo and Peace (2025), Theorem 4, System (13) and Appendix B.1. -/
theorem adaptive_invariant (p : Parameters) {x y z : ℝ → ℝ} {v l u T : ℝ} (hT : 0 ≤ T)
    (hl : 0 < l) (x0 : x 0 ∈ Ioo 0 (p.capacity 0)) (y0 : y 0 ∈ Ioo 0 (p.P / p.θ))
    (z0 : z 0 ∈ Icc l u)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (p.biomassRates (x t) (y t) (z t)).1 t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (p.biomassRates (x t) (y t) (z t)).2 t)
    (dz : ∀ t ∈ Icc 0 T, HasDerivAt z (p.effortRate v l u (x t) (y t) (z t)) t) :
    x T ∈ Ioo 0 (p.capacity 0) ∧ y T ∈ Ioo 0 (p.P / p.θ) ∧ z T ∈ Icc l u := by
  have cx : ContinuousOn x (Icc 0 T) := fun s hs => (dx s hs).continuousAt.continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) := fun s hs => (dy s hs).continuousAt.continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun s hs => (dz s hs).continuousAt.continuousWithinAt
  let U := Ioo 0 (p.capacity 0) ×ˢ (Ioo 0 (p.P / p.θ) ×ˢ Ioo (l / 2) (u + 1))
  let w := fun t => (x t, y t, z t)
  have hopen : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have initial : w 0 ∈ U := ⟨x0, y0, by linarith [z0.1], by linarith [z0.2]⟩
  have c : ContinuousOn w (Icc 0 T) := cx.prodMk (cy.prodMk cz)
  have keep : ∀ t ∈ Ioc 0 T, (∀ s ∈ Ico 0 t, w s ∈ U) → w t ∈ U := by
    intro t ht before
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have tr := sub (right_mem_Icc.mpr ht.1.le)
    have xt := closedAtHit ht.1 (dx t tr).continuousAt (fun s hs => (before s hs).1)
    have yt := closedAtHit ht.1 (dy t tr).continuousAt (fun s hs => (before s hs).2.1)
    have zt := closedAtHit ht.1 (dz t tr).continuousAt (fun s hs => (before s hs).2.2)
    have xx : ∀ s ∈ Icc 0 t, 0 ≤ x s := fun s hs => by
      rcases hs.2.lt_or_eq with h | rfl
      · exact (before s ⟨hs.1, h⟩).1.1.le
      · exact xt.1
    have zz : ∀ s ∈ Icc 0 t, 0 < z s := fun s hs => by
      rcases hs.2.lt_or_eq with h | rfl
      · linarith [(before s ⟨hs.1, h⟩).2.2.1]
      · linarith [zt.1]
    have hden : ∀ s ∈ Icc 0 t, p.saturationDenominator (x s) (z s) ≠ 0 := fun s hs =>
      (p.den_pos (xx s hs) (zz s hs).le).ne'
    have xs := cx.mono sub
    have ys := cy.mono sub
    have zs := cz.mono sub
    have zbound := effort_bounds ht.1.le xs ys zs xx (fun s hs => (zz s hs).le)
      (fun s hs => dz s (sub hs)) z0
    have yup : y t < p.P / p.θ := by
      refine yt.2.lt_of_ne fun he => ?_
      have hb := MathlibExt.Analysis.ODE.BandBarrier.deriv_nonneg_of_first_hit ht.1
        (dy t tr) (fun s hs => (before s hs).2.1.2) he
      have hph : p.P - p.θ * y t = 0 := by rw [he]; field_simp [p.θ_pos.ne']; ring
      have hypos := div_pos p.P_pos p.θ_pos
      have hneg : p.fitness (x t) (y t) (z t) < 0 := by
        simp [fitness, food, hph, min_eq_right xt.1]
        linarith only [zz t (right_mem_Icc.mpr ht.1.le), p.d_pos]
      exact (mul_neg_of_pos_of_neg (he ▸ hypos : 0 < y t) hneg).not_ge hb
    have ylo : 0 < y t := by
      refine lt_of_le_of_ne yt.1 fun he => ?_
      have cf : ContinuousOn (fun s => p.fitness (x s) (y s) (z s)) (Icc 0 t) := by
        have cd : ContinuousOn (fun s => p.saturationDenominator (x s) (z s)) (Icc 0 t) := by
          unfold saturationDenominator
          fun_prop
        have cf : ContinuousOn (fun s => p.food (x s) (y s)) (Icc 0 t) := by unfold food; fun_prop
        exact ((continuousOn_const.mul
          (((continuousOn_const.mul zs).mul cf).div cd hden)).sub zs).sub continuousOn_const
      have yzero := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc cf
        (fun s hs => (dy s (sub hs)).congr_deriv (mul_comm _ _))
        (right_mem_Icc.mpr ht.1.le) he.symm 0 (left_mem_Icc.mpr ht.1.le)
      exact y0.1.ne' yzero
    have hcap : ∀ s ∈ Icc 0 t, 0 < p.capacity (y s) := by
      intro s hs
      rcases hs.2.lt_or_eq with h | rfl
      · exact (p.capacity_bounds (before s ⟨hs.1, h⟩).2.1.1.le (before s ⟨hs.1, h⟩).2.1.2).1
      · exact (p.capacity_bounds yt.1 yup).1
    have xlo : 0 < x t := by
      refine lt_of_le_of_ne xt.1 fun he => ?_
      have cf : ContinuousOn (fun s => p.producerFactor (x s) (y s) (z s)) (Icc 0 t) := by
        have hc : ContinuousOn (fun s => p.capacity (y s)) (Icc 0 t) := by unfold capacity; fun_prop
        have hc' : ∀ s ∈ Icc 0 t, p.capacity (y s) ≠ 0 := fun s hs => (hcap s hs).ne'
        have cd : ContinuousOn (fun s => p.saturationDenominator (x s) (z s)) (Icc 0 t) := by
          unfold saturationDenominator
          fun_prop
        exact (continuousOn_const.mul (continuousOn_const.sub (xs.div hc hc'))).sub
          (((continuousOn_const.mul zs).div cd hden).mul ys)
      have xzero := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc cf
        (fun s hs => (dx s (sub hs)).congr_deriv (mul_comm _ _))
        (right_mem_Icc.mpr ht.1.le) he.symm 0 (left_mem_Icc.mpr ht.1.le)
      exact x0.1.ne' xzero
    have xup : x t < p.capacity 0 := by
      refine xt.2.lt_of_ne fun he => ?_
      have hb := MathlibExt.Analysis.ODE.BandBarrier.deriv_nonneg_of_first_hit ht.1
        (dx t tr) (fun s hs => (before s hs).1.2) he
      have hs := p.capacity_bounds yt.1 yup
      have h1 : 1 ≤ x t / p.capacity (y t) := (one_le_div hs.1).mpr (he ▸ hs.2.1)
      have zp := zz t (right_mem_Icc.mpr ht.1.le)
      have hp := mul_pos (div_pos (mul_pos p.μ_pos zp) (p.den_pos xt.1 zp.le)) ylo
      have hn : p.producerFactor (x t) (y t) (z t) < 0 := by
        unfold producerFactor
        linarith only [hp, mul_nonpos_of_nonneg_of_nonpos p.b_pos.le (sub_nonpos.mpr h1)]
      exact (mul_neg_of_pos_of_neg xlo hn).not_ge hb
    exact ⟨⟨xlo, xup⟩, ⟨ylo, yup⟩, by linarith [zbound.1], by linarith [zbound.2]⟩
  have hall : ∀ s ∈ Icc 0 T, w s ∈ U := fun s hs => firstExit hopen hs.1
    (c.mono (Icc_subset_Icc_right hs.2)) initial (fun t ht => keep t ⟨ht.1, ht.2.trans hs.2⟩)
  have h := hall T (right_mem_Icc.mpr hT)
  exact ⟨h.1, h.2.1, effort_bounds hT cx cy cz (fun s hs => (hall s hs).1.1.le)
    (fun s hs => by linarith [(hall s hs).2.2.1]) dz z0⟩

/-- **Invariant biomass rectangle for fixed effort.** Let `z > 0` be fixed and `x,y` solve
System (1) on `[0,T]` with `T ≥ 0`. If initially `0 < x < min(K,P/q)` and `0 < y < P/θ`,
then the same strict inequalities hold at `T`.

Sources: Oladepo and Peace (2025), Eq. (8) and Theorem 1. -/
theorem fixed_invariant (p : Parameters) {x y : ℝ → ℝ} {z T : ℝ} (hz : 0 < z) (hT : 0 ≤ T)
    (x0 : x 0 ∈ Ioo 0 (p.capacity 0)) (y0 : y 0 ∈ Ioo 0 (p.P / p.θ))
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (p.biomassRates (x t) (y t) z).1 t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (p.biomassRates (x t) (y t) z).2 t) :
    x T ∈ Ioo 0 (p.capacity 0) ∧ y T ∈ Ioo 0 (p.P / p.θ) := by
  have h := p.adaptive_invariant (z := fun _ => z) (v := 0) (l := z) (u := z) hT hz x0 y0
    ⟨le_rfl, le_rfl⟩ dx dy (fun t _ => by simpa [effortRate] using hasDerivAt_const t z)
  exact ⟨h.1, h.2.1⟩

open MathlibExt.Biology.Dynamics.Logistic MathlibExt.Analysis.ODE

private theorem logistic_escape (p : Parameters) {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ → ℝ, 0 < a 0 ∧ a 0 < r ∧
      (∀ t, 0 ≤ t → HasDerivAt a (p.b * a t * (1 - a t / p.capacity 0)) t) ∧
      ∃ t, 0 ≤ t ∧ p.capacity 0 / 2 < a t := by
  let a₀ := min (r / 2) (p.capacity 0 / 2)
  have hk := p.capacity_zero_pos
  have ha : 0 < a₀ := lt_min (half_pos hr) (half_pos hk)
  have hinit := logistic_zero (r := p.b) a₀ hk.ne'
  refine ⟨logistic p.b (p.capacity 0) a₀, by rwa [hinit], ?_, ?_, ?_⟩
  · rw [hinit]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  · intro t ht
    exact hasDerivAt_logistic hk.ne'
      (logistic_denom_pos hk ha (Or.inl (mul_nonneg p.b_pos.le ht))).ne'
  · have h := (tendsto_logistic_atTop p.b_pos ha (K := p.capacity 0)).eventually
      (lt_mem_nhds (half_lt_self hk))
    exact (h.and (eventually_ge_atTop (0 : ℝ))).exists.imp fun t ht => ⟨ht.2, ht.1⟩

/-- Total extinction is Lyapunov unstable at each fixed effort `z`: grazer-free solutions with
arbitrarily small positive initial producer biomass eventually exceed half its carrying capacity.
The instability holds even without a sign restriction on `z` because the grazer is absent.

Sources: Oladepo and Peace (2025), Theorem 2; proved here along the invariant grazer-free axis. -/
theorem extinction_unstable (p : Parameters) (z : ℝ) :
    ¬ IsLyapunovStable (fun w : ℝ × ℝ => p.biomassRates w.1 w.2 z) 0 := by
  apply not_isLyapunovStable_of_escape (half_pos p.capacity_zero_pos)
  intro r hr
  obtain ⟨a, ha, har, da, t, ht, hesc⟩ := p.logistic_escape hr
  refine ⟨fun s => (a s, 0), ?_, ?_, t, ht, ?_⟩
  · intro s hs
    exact ((da s hs).prodMk (hasDerivAt_const s (0 : ℝ))).congr_deriv (by
      simp [biomassRates, producerFactor]; ring)
  · simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ha, hr] using har
  · simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ((half_pos p.capacity_zero_pos).trans hesc)]
      using (Or.inl hesc.le : p.capacity 0 / 2 ≤ a t ∨ p.capacity 0 / 2 ≤ 0)

/-- Write the adaptive vector field at `(x,y,z)` as the two biomass rates followed by
`v(u-z)(z-l)∂G/∂z`, where `G` is grazer fitness and `v,l,u` are the variance and bounds.

Sources: Oladepo and Peace (2025), Systems (4) and (13). -/
def adaptiveRates (p : Parameters) (v l u : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.biomassRates w.1 w.2.1 w.2.2).1, (p.biomassRates w.1 w.2.1 w.2.2).2,
    p.effortRate v l u w.1 w.2.1 w.2.2)

/-- Every adaptive total-extinction equilibrium `(0,0,z)` is Lyapunov unstable. Assume nonzero
variance `v` and zero effort rate there, with effort bounds `l,u`. At extinction these hypotheses
force `z` to be an endpoint, so the positive producer-only logistic orbit has constant effort.

Sources: Oladepo and Peace (2025), Theorem 5; proved here by an explicit escaping trajectory. -/
theorem adaptiveExtinction_unstable (p : Parameters) {v l u z : ℝ} (hv : v ≠ 0)
    (heq : p.effortRate v l u 0 0 z = 0) :
    ¬ IsLyapunovStable (p.adaptiveRates v l u) (0, 0, z) := by
  have hm : 0 ≤ p.P / p.θ := (div_pos p.P_pos p.θ_pos).le
  have hz : u = z ∨ z = l := by
    simpa [effortRate, gradient, food, min_eq_left hm, hv, mul_eq_zero, sub_eq_zero] using heq
  apply not_isLyapunovStable_of_escape (half_pos p.capacity_zero_pos)
  intro r hr
  obtain ⟨a, ha, har, da, t, ht, hesc⟩ := p.logistic_escape hr
  refine ⟨fun s => (a s, 0, z), ?_, ?_, t, ht, ?_⟩
  · intro s hs
    apply ((da s hs).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk
      (hasDerivAt_const s z))).congr_deriv
    rcases hz with rfl | rfl <;> simp [adaptiveRates, biomassRates, producerFactor, effortRate] <;>
      ring
  · simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ha, hr] using har
  · simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ((half_pos p.capacity_zero_pos).trans hesc)]
      using (Or.inl hesc.le : p.capacity 0 / 2 ≤ a t ∨ p.capacity 0 / 2 ≤ 0)

/-- At the lower endpoint `l ≥ 0` and nonnegative producer biomass `x`, the effort derivative
of the adaptive rate is `v (u-l) (∂G/∂z)(x,y,l)`. No derivative of the food-quality minimum
with respect to the biomasses is needed.

Sources: derived here by differentiating the product in Oladepo and Peace (2025), Eq. (13c). -/
theorem hasDerivAt_effortRate_lower (p : Parameters) {x l : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l)
    (v u y : ℝ) : HasDerivAt (p.effortRate v l u x y) (v * (u - l) * p.gradient x y l) l := by
  have hne := (p.den_pos hx hl).ne'
  have hd : DifferentiableAt ℝ (p.gradient x y) l := by
    unfold gradient saturationDenominator at *
    fun_prop (disch := first | exact hne | exact pow_ne_zero _ hne)
  have hf := (((hasDerivAt_id l).const_sub u).const_mul v).mul ((hasDerivAt_id l).sub_const l)
  exact (hf.mul hd.hasDerivAt).congr_deriv (by simp)

private theorem faces {f : ℝ → ℝ} {a d ε : ℝ} (hε : 0 < ε) (h : HasDerivAt f d a)
    (hd : d < 0) (h0 : f a = 0) : ∃ r ∈ Ioo 0 ε, 0 < f (a - r) ∧ f (a + r) < 0 := by
  have ev := h.tendsto_slope_zero (gt_mem_nhds hd)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ev
  let r := min ε s / 2
  have hr : 0 < r := half_pos (lt_min hε hs)
  have hr' : r < min ε s := half_lt_self (lt_min hε hs)
  have hrs := hr'.trans_le (min_le_right ε s)
  have hn := hsub (a := -r) (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr, hr.ne'] using hrs)
  have hp := hsub (a := r) (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr, hr.ne'] using hrs)
  refine ⟨r, ⟨hr, hr'.trans_le (min_le_left _ _)⟩, ?_, ?_⟩
  · have hmul : (-r)⁻¹ * f (a - r) < 0 := by simpa [h0, sub_eq_add_neg] using hn
    exact (mul_neg_iff.mp hmul).resolve_left (by simp [hr.le]) |>.2
  · have hmul : r⁻¹ * f (a + r) < 0 := by simpa [h0] using hp
    exact (mul_neg_iff.mp hmul).resolve_right (by simp [hr.le]) |>.2

private theorem tube {J : Set ℝ} (hJ : IsCompact J) {Q : ℝ → ℝ → Prop}
    (h : ∀ z ∈ J, ∀ᶠ w : ℝ × ℝ in 𝓝 (z, 0), Q w.1 w.2) :
    ∃ ρ > 0, ∀ z ∈ J, ∀ y : ℝ, |y| ≤ ρ → Q z y := by
  let S := {w : ℝ × ℝ | Q w.1 w.2}
  have hS : S ∈ (𝓝ˢ J) ×ˢ 𝓝 (0 : ℝ) := hJ.mem_nhdsSet_prod_of_forall (fun z hz => by
    rw [← nhds_prod_eq]; exact h z hz)
  obtain ⟨V, hV, W, hW, hsub⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  exact ⟨ρ, hρ, fun z hz y hy => hsub (a := (z, y)) ⟨subset_of_mem_nhdsSet hV hz,
    hB (by simpa [Metric.mem_closedBall, Real.dist_eq] using hy)⟩⟩

private theorem strict_faces {a : ℝ → ℝ} {l u t d : ℝ} (ht : 0 < t) (da : HasDerivAt a d t)
    (ha : ∀ s ∈ Ico 0 t, a s ∈ Ioo l u) (h₁ : a t = l → 0 < d) (h₂ : a t = u → d < 0) :
    a t ∈ Ioo l u := by
  have hc := closedAtHit ht da.continuousAt ha
  refine ⟨hc.1.lt_of_ne (fun he => ?_), hc.2.lt_of_ne (fun he => ?_)⟩
  · have hn := MathlibExt.Analysis.ODE.BandBarrier.deriv_nonneg_of_first_hit ht da.neg
      (fun s hs => neg_lt_neg (ha s hs).1) (congrArg Neg.neg he.symm)
    linarith [h₁ he.symm]
  · exact (h₂ he).not_ge (MathlibExt.Analysis.ODE.BandBarrier.deriv_nonneg_of_first_hit ht da
      (fun s hs => (ha s hs).2) he)

private theorem in_band {a c r : ℝ} : a ∈ Ioo (c - r) (c + r) ↔ |a - c| < r := by
  rw [abs_lt]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem closed_band {a c r : ℝ} (h : a ∈ Icc (c - r) (c + r)) : |a - c| ≤ r := by
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

-- Choose the widths in the order effort, producer, grazer. The producer-only flow does not
-- depend on effort, and the compact effort interval permits a single grazer width on both faces.
private theorem trapping (p : Parameters) {A : ℝ → ℝ → ℝ → ℝ} {z₀ d ε : ℝ}
    (hz₀ : 0 < z₀) (hg : p.fitness (p.capacity 0) 0 z₀ < 0) (hε : 0 < ε)
    (hcA : ∀ z, 0 < z → ContinuousAt (fun w : ℝ × ℝ => A w.1 w.2 z) (p.capacity 0, 0))
    (hA : A (p.capacity 0) 0 z₀ = 0) (dA : HasDerivAt (A (p.capacity 0) 0) d z₀) (hd : d < 0) :
    ∃ δ > 0, ∀ x y z : ℝ → ℝ, ∀ T ≥ 0,
      (∀ s ∈ Icc 0 T, HasDerivAt x (p.biomassRates (x s) (y s) (z s)).1 s) →
      (∀ s ∈ Icc 0 T, HasDerivAt y (p.biomassRates (x s) (y s) (z s)).2 s) →
      (∀ s ∈ Icc 0 T, HasDerivAt z (A (x s) (y s) (z s)) s) →
      |x 0 - p.capacity 0| < δ → |y 0| < δ → |z 0 - z₀| < δ →
      |x T - p.capacity 0| < ε ∧ |y T| < ε ∧ |z T - z₀| < ε ∧
        p.fitness (x T) (y T) (z T) < p.fitness (p.capacity 0) 0 z₀ / 2 := by
  let k := p.capacity 0
  have hk : 0 < k := p.capacity_zero_pos
  have hden := (p.den_pos hk.le hz₀.le).ne'
  have cG : ContinuousAt (fun w : ℝ × ℝ × ℝ => p.fitness w.1 w.2.1 w.2.2) (k, 0, z₀) := by
    unfold fitness food saturationDenominator at *
    fun_prop (disch := exact hden)
  obtain ⟨R, hR, hGR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (cG (gt_mem_nhds (show p.fitness k 0 z₀ < p.fitness k 0 z₀ / 2 by linarith [hg])))
  obtain ⟨a, ha, hAl, hAu⟩ := faces (lt_min (lt_min hε hR) hz₀) dA hd hA
  have al := ha.2.trans_le (min_le_right _ _)
  have aR := ha.2.trans_le (min_le_left _ _) |>.trans_le (min_le_right _ _)
  have aε := ha.2.trans_le (min_le_left _ _) |>.trans_le (min_le_left _ _)
  have evA : ∀ᶠ w : ℝ × ℝ in 𝓝 (k, 0),
      0 < A w.1 w.2 (z₀ - a) ∧ A w.1 w.2 (z₀ + a) < 0 :=
    Filter.Eventually.and ((hcA _ (by linarith)) (lt_mem_nhds hAl))
      ((hcA _ (by linarith [ha.1])) (gt_mem_nhds hAu))
  obtain ⟨B, hB, hAB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp evA
  let b := min (min B k) (min R ε) / 2
  have hb : 0 < b := half_pos (lt_min (lt_min hB hk) (lt_min hR hε))
  have hb' : b < min (min B k) (min R ε) := half_lt_self (lt_min (lt_min hB hk) (lt_min hR hε))
  have bB := hb'.trans_le (min_le_left _ _) |>.trans_le (min_le_left _ _)
  have bk := hb'.trans_le (min_le_left _ _) |>.trans_le (min_le_right _ _)
  have bR := hb'.trans_le (min_le_right _ _) |>.trans_le (min_le_left _ _)
  have bε := hb'.trans_le (min_le_right _ _) |>.trans_le (min_le_right _ _)
  let J := Icc (z₀ - a) (z₀ + a)
  have cx (X : ℝ) (hX : 0 < X) (z : ℝ) (hz : z ∈ J) :
      ContinuousAt (fun w : ℝ × ℝ => (p.biomassRates X w.2 w.1).1) (z, 0) := by
    have hz' : 0 ≤ z := by linarith [hz.1]
    have hd' := (p.den_pos hX.le hz').ne'
    have hc : ContinuousAt (fun w : ℝ × ℝ => p.capacity w.2) (z, 0) := by unfold capacity; fun_prop
    unfold biomassRates producerFactor
    dsimp only
    have hn : ContinuousAt (fun w : ℝ × ℝ => p.saturationDenominator X w.1) (z, 0) := by
      unfold saturationDenominator; fun_prop
    fun_prop (disch := first | exact hd' | exact hk.ne')
  have sl (z : ℝ) : 0 < (p.biomassRates (k - b) 0 z).1 := by
    simp only [biomassRates, producerFactor, mul_zero, sub_zero]
    exact mul_pos (sub_pos.mpr bk)
      (mul_pos p.b_pos (sub_pos.mpr ((div_lt_one hk).mpr (by linarith))))
  have su (z : ℝ) : (p.biomassRates (k + b) 0 z).1 < 0 := by
    simp only [biomassRates, producerFactor, mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg p.b_pos
      (sub_neg.mpr ((one_lt_div hk).mpr (by linarith))))
  obtain ⟨C, hC, hXC⟩ := tube (J := J) isCompact_Icc (Q := fun z y =>
    0 < (p.biomassRates (k - b) y z).1 ∧ (p.biomassRates (k + b) y z).1 < 0) (fun z hz =>
      Filter.Eventually.and ((cx _ (by linarith) z hz) (lt_mem_nhds (sl z)))
        ((cx _ (by linarith) z hz) (gt_mem_nhds (su z))))
  let c := min b C
  have hcp : 0 < c := lt_min hb hC
  have cb : c ≤ b := min_le_left _ _
  have cC : c ≤ C := min_le_right _ _
  refine ⟨min a c, lt_min ha.1 hcp, ?_⟩
  intro x y z T hT dx dy dz hxi hyi hzi
  let U := Ioo (k - b) (k + b) ×ˢ (Ioo (0 - c) (0 + c) ×ˢ Ioo (z₀ - a) (z₀ + a))
  let w := fun t => (x t, y t, z t)
  have hGbox {X Y Z : ℝ} (hX : |X - k| ≤ b) (hY : |Y| ≤ c) (hZ : |Z - z₀| ≤ a) :
      p.fitness X Y Z < p.fitness k 0 z₀ / 2 := by
    apply hGR (a := (X, Y, Z))
    simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using
      And.intro (hX.trans bR.le) ⟨hY.trans (cb.trans bR.le), hZ.trans aR.le⟩
  have hInit : w 0 ∈ U := ⟨in_band.mpr ((lt_min_iff.mp hxi).2.trans_le cb),
    in_band.mpr (by simpa using (lt_min_iff.mp hyi).2), in_band.mpr (lt_min_iff.mp hzi).1⟩
  have cw : ContinuousOn w (Icc 0 T) := fun s hs =>
    ((dx s hs).prodMk ((dy s hs).prodMk (dz s hs))).continuousAt.continuousWithinAt
  have ht := firstExit (U := U) (w := w) (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) hT cw hInit
    (by
      intro t ht before
      have mem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      have bx := fun s hs => (before s hs).1
      have by' := fun s hs => (before s hs).2.1
      have bz := fun s hs => (before s hs).2.2
      have xb := closed_band (closedAtHit ht.1 (dx t mem).continuousAt bx)
      have yb : |y t| ≤ c := by
        simpa using closed_band (closedAtHit ht.1 (dy t mem).continuousAt by')
      have zb := closedAtHit ht.1 (dz t mem).continuousAt bz
      have sg := (hGbox xb yb (closed_band zb)).trans (div_neg_of_neg_of_pos hg (by norm_num))
      have sx := hXC (z t) zb (y t) (yb.trans cC)
      have sz := hAB (a := (x t, y t)) (by
        simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using
          And.intro (xb.trans bB.le) (yb.trans (cb.trans bB.le)))
      refine ⟨strict_faces ht.1 (dx t mem) bx (fun he => by rw [he]; exact sx.1)
          (fun he => by rw [he]; exact sx.2),
        strict_faces ht.1 (dy t mem) by' ?_ ?_,
        strict_faces ht.1 (dz t mem) bz (fun he => by rw [he]; exact sz.1)
          (fun he => by rw [he]; exact sz.2)⟩
      · intro he
        exact mul_pos_of_neg_of_neg (by linarith only [he, hcp]) sg
      · intro he
        exact mul_neg_of_pos_of_neg (by linarith only [he, hcp]) sg)
  have hxt := in_band.mp ht.1
  have hyt : |y T| < c := by simpa using in_band.mp ht.2.1
  have hzt := in_band.mp ht.2.2
  exact ⟨hxt.trans bε, hyt.trans_le cb |>.trans bε, hzt.trans aε, hGbox hxt.le hyt.le hzt.le⟩

/-- A grazer-free adaptive equilibrium at `(k,0,z)`, `k=min(K,P/q)`, `z>0`, is stable:
for every positive tolerance there is a positive initial tolerance such that solutions on any
`[0,T]`, `T ≥ 0`, starting closer in all three coordinates stay within the given tolerance.
Assume positive genetic variance `v`, negative invasion fitness `G(k,0,z)`, `H(k,0,z)=0`,
and `∂H/∂z < 0`, with `H` the adaptive rate at unit variance.

Sources: Oladepo and Peace (2025), Theorem 6, using the derivative of System (13c). -/
theorem adaptiveGrazerFree_stable (p : Parameters) {z₀ v l u : ℝ} (hz : 0 < z₀) (hv : 0 < v)
    (hg : p.fitness (p.capacity 0) 0 z₀ < 0) (he : p.effortRate 1 l u (p.capacity 0) 0 z₀ = 0)
    (hneg : deriv (p.effortRate 1 l u (p.capacity 0) 0) z₀ < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y z : ℝ → ℝ, ∀ T ≥ 0,
      (∀ s ∈ Icc 0 T, HasDerivAt x (p.biomassRates (x s) (y s) (z s)).1 s) →
      (∀ s ∈ Icc 0 T, HasDerivAt y (p.biomassRates (x s) (y s) (z s)).2 s) →
      (∀ s ∈ Icc 0 T, HasDerivAt z (p.effortRate v l u (x s) (y s) (z s)) s) →
      |x 0 - p.capacity 0| < δ → |y 0| < δ → |z 0 - z₀| < δ →
      |x T - p.capacity 0| < ε ∧ |y T| < ε ∧ |z T - z₀| < ε := by
  intro ε hε
  have hc (z : ℝ) (hz' : 0 < z) : ContinuousAt
      (fun w : ℝ × ℝ => p.effortRate v l u w.1 w.2 z) (p.capacity 0, 0) := by
    have hn := (p.den_pos p.capacity_zero_pos.le hz'.le).ne'
    unfold effortRate gradient food saturationDenominator at *
    fun_prop (disch := first | exact hn | exact pow_ne_zero _ hn)
  let H := p.effortRate 1 l u (p.capacity 0) 0
  have hd : DifferentiableAt ℝ H z₀ := by
    by_contra h
    exact hneg.ne (deriv_zero_of_not_differentiableAt h)
  have hf : p.effortRate v l u (p.capacity 0) 0 = fun z => v * H z := by
    funext z
    simp only [H, effortRate, one_mul]; ring
  have dz₀ : HasDerivAt (p.effortRate v l u (p.capacity 0) 0) (v * deriv H z₀) z₀ := by
    rw [hf]; exact hd.hasDerivAt.const_mul v
  have he₀ : p.effortRate v l u (p.capacity 0) 0 z₀ = 0 := by rw [hf]; simp [H, he]
  obtain ⟨δ, hδ, h⟩ := p.trapping hz hg hε hc he₀ dz₀ (mul_neg_of_pos_of_neg hv hneg)
  refine ⟨δ, hδ, ?_⟩
  intro x y z T hT dx dy dz hx hy hz'
  obtain ⟨a, b, c, -⟩ := h x y z T hT dx dy dz hx hy hz'
  exact ⟨a, b, c⟩

private theorem grazer_decay {y g : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (dy : ∀ t, 0 ≤ t → HasDerivAt y (y t * g t) t)
    (hg : ∀ t, 0 ≤ t → g t < c / 2) : Tendsto y atTop (𝓝 0) := by
  have ds (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun s => y s ^ 2)
      (2 * y t ^ 2 * g t) (Ici 0) t :=
    (((dy t ht).pow 2).congr_deriv (by ring)).hasDerivWithinAt
  have hy2 : Tendsto (fun s => y s ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun s => sq_nonneg (y s))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      apply le_exp_mul_of_hasDerivWithinAt_Ici (a := -c) ds _ ht
      intro s hs
      nlinarith only [mul_nonneg (sq_nonneg (y s))
        (show 0 ≤ c - 2 * g s by linarith [hg s hs])]
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hc)).mul_const (y 0 ^ 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp hy2

/-- With fixed positive effort `z`, suppose the grazer's invasion fitness `G(k,0,z)` is negative
at the producer-only equilibrium `k=min(K,P/q)`. It is locally asymptotically stable: for each
positive tolerance there is a positive initial tolerance such that any forward biomass solution
starting within it in both coordinates stays within the given tolerance for all `t ≥ 0` and
converges to `(k,0)` as `t → ∞`. This includes a tie between the nutrient and light ceilings.

Sources: Oladepo and Peace (2025), Theorem 3 and Eq. (11). -/
theorem grazerFree_asymptoticallyStable (p : Parameters) {z : ℝ} (hz : 0 < z)
    (hg : p.fitness (p.capacity 0) 0 z < 0) : ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (p.biomassRates (x t) (y t) z).1 t) →
      (∀ t, 0 ≤ t → HasDerivAt y (p.biomassRates (x t) (y t) z).2 t) →
      |x 0 - p.capacity 0| < δ → |y 0| < δ →
      (∀ t, 0 ≤ t → |x t - p.capacity 0| < ε ∧ |y t| < ε) ∧
        Tendsto x atTop (𝓝 (p.capacity 0)) ∧ Tendsto y atTop (𝓝 0) := by
  intro ε hε
  let k := p.capacity 0
  have hk : 0 < k := p.capacity_zero_pos
  let E := min ε (min (k / 2) (p.P / p.θ))
  have hE : 0 < E := lt_min hε (lt_min (half_pos hk) (div_pos p.P_pos p.θ_pos))
  have dA : HasDerivAt (fun s : ℝ => z - s) (-1) z := (hasDerivAt_id z).const_sub z
  obtain ⟨δ, hδ, h⟩ := p.trapping (A := fun _ _ s => z - s) hz hg hE
    (fun _ _ => continuousAt_const) (sub_self _) dA (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro x y dx dy hxi hyi
  have hb (t : ℝ) (ht : 0 ≤ t) := h x y (fun _ => z) t ht (fun s hs => dx s hs.1)
    (fun s hs => dy s hs.1) (fun s _ => by simpa using hasDerivAt_const s z) hxi hyi
    (by simpa using hδ)
  have ylim : Tendsto y atTop (𝓝 0) := grazer_decay hg dy (fun t ht => (hb t ht).2.2.2)
  have xlb (t : ℝ) (ht : 0 ≤ t) : k / 2 ≤ x t := by
    have h1 := (abs_lt.mp (hb t ht).1).1
    have h2 : E ≤ k / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have xp (t : ℝ) (ht : 0 ≤ t) := (half_pos hk).trans_le (xlb t ht)
  let m := fun t => p.saturationDenominator (x t) z * p.b * x t
  let corr := fun t => (p.μ * z / m t) * y t
  have ml (t : ℝ) (ht : 0 ≤ t) : p.b * (k / 2) ≤ m t := by
    have hn : 1 ≤ p.saturationDenominator (x t) z := by
      unfold saturationDenominator
      linarith only [mul_nonneg (mul_nonneg (mul_nonneg p.μ_pos.le hz.le) p.τ_pos.le) (xp t ht).le]
    calc p.b * (k / 2) ≤ p.b * x t := mul_le_mul_of_nonneg_left (xlb t ht) p.b_pos.le
      _ = (1 * p.b) * x t := by ring
      _ ≤ m t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn p.b_pos.le) (xp t ht).le
  have mpos := mul_pos p.b_pos (half_pos hk)
  have clim : Tendsto corr atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => (p.μ * z / (p.b * (k / 2))) * |y t|)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change |(p.μ * z / m t) * y t| ≤ _
      rw [abs_mul, abs_of_nonneg (div_nonneg (mul_pos p.μ_pos hz).le (mpos.le.trans (ml t ht)))]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_pos p.μ_pos hz).le mpos (ml t ht)) (abs_nonneg _)
    · simpa using ylim.abs.const_mul (p.μ * z / (p.b * (k / 2)))
  have cc : ContinuousAt p.capacity 0 := by unfold capacity; fun_prop
  have lim := ((cc.tendsto.comp ylim).inv₀ hk.ne').add clim
  have invlim : Tendsto (fun t => (x t)⁻¹) atTop (𝓝 k⁻¹) := by
    apply tendsto_of_hasDerivAt_mul_sub (w := fun t => (p.capacity (y t))⁻¹ + corr t) p.b_pos
    · intro t ht
      have hc : 0 < p.capacity (y t) := by
        have h1 : y t < p.P / p.θ := (le_abs_self _).trans_lt ((hb t ht).2.1.trans_le
          ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 := (lt_div_iff₀ p.θ_pos).mp h1
        exact lt_min p.K_pos (div_pos (by linarith only [h2, mul_comm (y t) p.θ]) p.q_pos)
      have hn := (p.den_pos (xp t ht).le hz.le).ne'
      apply ((dx t ht).inv (xp t ht).ne').congr_deriv
      dsimp only [biomassRates, producerFactor, corr, m]
      field_simp [hn, hc.ne', p.b_pos.ne', (xp t ht).ne']
      ring
    · simpa using lim
  refine ⟨fun t ht => ⟨(hb t ht).1.trans_le (min_le_left _ _),
    (hb t ht).2.1.trans_le (min_le_left _ _)⟩, ?_, ylim⟩
  simpa using invlim.inv₀ (inv_ne_zero hk.ne')

private theorem coordinate_linearization (L : (ℝ × ℝ) →L[ℝ] ℝ) {g : ℝ × ℝ → ℝ}
    (hL : ∀ w, ‖L w‖ ≤ ‖w‖) (hg : ContinuousAt g 0) :
    HasFDerivAt (fun w => L w * g w) (g 0 • L) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun w => |g w - g 0|) (𝓝 0) (𝓝 0) := by
    simpa using (hg.tendsto.sub_const (g 0)).abs
  filter_upwards [ht (gt_mem_nhds hc)] with w hw
  simp only [zero_add, map_zero, zero_mul, sub_zero, smul_apply, smul_eq_mul]
  rw [show L w * g w - g 0 * L w = (g w - g 0) * L w by ring, norm_mul]
  exact mul_le_mul hw.le (hL w) (norm_nonneg _) hc.le

/-- At total extinction the derivative of the fixed-effort biomass field is diagonal:
`(h₁,h₂) ↦ (b h₁, -(z+d) h₂)` at every effort `z`. This applies even when `K = P/q`.

Sources: Oladepo and Peace (2025), proof of Theorem 2. -/
theorem hasFDerivAt_extinction (p : Parameters) (z : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => p.biomassRates w.1 w.2 z)
      ((p.b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (-(z + p.d) • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
  have hn : p.saturationDenominator 0 z ≠ 0 := by simp [saturationDenominator]
  have hk := p.capacity_zero_pos.ne'
  have cf : ContinuousAt (fun w : ℝ × ℝ => p.producerFactor w.1 w.2 z) 0 := by
    have hc : ContinuousAt (fun w : ℝ × ℝ => p.capacity w.2) 0 := by unfold capacity; fun_prop
    unfold producerFactor saturationDenominator at *
    fun_prop (disch := first | exact hk | exact hn)
  have cg : ContinuousAt (fun w : ℝ × ℝ => p.fitness w.1 w.2 z) 0 := by
    unfold fitness food saturationDenominator at *
    fun_prop (disch := exact hn)
  have dx := coordinate_linearization (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun w => le_max_left ‖w.1‖ ‖w.2‖) cf
  have dy := coordinate_linearization (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun w => le_max_right ‖w.1‖ ‖w.2‖) cg
  have hfood : p.food 0 0 = 0 := by simp [food, min_eq_left (div_pos p.P_pos p.θ_pos).le]
  simpa [biomassRates, producerFactor, fitness, hfood, neg_add_rev, sub_eq_add_neg, add_comm]
    using dx.prodMk dy

/-- For every fixed positive effort `z`, the Jacobian at extinction has precisely the real
eigenvalues `b` and `-(z+d)`, with opposite signs. Thus the extinction state is a saddle.

Sources: Oladepo and Peace (2025), Theorem 2 and its Jacobian calculation. -/
theorem extinction_saddle (p : Parameters) {z : ℝ} (hz : 0 < z) :
    (∀ r : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (fun w : ℝ × ℝ => p.biomassRates w.1 w.2 z) 0).toLinearMap r ↔
        r = p.b ∨ r = -(z + p.d)) ∧ 0 < p.b ∧ -(z + p.d) < 0 := by
  refine ⟨?_, p.b_pos, neg_neg_of_pos (add_pos hz p.d_pos)⟩
  rw [(p.hasFDerivAt_extinction z).fderiv]
  intro r
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hmem, hn⟩ := h.exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hmem
    have hx : p.b * x = r * x := congrArg Prod.fst he
    have hy : -(z + p.d) * y = r * y := congrArg Prod.snd he
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy0 => hn (by simp [hx0, hy0])
      exact Or.inr (mul_right_cancel₀ hy0 hy.symm)
    · exact Or.inl (mul_right_cancel₀ hx0 hx.symm)
  · rintro (rfl | rfl)
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := ((1, 0) : ℝ × ℝ))
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
      change (p.b * 1, -(z + p.d) * 0) = (p.b * 1, p.b * 0)
      simp
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := ((0, 1) : ℝ × ℝ))
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simp⟩
      change (p.b * 0, -(z + p.d) * 1) = (-(z + p.d) * 0, -(z + p.d) * 1)
      simp

/-- The grazer's guaranteed margin below `P/θ`, in biomass units, is the lesser of its initial
margin `P/θ - y₀` and `1/(eμ)`. It is positive for `y₀ < P/θ`.

Sources: derived here from Oladepo and Peace (2025), System (1b) and Appendix A.1. -/
def phosphorusMargin (p : Parameters) (y₀ : ℝ) : ℝ :=
  min (p.P / p.θ - y₀) (1 / (p.e * p.μ))

/-- Let producer biomass and effort be nonnegative on `[0,T]`, `T ≥ 0`, and let grazer biomass
solve its model equation there, starting at `0 < y(0) < P/θ`. Then `P/θ - y(T)` is bounded below
by the positive, time-independent `min(P/θ - y(0), 1/(eμ))` for fixed or varying effort.

Sources: derived here from Oladepo and Peace (2025), System (1b) and Appendix A.1. -/
theorem phosphorus_separation (p : Parameters) {x y z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (y₀ : y 0 ∈ Ioo 0 (p.P / p.θ)) (hx : ∀ t ∈ Icc 0 T, 0 ≤ x t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (p.biomassRates (x t) (y t) (z t)).2 t) :
    0 < p.phosphorusMargin (y 0) ∧ p.phosphorusMargin (y 0) ≤ p.P / p.θ - y T := by
  let η := p.phosphorusMargin (y 0)
  have hη : 0 < η := lt_min (sub_pos.mpr y₀.2) (one_div_pos.mpr (mul_pos p.e_pos p.μ_pos))
  have hηy : η ≤ p.P / p.θ - y 0 := min_le_left _ _
  have h₀ : y 0 ≤ p.P / p.θ - η := by linarith only [hηy]
  suffices y T ≤ p.P / p.θ - η by exact ⟨hη, by linarith only [this]⟩
  apply MathlibExt.Analysis.ODE.BandBarrier.le_of_band_deriv_neg hT (lt_add_one _) dy _ h₀
  intro t ht hy _
  have zp := hz t ht
  have hD : 1 ≤ p.saturationDenominator (x t) (z t) := by
    unfold saturationDenominator
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg p.μ_pos.le zp) p.τ_pos.le) (hx t ht)]
  have hfood : p.food (x t) (y t) ≤ 1 / (p.e * p.μ) := by
    calc p.food (x t) (y t) ≤ (p.P - p.θ * y t) / p.θ := min_le_right _ _
      _ = p.P / p.θ - y t := by field_simp [p.θ_pos.ne']
      _ ≤ η := by linarith
      _ ≤ _ := min_le_right _ _
  have hgain : p.e * (p.μ * z t * p.food (x t) (y t) / p.saturationDenominator (x t) (z t)) ≤
      z t := by
    rw [← mul_div_assoc, div_le_iff₀ (one_pos.trans_le hD)]
    have hnum := (le_div_iff₀ (mul_pos p.e_pos p.μ_pos)).mp hfood
    calc p.e * (p.μ * z t * p.food (x t) (y t))
          = z t * (p.food (x t) (y t) * (p.e * p.μ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnum.trans hD) zp
  have hG : p.fitness (x t) (y t) (z t) < 0 := by unfold fitness; linarith only [hgain, p.d_pos]
  exact mul_neg_of_pos_of_neg (y₀.1.trans (h₀.trans_lt hy)) hG

private abbrev State := ℝ × ℝ × ℝ

private def regularDomain (p : Parameters) : Set State :=
  {w | 0 < p.capacity w.2.1 ∧ 0 < p.saturationDenominator w.1 w.2.2}

-- Lift the two minima out of the smooth rational expression. This handles the switching
-- surfaces without incorrectly differentiating either minimum there.
private theorem rates_lipschitz (p : Parameters) (v l u : ℝ) :
    LocallyLipschitzOn (p.regularDomain) (p.adaptiveRates v l u) := by
  let lift := fun w : State => (w, p.capacity w.2.1, p.food w.1 w.2.1)
  let f := fun a : State × ℝ × ℝ =>
    let x := a.1.1; let y := a.1.2.1; let z := a.1.2.2; let D := p.saturationDenominator x z
    (x * (p.b * (1 - x / a.2.1) - p.μ * z / D * y),
      y * (p.e * (p.μ * z * a.2.2 / D) - z - p.d),
      v * (u - z) * (z - l) * (p.e * (p.μ * a.2.2 / D ^ 2) - 1))
  have hC : LocallyLipschitz (fun w : State => p.capacity w.2.1) := by
    apply (LocallyLipschitz.const p.K).min
    apply ContDiff.locallyLipschitz (𝕂 := ℝ); fun_prop
  have hQ : LocallyLipschitz (fun w : State => p.food w.1 w.2.1) := by
    apply LocallyLipschitz.min <;> apply ContDiff.locallyLipschitz (𝕂 := ℝ) <;> fun_prop
  have hLift : LocallyLipschitz lift := LocallyLipschitz.id.prodMk (hC.prodMk hQ)
  intro w hw
  have hc := hw.1.ne'
  have hn := hw.2.ne'
  have hf : ContDiffAt ℝ 1 f (lift w) := by
    dsimp [f, lift, saturationDenominator] at *
    fun_prop (disch := first | exact hc | exact hn | exact pow_ne_zero _ hn)
  obtain ⟨A, a, ha, hA⟩ := hf.exists_lipschitzOnWith
  obtain ⟨B, b, hb, hB⟩ := hLift w
  refine ⟨A * B, b ∩ lift ⁻¹' a, mem_nhdsWithin_of_mem_nhds
    (inter_mem hb (hLift.continuous.continuousAt ha)), ?_⟩
  exact hA.comp (hB.mono inter_subset_left) (fun _ h => h.2)

private theorem coordinate_derivatives {p : Parameters} {v l u t : ℝ} {w : ℝ → State}
    (h : HasDerivAt w (p.adaptiveRates v l u (w t)) t) :
    HasDerivAt (fun s => (w s).1) (p.biomassRates (w t).1 (w t).2.1 (w t).2.2).1 t ∧
    HasDerivAt (fun s => (w s).2.1) (p.biomassRates (w t).1 (w t).2.1 (w t).2.2).2 t ∧
    HasDerivAt (fun s => (w s).2.2) (p.effortRate v l u (w t).1 (w t).2.1 (w t).2.2) t := by
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt t h
  have h₁ := hasFDerivAt_fst.comp_hasDerivAt t h
  have hy := hasFDerivAt_fst.comp_hasDerivAt t h₂
  have hz := hasFDerivAt_snd.comp_hasDerivAt t h₂
  exact ⟨h₁, hy, hz⟩

/-- For admissible initial biomasses `0 < x₀ < min(K,P/q)` and `0 < y₀ < P/θ`, effort
`l ≤ z₀ ≤ u` with `l > 0`, and any variance `v`, an adaptive solution exists for all `t ≥ 0`.
It stays in the invariant box, with a uniform positive margin below the singular phosphorus
ceiling. Every classical solution on `[0,T]` with the same initial data agrees with it there.

Sources: Oladepo and Peace (2025), Theorem 4; global continuation derived here from (13). -/
theorem adaptive_global (p : Parameters) {x₀ y₀ z₀ l u : ℝ} (v : ℝ) (hl : 0 < l)
    (hx : x₀ ∈ Ioo 0 (p.capacity 0)) (hy : y₀ ∈ Ioo 0 (p.P / p.θ)) (hz : z₀ ∈ Icc l u) :
    ∃ w : ℝ → ℝ × ℝ × ℝ, w 0 = (x₀, y₀, z₀) ∧ IsForwardSolution (p.adaptiveRates v l u) w ∧
      (∀ t ≥ 0, (w t).1 ∈ Ioo 0 (p.capacity 0) ∧ (w t).2.1 ∈ Ioo 0 (p.P / p.θ) ∧
        (w t).2.2 ∈ Icc l u ∧ 0 < p.phosphorusMargin y₀ ∧
          p.phosphorusMargin y₀ ≤ p.P / p.θ - (w t).2.1) ∧
      ∀ T ≥ 0, ∀ a : ℝ → ℝ × ℝ × ℝ, a 0 = (x₀, y₀, z₀) →
        (∀ s ∈ Icc 0 T, HasDerivAt a (p.adaptiveRates v l u (a s)) s) → EqOn a w (Icc 0 T) := by
  let D := p.regularDomain
  let F := p.adaptiveRates v l u
  let C : Set State := Icc (0, 0, l) (p.capacity 0, p.P / p.θ - p.phosphorusMargin y₀, u)
  have hC : IsCompact C := isCompact_Icc
  have lip := p.rates_lipschitz v l u
  have hD : IsOpen D := by
    change IsOpen ({w : State | 0 < p.capacity w.2.1} ∩
      {w : State | 0 < p.saturationDenominator w.1 w.2.2})
    apply IsOpen.inter <;> apply isOpen_lt continuous_const
    · unfold capacity; fun_prop
    · unfold saturationDenominator; fun_prop
  have margin : 0 < p.phosphorusMargin y₀ :=
    lt_min (sub_pos.mpr hy.2) (one_div_pos.mpr (mul_pos p.e_pos p.μ_pos))
  have CD : C ⊆ D := by
    rintro ⟨x, y, z⟩ hw
    exact ⟨(p.capacity_bounds hw.1.2.1 (hw.2.2.1.trans_lt (sub_lt_self _ margin))).1,
      p.den_pos hw.1.1 (hl.le.trans hw.1.2.2)⟩
  have prior {T : ℝ} (hT : 0 ≤ T) {a : ℝ → State} (ha : a 0 = (x₀, y₀, z₀))
      (da : ∀ s ∈ Icc 0 T, HasDerivAt a (F (a s)) s) :
      ((a T).1 ∈ Ioo 0 (p.capacity 0) ∧ (a T).2.1 ∈ Ioo 0 (p.P / p.θ) ∧
        (a T).2.2 ∈ Icc l u) ∧ p.phosphorusMargin y₀ ≤ p.P / p.θ - (a T).2.1 := by
    have hbox (s : ℝ) (hs : s ∈ Icc 0 T) := p.adaptive_invariant hs.1 hl
      (x := fun t => (a t).1) (y := fun t => (a t).2.1) (z := fun t => (a t).2.2)
      (by simpa [ha] using hx) (by simpa [ha] using hy) (by simpa [ha] using hz)
      (fun r hr => (coordinate_derivatives (da r ⟨hr.1, hr.2.trans hs.2⟩)).1)
      (fun r hr => (coordinate_derivatives (da r ⟨hr.1, hr.2.trans hs.2⟩)).2.1)
      (fun r hr => (coordinate_derivatives (da r ⟨hr.1, hr.2.trans hs.2⟩)).2.2)
    have gap := p.phosphorus_separation hT (y := fun t => (a t).2.1) (by simpa [ha] using hy)
      (fun s hs => (hbox s hs).1.1.le) (fun s hs => hl.le.trans (hbox s hs).2.2.1)
      (fun s hs => (coordinate_derivatives (da s hs)).2.1)
    exact And.intro (hbox T ⟨hT, le_rfl⟩) (show p.phosphorusMargin y₀ ≤ p.P / p.θ - (a T).2.1 by
      simpa [ha] using gap.2)
  have trapped {T : ℝ} (hT : 0 ≤ T) {a : ℝ → State} (ha : a 0 = (x₀, y₀, z₀))
      (da : ∀ s ∈ Icc 0 T, HasDerivAt a (F (a s)) s) : a T ∈ C := by
    obtain ⟨⟨h₁, h₂, h₃⟩, hm⟩ := prior hT ha da
    exact ⟨⟨h₁.1.le, h₂.1.le, h₃.1⟩, h₁.2.le, by linarith only [hm], h₃.2⟩
  have initial : (x₀, y₀, z₀) ∈ D := ⟨(p.capacity_bounds hy.1.le hy.2).1,
    p.den_pos hx.1.le (hl.le.trans hz.1)⟩
  obtain ⟨I, w, w₀, _, hI, connected, dw, leave⟩ :=
    MaximalSolutionWanted.ode_maximal_solution_exit_compact (univ ×ˢ D) (fun q => F q.2) 0
      (x₀, y₀, z₀) (isOpen_univ.prod hD) ⟨trivial, initial⟩
      (lip.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)) (by
        intro q hq
        obtain ⟨L, s, hs, hL⟩ := lip hq.2
        rw [hD.nhdsWithin_eq hq.2] at hs
        exact ⟨L, univ ×ˢ s, prod_mem_nhds univ_mem hs, fun _ _ _ h₁ h₂ =>
          hL.dist_le_mul _ h₁.1.2 _ h₂.1.2⟩)
  have stay {t : ℝ} (ht : t ∈ I) (ht₀ : 0 ≤ t) := trapped ht₀ w₀
    (fun s hs => (dw s (connected 0 hI t ht hs)).2)
  have globalI {T : ℝ} (hT : 0 ≤ T) : T ∈ I := by
    by_contra h
    have before {t : ℝ} (ht : t ∈ I) : t ≤ T := le_of_not_gt (fun h' =>
      h (connected 0 hI t ht ⟨hT, h'.le⟩))
    obtain ⟨⟨a, ha, exit⟩, _⟩ := leave (Icc 0 T ×ˢ C) (isCompact_Icc.prod hC)
      (fun _ hs => ⟨trivial, CD hs.2⟩)
    rcases le_total a 0 with hb | hb
    · exact exit 0 hI hb ⟨⟨le_rfl, hT⟩, stay hI le_rfl⟩
    · exact exit a ha le_rfl ⟨⟨hb, before ha⟩, stay ha hb⟩
  have sol : IsForwardSolution F w := fun t ht => (dw t (globalI ht)).2
  refine ⟨w, w₀, sol, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨h₁, h₂, h₃⟩, hm⟩ := prior ht w₀ (fun s hs => sol s hs.1)
    exact ⟨h₁, h₂, h₃, margin, hm⟩
  · intro T _ a h₀ da
    obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC (lip.mono CD)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => C) (fun _ _ => hL)
      (fun s hs => (da s hs).continuousAt.continuousWithinAt)
      (fun s hs => (da s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs => trapped hs.1 h₀ (fun r hr => da r ⟨hr.1, hr.2.trans hs.2.le⟩))
      (fun s hs => (sol s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (sol s hs.1).hasDerivWithinAt) (fun s hs => stay (globalI hs.1) hs.1)
      (h₀.trans w₀.symm)

/-- For fixed positive effort `z` and initial biomasses `0 < x₀ < min(K,P/q)`, `0 < y₀ < P/θ`,
a biomass solution exists on the entire forward half-line, stays in the open rectangle, and
satisfies the positive uniform phosphorus margin bound. Every classical solution from the same
initial data on a finite `[0,T]`, `T ≥ 0`, is the restriction of this solution.

Sources: Oladepo and Peace (2025), Theorem 1; continuation derived here from System (1). -/
theorem fixed_global (p : Parameters) {x₀ y₀ z : ℝ} (hz : 0 < z)
    (hx : x₀ ∈ Ioo 0 (p.capacity 0)) (hy : y₀ ∈ Ioo 0 (p.P / p.θ)) :
    ∃ w : ℝ → ℝ × ℝ, w 0 = (x₀, y₀) ∧
      IsForwardSolution (fun a : ℝ × ℝ => p.biomassRates a.1 a.2 z) w ∧
      (∀ t ≥ 0, (w t).1 ∈ Ioo 0 (p.capacity 0) ∧ (w t).2 ∈ Ioo 0 (p.P / p.θ) ∧
        0 < p.phosphorusMargin y₀ ∧ p.phosphorusMargin y₀ ≤ p.P / p.θ - (w t).2) ∧
      ∀ T ≥ 0, ∀ a : ℝ → ℝ × ℝ, a 0 = (x₀, y₀) →
        (∀ s ∈ Icc 0 T, HasDerivAt a (p.biomassRates (a s).1 (a s).2 z) s) →
          EqOn a w (Icc 0 T) := by
  obtain ⟨w, w₀, dw, hB, agree⟩ := p.adaptive_global (z₀ := z) (l := z) (u := z) 0 hz hx hy
    ⟨le_rfl, le_rfl⟩
  refine ⟨fun t => ((w t).1, (w t).2.1), by simp [w₀], ?_, ?_, ?_⟩
  · intro t ht
    have he := (hB t ht).2.2.1
    have h := coordinate_derivatives (dw t ht)
    simpa only [le_antisymm he.2 he.1, Prod.mk.eta] using h.1.prodMk h.2.1
  · intro t ht
    obtain ⟨h₁, h₂, _, hm⟩ := hB t ht
    exact ⟨h₁, h₂, hm⟩
  · intro T hT a h₀ da
    let b := fun t => ((a t).1, (a t).2, z)
    have db (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt b (p.adaptiveRates 0 z z (b s)) s := by
      have h := da s hs
      have h₁ := hasFDerivAt_fst.comp_hasDerivAt s h
      have h₂ := hasFDerivAt_snd.comp_hasDerivAt s h
      apply (h₁.prodMk (h₂.prodMk (hasDerivAt_const s z))).congr_deriv
      change (_, _, (0 : ℝ)) = (_, _, p.effortRate 0 z z (a s).1 (a s).2 z)
      simp [effortRate, b]
    have he := agree T hT b (by simp [b, h₀]) db
    intro t ht
    exact congrArg (fun s : State => (s.1, s.2.1)) (he ht)

/-- Suppose effort `z` is fixed and positive and invasion fitness at `(k,0)` is negative,
where `k = min(K,P/q)`. For each `ε > 0`, every admissible initial pair `0 < x₀ < k`,
`0 < y₀ < P/θ` sufficiently close to `(k,0)` has a global forward solution that stays within
`ε` in both coordinates and converges to `(k,0)`. No pre-existing trajectory is assumed.

Sources: Oladepo and Peace (2025), Theorems 1 and 3. -/
theorem grazerFree_attraction_from_initial_data (p : Parameters) {z : ℝ} (hz : 0 < z)
    (hg : p.fitness (p.capacity 0) 0 z < 0) : ∀ ε > 0, ∃ δ > 0, ∀ x₀ y₀ : ℝ,
      x₀ ∈ Ioo 0 (p.capacity 0) → y₀ ∈ Ioo 0 (p.P / p.θ) → |x₀ - p.capacity 0| < δ →
      |y₀| < δ → ∃ w : ℝ → ℝ × ℝ, w 0 = (x₀, y₀) ∧
        IsForwardSolution (fun a : ℝ × ℝ => p.biomassRates a.1 a.2 z) w ∧
        (∀ t ≥ 0, |(w t).1 - p.capacity 0| < ε ∧ |(w t).2| < ε) ∧
        Tendsto (fun t => (w t).1) atTop (𝓝 (p.capacity 0)) ∧
        Tendsto (fun t => (w t).2) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := p.grazerFree_asymptoticallyStable hz hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x₀ y₀ hx hy hxi hyi
  obtain ⟨w, w₀, dw, _, _⟩ := p.fixed_global hz hx hy
  have dx (t : ℝ) (ht : 0 ≤ t) := hasFDerivAt_fst.comp_hasDerivAt t (dw t ht)
  have dy (t : ℝ) (ht : 0 ≤ t) := hasFDerivAt_snd.comp_hasDerivAt t (dw t ht)
  exact ⟨w, w₀, dw, h (fun t => (w t).1) (fun t => (w t).2) dx dy
    (by simpa [w₀] using hxi) (by simpa [w₀] using hyi)⟩

end Parameters
end ProducerGrazer
