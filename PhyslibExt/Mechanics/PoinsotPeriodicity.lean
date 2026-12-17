/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.PoinsotRegular
public import PhyslibExt.Mechanics.PoinsotOrbits
public import PhyslibExt.Mechanics.PoinsotSeparatrix
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodicity of the regular Poinsot orbits

## i. Overview

The angular parametrization of a regular component need not run at the Euler speed.
Integrating the reciprocal axial magnitude and inverting this strictly increasing
clock gives a global angle. A nonzero signed constant sets the direction and time scale.
The angle covers the real line, so one full turn gives a return. Uniqueness then turns
that return into a period and identifies every other solution through the same point.

## ii. Key results

`Mechanics.Poinsot.regular_orbits` proves existence, image equality and periodicity.
`WantedExt.Physics.torqueFree_polhode` combines the critical and regular levels with
the energy identities, conservation laws and classification of the regions.

## iii. References

The derivation uses the Euler field and the angular parametrization `regularLoop`.
The full statement below retains the original references for Poinsot's construction.
-/

@[expose] public section

open scoped Matrix Topology

namespace Mechanics.Poinsot

open Set Filter Metric

-- A uniform upper bound on the speed makes both tails of the clock unbounded.
private lemma clock {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hc : Continuous f)
    (hp : ∀ x, 0 < f x) (hb : ∀ x, f x ≤ r) (u k : ℝ) (hk : k ≠ 0) :
    ∃ θ : ℝ → ℝ, θ 0 = u ∧ Function.Surjective θ ∧
      ∀ t, HasDerivAt θ (k * f (θ t)) t := by
  let F (x : ℝ) := ∫ y in u..x, (f y)⁻¹
  have ci : Continuous (fun y => (f y)⁻¹) := hc.inv₀ (fun y => (hp y).ne')
  have diff (x : ℝ) : HasDerivAt F (f x)⁻¹ x :=
    intervalIntegral.integral_hasDerivAt_right (ci.intervalIntegrable _ _)
      (ci.stronglyMeasurableAtFilter _ _) ci.continuousAt
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (diff x).continuousAt
  have mono : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(diff x).deriv]
    exact inv_pos.mpr (hp x)
  have bound (x y : ℝ) (h : x < y) : y - x ≤ (F y - F x) * r := by
    obtain ⟨z, _, eq⟩ := exists_hasDerivAt_eq_slope F (fun v => (f v)⁻¹) h
      cont.continuousOn (fun v _ => diff v)
    have h₁ := (one_div_le_one_div_of_le (hp z) (hb z))
    rw [one_div, one_div, eq] at h₁
    have h₂ := (div_le_div_iff₀ hr (sub_pos.mpr h)).mp
      (show 1 / r ≤ (F y - F x) / (y - x) by rwa [one_div])
    simpa only [one_mul] using h₂
  have onto : Function.Surjective F := by
    intro y
    let w := (|y - F u| + 1) * r
    have hw : 0 < w := by unfold w; positivity
    have lo : F (u - w) ≤ y := by
      apply le_of_mul_le_mul_right _ hr
      have e := bound (u - w) u (sub_lt_self _ hw)
      unfold w at e ⊢
      linarith only [e, hr, mul_le_mul_of_nonneg_right (neg_le_abs (y - F u)) hr.le]
    have hi : y ≤ F (u + w) := by
      apply le_of_mul_le_mul_right _ hr
      have e := bound u (u + w) (lt_add_of_pos_right _ hw)
      unfold w at e ⊢
      linarith only [e, hr, mul_le_mul_of_nonneg_right (le_abs_self (y - F u)) hr.le]
    exact intermediate_value_univ _ _ cont (show y ∈ Icc _ _ from ⟨lo, hi⟩)
  let e : ℝ ≃o ℝ := mono.orderIsoOfSurjective F onto
  have inv (x : ℝ) : HasDerivAt e.symm (f (e.symm x)) x := by
    have d := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (diff (e.symm x)) (inv_ne_zero (hp _).ne') (Eventually.of_forall e.apply_symm_apply)
    simpa only [inv_inv] using d
  refine ⟨fun t => e.symm (k * t), ?_, ?_, ?_⟩
  · have eu : e u = 0 := intervalIntegral.integral_same
    change e.symm (k * 0) = u
    rw [mul_zero, ← eu, e.symm_apply_apply]
  · intro x
    exact ⟨e x / k, by simp only [mul_div_cancel₀ _ hk, e.symm_apply_apply]⟩
  · intro t
    exact ((inv (k * t)).comp t ((hasDerivAt_id' t).const_mul k)).congr_deriv (by ring)

private lemma unique {J : Fin 3 → ℝ} {f g : ℝ → Fin 3 → ℝ}
    (hf : IsIntegralCurve f (fun _ => momentumField J))
    (hg : IsIntegralCurve g (fun _ => momentumField J)) (heq : f 0 = g 0) : f = g := by
  have smooth : ContDiff ℝ 1 (momentumField J) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ 1 (fun L : Fin 3 → ℝ => L 1 * (L 2 / J 2) - L 2 * (L 1 / J 1))
      fun_prop
    · change ContDiff ℝ 1 (fun L : Fin 3 → ℝ => L 2 * (L 0 / J 0) - L 0 * (L 2 / J 2))
      fun_prop
    · change ContDiff ℝ 1 (fun L : Fin 3 → ℝ => L 0 * (L 1 / J 1) - L 1 * (L 0 / J 0))
      fun_prop
  funext t
  let a := min t 0 - 1
  let b := max t 0 + 1
  have h0 : (0 : ℝ) ∈ Ioo a b := by
    unfold a b
    exact ⟨by linarith [min_le_right t 0], by linarith [le_max_right t 0]⟩
  have ht : t ∈ Ioo a b := by
    unfold a b
    exact ⟨by linarith [min_le_left t 0], by linarith [le_max_left t 0]⟩
  obtain ⟨A, fa⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨B, gb⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let S := closedBall (0 : Fin 3 → ℝ) (max A B)
  obtain ⟨K, lip⟩ := (smooth.contDiffOn (s := S)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => momentumField J) (s := fun _ => S)
    (fun _ _ => lip) h0
    (fun x hx => ⟨hf x, mem_closedBall_zero_iff.mpr
      ((fa x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _))⟩)
    (fun x hx => ⟨hg x, mem_closedBall_zero_iff.mpr
      ((gb x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _))⟩) heq ht

private lemma returnPeriod {J : Fin 3 → ℝ} {γ : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (hγ : IsIntegralCurve γ (fun _ => momentumField J)) (hτ : τ ≠ 0) (e : γ τ = γ 0) :
    ∃ p : ℝ, 0 < p ∧ Function.Periodic γ p := by
  have shift : IsIntegralCurve (fun t => γ (t + τ)) (fun _ => momentumField J) := by
    intro t
    exact ((hγ (t + τ)).scomp t ((hasDerivAt_id' t).add_const τ)).congr_deriv (one_smul _ _)
  have h : Function.Periodic γ τ := congrFun (unique shift hγ (by simpa using e))
  rcases lt_or_gt_of_ne hτ with neg | pos
  · exact ⟨-τ, neg_pos.mpr neg, h.neg⟩
  · exact ⟨τ, pos, h⟩

private noncomputable def height (r p q u : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - ((p * Real.cos u) ^ 2 + (q * Real.sin u) ^ 2))

private lemma heightBounds {r p q : ℝ} (hp : 0 < p) (hpr : p < r) (hq : 0 < q) (hqr : q < r)
    (u : ℝ) : 0 < height r p q u ∧ height r p q u ≤ r := by
  have hr := hp.trans hpr
  refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr ?_), Real.sqrt_le_iff.mpr ⟨hr.le,
    sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))⟩⟩
  have m := max_lt ((sq_lt_sq₀ hp.le hr.le).mpr hpr) ((sq_lt_sq₀ hq.le hr.le).mpr hqr)
  have x := mul_le_mul_of_nonneg_right (le_max_left (p ^ 2) (q ^ 2)) (sq_nonneg (Real.cos u))
  have y := mul_le_mul_of_nonneg_right (le_max_right (p ^ 2) (q ^ 2)) (sq_nonneg (Real.sin u))
  rw [mul_pow, mul_pow]
  apply (add_le_add x y).trans_lt
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  exact m

-- In transverse coordinates the equations are x' = D y z and y' = E x z.
-- Differentiating the signed axial square root gives z' = -(D+E) x y.
private lemma coordinates {p q r D E k : ℝ} {θ : ℝ → ℝ} (s : Fin 2)
    (pk : -(p * k) = D * q) (qk : q * k = E * p)
    (pos : ∀ u, 0 < height r p q u) (t : ℝ)
    (ht : HasDerivAt θ (k * (sign s * height r p q (θ t))) t) :
    let x := fun v => p * Real.cos (θ v)
    let y := fun v => q * Real.sin (θ v)
    let z := fun v => sign s * height r p q (θ v)
    HasDerivAt x (D * y t * z t) t ∧ HasDerivAt y (E * x t * z t) t ∧
      HasDerivAt z (-(D + E) * x t * y t) t := by
  intro x y z
  have dx : HasDerivAt x (D * y t * z t) t := by
    apply (ht.cos.const_mul p).congr_deriv
    change p * (-Real.sin (θ t) * (k * z t)) = D * (q * Real.sin (θ t)) * z t
    linarith only [congrArg (fun a => a * Real.sin (θ t) * z t) pk]
  have dy : HasDerivAt y (E * x t * z t) t := by
    apply (ht.sin.const_mul q).congr_deriv
    change q * (Real.cos (θ t) * (k * z t)) = E * (p * Real.cos (θ t)) * z t
    linarith only [congrArg (fun a => a * Real.cos (θ t) * z t) qk]
  refine ⟨dx, dy, ?_⟩
  have d := ((dx.pow 2).add (dy.pow 2)).const_sub (r ^ 2)
  have hp := pos (θ t)
  have hn : r ^ 2 - (x t ^ 2 + y t ^ 2) ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  apply ((d.sqrt hn).const_mul (sign s)).congr_deriv
  let H := height r p q (θ t)
  have hs : sign s ^ 2 = 1 := by fin_cases s <;> norm_num [sign]
  change sign s * (-((↑(2 : ℕ) : ℝ) * x t ^ (2 - 1) * (D * y t * (sign s * H)) +
    (↑(2 : ℕ) : ℝ) * y t ^ (2 - 1) * (E * x t * (sign s * H))) / (2 * H)) = _
  have hn' : 0 < H := hp
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [← mul_div_assoc, div_eq_iff (by positivity)]
  linarith only [congrArg (fun a => a * ((D + E) * x t * y t * H)) hs]

private lemma runs {a b c r p q : ℝ} {i s : Fin 2} {θ : ℝ → ℝ} {k : ℝ}
    (pos : ∀ u, 0 < height r p q u)
    (pk : -(p * k) = (if i = 0 then 1 / a - 1 / c else 1 / c - 1 / b) * q)
    (qk : q * k = (if i = 0 then 1 / b - 1 / a else 1 / a - 1 / c) * p)
    (hθ : ∀ t, HasDerivAt θ (k * (sign s * height r p q (θ t))) t) :
    IsIntegralCurve (regularLoop r p q i s ∘ θ) (fun _ => momentumField ![a, b, c]) := by
  intro t
  let x := p * Real.cos (θ t)
  let y := q * Real.sin (θ t)
  let z := sign s * height r p q (θ t)
  obtain ⟨dx, dy, dz⟩ := coordinates s pk qk pos t (hθ t)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i
  · change HasDerivAt _ ((1 / a - 1 / c) * y * z) t at dx
    change HasDerivAt _ ((1 / b - 1 / a) * x * z) t at dy
    change HasDerivAt _ (-((1 / a - 1 / c) + (1 / b - 1 / a)) * x * y) t at dz
    fin_cases j
    · apply dz.congr_deriv
      change _ = x * (y / c) - y * (x / b)
      ring
    · apply dx.congr_deriv
      change _ = y * (z / a) - z * (y / c)
      ring
    · apply dy.congr_deriv
      change _ = z * (x / b) - x * (z / a)
      ring
  · change HasDerivAt _ ((1 / c - 1 / b) * y * z) t at dx
    change HasDerivAt _ ((1 / a - 1 / c) * x * z) t at dy
    change HasDerivAt _ (-((1 / c - 1 / b) + (1 / a - 1 / c)) * x * y) t at dz
    fin_cases j
    · apply dx.congr_deriv
      change _ = y * (z / c) - z * (y / b)
      ring
    · apply dy.congr_deriv
      change _ = z * (x / a) - x * (z / c)
      ring
    · apply dz.congr_deriv
      change _ = x * (y / b) - y * (x / a)
      ring

private lemma angularRate {a b c p q : ℝ} {i : Fin 2} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hp : 0 < p) (hq : 0 < q)
    (balance : (if i = 0 then 1 / a - 1 / b else 1 / a - 1 / c) * p ^ 2 =
      (if i = 0 then 1 / a - 1 / c else 1 / b - 1 / c) * q ^ 2) :
    ∃ k : ℝ, k ≠ 0 ∧
      -(p * k) = (if i = 0 then 1 / a - 1 / c else 1 / c - 1 / b) * q ∧
      q * k = (if i = 0 then 1 / b - 1 / a else 1 / a - 1 / c) * p := by
  let E := if i = 0 then 1 / b - 1 / a else 1 / a - 1 / c
  have hn : E ≠ 0 := by
    unfold E
    split
    · exact (sub_neg.mpr (one_div_lt_one_div_of_lt ha hab)).ne
    · exact (sub_pos.mpr (one_div_lt_one_div_of_lt ha (hab.trans hbc))).ne'
  refine ⟨E * p / q, div_ne_zero (mul_ne_zero hn hp.ne') hq.ne', ?_,
    mul_div_cancel₀ _ hq.ne'⟩
  rw [← mul_div_assoc, ← neg_div, div_eq_iff hq.ne']
  unfold E
  split at balance <;> rename_i h <;> simp only [h, ite_true, ite_false] <;>
    linarith only [balance]

/-- For strictly ordered positive moments `a < b < c` and radius `r > 0`, through
every point of a complementary region other than its signed axis equilibrium there
is a global Euler solution covering its entire level component. Every global Euler
solution through this point has the same image and a strictly positive period. -/
theorem regular_orbits {a b c r : ℝ} {i s : Fin 2} {L : Fin 3 → ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (h : L ∈ region ![a, b, c] r i s) (hne : L ≠ axisPoint r i s) :
    let J := ![a, b, c]
    let C := connectedComponentIn (momentumPolhode J r (momentumEnergy J L)) L
    (∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧ IsIntegralCurve γ (fun _ => momentumField J) ∧
      range γ = C) ∧
    ∀ γ : ℝ → Fin 3 → ℝ, γ 0 = L → IsIntegralCurve γ (fun _ => momentumField J) →
      range γ = C ∧ ∃ τ : ℝ, 0 < τ ∧ Function.Periodic γ τ := by
  intro J C
  obtain ⟨_, _, _, _, p, q, hp, hpr, hq, hqr, balance, ran⟩ := regular_geometry ha hab hbc hr h hne
  have hL : L ∈ momentumPolhode J r (momentumEnergy J L) := by
    refine ⟨h.1, ?_⟩
    unfold energyEllipsoid momentumEnergy
    rw [mem_ofPred_eq]
    ring
  have mem : L ∈ range (regularLoop r p q i s) := by rw [ran]; exact mem_connectedComponentIn hL
  obtain ⟨u, hu⟩ := mem
  obtain ⟨k, hk, pk, qk⟩ := angularRate ha hab hbc hp hq balance
  have hs : sign s ≠ 0 := by fin_cases s <;> norm_num [sign]
  have hc : Continuous (height r p q) := by unfold height; fun_prop
  have bounds := heightBounds hp hpr hq hqr
  obtain ⟨θ, h0, onto, deriv⟩ := clock hr hc (fun x => (bounds x).1) (fun x => (bounds x).2)
    u (k * sign s) (mul_ne_zero hk hs)
  let γ := regularLoop r p q i s ∘ θ
  have init : γ 0 = L := by rw [show γ 0 = regularLoop r p q i s (θ 0) from rfl, h0, hu]
  have ode : IsIntegralCurve γ (fun _ => momentumField J) :=
    runs (fun x => (bounds x).1) pk qk (fun t => (deriv t).congr_deriv (mul_assoc _ _ _))
  have image : range γ = C := (onto.range_comp _).trans ran
  refine ⟨⟨γ, init, ode, image⟩, ?_⟩
  intro δ hδ dδ
  have same := unique dδ ode (hδ.trans init.symm)
  rw [same]
  obtain ⟨τ, step⟩ := onto (u + 2 * Real.pi)
  have ne : τ ≠ 0 := by
    intro e
    rw [e, h0] at step
    linarith [Real.pi_pos]
  refine ⟨image, returnPeriod ode ne ?_⟩
  simp only [γ, Function.comp_apply, step, h0, regularLoop, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

end Mechanics.Poinsot

open Time

namespace WantedExt.Physics

open Mechanics.Poinsot

/-- **Poinsot's description of torque-free rigid-body motion.**
Poinsot's description of torque-free motion with `0 < I₁ ≤ I₂ ≤ I₃`: energy and Euclidean
squared momentum are nonnegative and conserved; momentum polhodes are sphere–ellipsoid
intersections, with sharp energy–momentum bounds and endpoint eigenspaces. In the strictly ordered
case the critical level is two great circles, whose angular-velocity preimages are ellipses,
meeting at the intermediate-axis equilibria; each open arc is a heteroclinic orbit joining them.
Their complement has four relatively open connected
regions around the signed minor and major axes. Every non-equilibrium polhode component in these
regions is a circle encircling its axis and the image of a nonconstant global periodic Euler
solution; every global solution through such a point is periodic with that same image.

Conservation is stated on an open preconnected time domain for a center-of-mass-centered
`RigidBodyMotion` with a `C²` orientation. Periodic solutions use real time on all of `ℝ`.
The planar critical sections are great circles in momentum space; the term separatrix ellipses
refers to their preimages in angular-velocity space. Encircling means that each positive ray in
the plane perpendicular to the relevant axis meets the projected component exactly once.

Sources: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Chapter 6, §29,
https://doi.org/10.1007/978-1-4757-2063-1; F. L. Markley and J. L. Crassidis,
*Fundamentals of Spacecraft Attitude Determination and Control*, §3.3.3,
https://doi.org/10.1007/978-1-4939-0802-8. -/
theorem torqueFree_polhode (I₁ I₂ I₃ : ℝ)
    (hI₁ : 0 < I₁) (hI₁₂ : I₁ ≤ I₂) (hI₂₃ : I₂ ≤ I₃) :
    let J : Fin 3 → ℝ := ![I₁, I₂, I₃]
    (∀ ω : Fin 3 → ℝ,
      momentum J ω = ![I₁ * ω 0, I₂ * ω 1, I₃ * ω 2] ∧
      energy J ω = momentumEnergy J (momentum J ω) ∧
      energy J ω = ((momentum J ω) ⬝ᵥ
        ((Matrix.diagonal J)⁻¹ *ᵥ momentum J ω)) / 2 ∧
      0 ≤ energy J ω ∧ 0 ≤ (momentum J ω) ⬝ᵥ momentum J ω ∧
      (momentum J ω) ⬝ᵥ momentum J ω =
        I₁ ^ 2 * ω 0 ^ 2 + I₂ ^ 2 * ω 1 ^ 2 + I₃ ^ 2 * ω 2 ^ 2) ∧
    (∀ (M : RigidBodyMotion 3) (U : Set Time), IsOpen U → IsPreconnected U →
      (∀ i j, ContDiffOn ℝ 2 (fun t => (M.orientation t).1 i j) U) →
      M.centerOfMass = 0 →
      M.inertiaTensorAbout M.centerOfMass = Matrix.diagonal J →
      (∀ t ∈ U, Matrix.diagonal J *ᵥ ∂ₜ M.bodyAngularVelocity t +
        M.bodyAngularVelocity t ⨯₃ momentum J (M.bodyAngularVelocity t) = 0) →
      ∀ s ∈ U, ∀ t ∈ U,
        energy J (M.bodyAngularVelocity s) = energy J (M.bodyAngularVelocity t) ∧
        momentum J (M.bodyAngularVelocity s) ⬝ᵥ momentum J (M.bodyAngularVelocity s) =
          momentum J (M.bodyAngularVelocity t) ⬝ᵥ momentum J (M.bodyAngularVelocity t)) ∧
    (∀ r T : ℝ, 0 < r → 0 < T →
      (poinsotPolhode J r T =
        {ω | I₁ ^ 2 * ω 0 ^ 2 + I₂ ^ 2 * ω 1 ^ 2 + I₃ ^ 2 * ω 2 ^ 2 = r ^ 2 ∧
          I₁ * ω 0 ^ 2 + I₂ * ω 1 ^ 2 + I₃ * ω 2 ^ 2 = 2 * T}) ∧
      (∀ L : Fin 3 → ℝ, momentumEnergy J L =
        (L ⬝ᵥ ((Matrix.diagonal J)⁻¹ *ᵥ L)) / 2) ∧
      (∀ L : Fin 3 → ℝ, L ∈ momentumPolhode J r T ↔
        L ⬝ᵥ L = r ^ 2 ∧ L 0 ^ 2 / I₁ + L 1 ^ 2 / I₂ + L 2 ^ 2 / I₃ = 2 * T) ∧
      ((momentumPolhode J r T).Nonempty ↔
        r ^ 2 / (2 * I₃) ≤ T ∧ T ≤ r ^ 2 / (2 * I₁)) ∧
      (∀ L ∈ momentumPolhode J r T,
        (T = r ^ 2 / (2 * I₃) ↔
          L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal J)) I₃) ∧
        (T = r ^ 2 / (2 * I₁) ↔
          L ∈ Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal J)) I₁))) ∧
    (I₁ < I₂ → I₂ < I₃ → ∀ r : ℝ, 0 < r →
      let critical := r ^ 2 / (2 * I₂)
      let P := momentumPolhode J r critical
      let outside := momentumSphere r \ P
      P = separatrix J r 0 ∪ separatrix J r 1 ∧
      (∀ s : Fin 2, Set.range (separatrixCurve J r s) = separatrix J r s ∧
        Nonempty (Circle ≃ₜ separatrix J r s) ∧
        poinsotPolhode J r critical ∩ (momentum J ⁻¹' separatrix J r s) =
          Set.range (fun θ : ℝ => fun i => separatrixCurve J r s θ i / J i)) ∧
      separatrix J r 0 ∩ separatrix J r 1 = {![0, r, 0], ![0, -r, 0]} ∧
      (∀ L ∈ P, momentumField J L = 0 ↔ L = ![0, r, 0] ∨ L = ![0, -r, 0]) ∧
      (∀ L ∈ P \ {![0, r, 0], ![0, -r, 0]},
        ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧
          IsIntegralCurve γ (fun _ => momentumField J) ∧
          Set.range γ = connectedComponentIn (P \ {![0, r, 0], ![0, -r, 0]}) L ∧
          ((Filter.Tendsto γ Filter.atBot (𝓝 ![0, r, 0]) ∧
            Filter.Tendsto γ Filter.atTop (𝓝 ![0, -r, 0])) ∨
           (Filter.Tendsto γ Filter.atBot (𝓝 ![0, -r, 0]) ∧
            Filter.Tendsto γ Filter.atTop (𝓝 ![0, r, 0])))) ∧
      (∀ a s : Fin 2,
        axisPoint r a s ∈ region J r a s ∧
        momentumField J (axisPoint r a s) = 0 ∧
        IsOpen ((Subtype.val : momentumSphere r → Fin 3 → ℝ) ⁻¹' region J r a s) ∧
        IsConnected (region J r a s) ∧
        ∀ L ∈ region J r a s, connectedComponentIn outside L = region J r a s) ∧
      (⋃ a : Fin 2, ⋃ s : Fin 2, region J r a s) = outside ∧
      (∀ a s a' s' : Fin 2, (a, s) ≠ (a', s') →
        Disjoint (region J r a s) (region J r a' s')) ∧
      (∀ (a s : Fin 2) (L : Fin 3 → ℝ), L ∈ region J r a s →
        L ≠ axisPoint r a s →
        let T := momentumEnergy J L
        let C := connectedComponentIn (momentumPolhode J r T) L
        IsCompact C ∧ C ⊆ region J r a s ∧ Nonempty (Circle ≃ₜ C) ∧
        encircles J r T L a ∧
        (∃ γ : ℝ → Fin 3 → ℝ, γ 0 = L ∧
          IsIntegralCurve γ (fun _ => momentumField J) ∧ Set.range γ = C) ∧
        (∀ γ : ℝ → Fin 3 → ℝ, γ 0 = L →
          IsIntegralCurve γ (fun _ => momentumField J) →
          Set.range γ = C ∧ ∃ p : ℝ, 0 < p ∧ Function.Periodic γ p))) := by
  intro J
  refine ⟨momentum_coordinates hI₁ hI₁₂ hI₂₃, ?_, ?_, ?_⟩
  · intro M U hU conn smooth center inertia euler
    exact momentum_conserved M U hU conn smooth center inertia euler
  · intro r T _ _
    have pos (j : Fin 3) : 0 < J j := by
      fin_cases j
      · exact hI₁
      · exact hI₁.trans_le hI₁₂
      · exact hI₁.trans_le (hI₁₂.trans hI₂₃)
    obtain ⟨preimage, level⟩ := poinsotPolhode_coordinates hI₁ hI₁₂ hI₂₃ r T
    exact ⟨preimage, momentumEnergy_eq pos, level, momentumPolhode_nonempty_iff hI₁ hI₁₂ hI₂₃,
      fun _ hL => momentumPolhode_endpoints hI₁ hI₁₂ hI₂₃ hL⟩
  · intro ab bc r hr critical P outside
    obtain ⟨splitLevel, meet, zeros⟩ := critical_momentumPolhode hI₁ ab bc r
    obtain ⟨regions, cover, disjoint⟩ := complementary_regions hI₁ ab bc hr
    refine ⟨splitLevel, separatrix_geometry hI₁ ab bc hr, meet, zeros,
      separatrix_orbit hI₁ ab bc hr, regions, cover, disjoint, ?_⟩
    intro i s L hL ne T C
    obtain ⟨compact, sub, circle, rays, _⟩ := regular_geometry hI₁ ab bc hr hL ne
    exact ⟨compact, sub, circle, rays, regular_orbits hI₁ ab bc hr hL ne⟩

end WantedExt.Physics
