/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorField
public import Domains.Biology.Dynamics.ReplicatorStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Kullback–Leibler Lyapunov stability of incentive dynamics

An **incentive** is a map `φ : ℝ^ι → ℝ^ι` on a finite strategy type `ι`. Its **incentive
dynamic** (Harper and Fryer, Section 2, equation (1)) is the autonomous equation

  `x_i' = φ_i(x) - x_i ∑_j φ_j(x)`,

whose right-hand side is `field φ`. Forward solutions are
`MathlibExt.Analysis.ODE.IsForwardSolution (field φ)`: curves with the given derivative at every
`t ≥ 0`. States are compared in the sup norm `‖v‖ = max_i |v_i|`, and the simplex is the set of
`x` with `x_i ≥ 0` for all `i` and `∑_i x_i = 1`.

An interior state `p` of the simplex is an **incentive stable state** (`IsIncentiveStable`) when
`∑_i p_i φ_i(x) / x_i > ∑_i φ_i(x)` for every state `x ≠ p` of the simplex near `p`. The
Kullback–Leibler divergence `D(x) = ∑_i p_i log(p_i / x_i)` is
`MathlibExt.Biology.Dynamics.Replicator.relEntropy p x` at interior states `x`.

## Main definitions

* `field φ`: the vector field `x ↦ (φ_i(x) - x_i ∑_j φ_j(x))_i` of the incentive dynamic.
* `IsIncentiveStable φ p`: `p` is an interior incentive stable state.
* `IsLocalLyapunovFunction φ V p`: `V` vanishes at `p` and is continuous at `p` along the simplex,
  and at every state `x ≠ p` of the simplex near `p` it is differentiable and positive with
  negative orbital derivative `DV(x)[field φ x]`.
* `IsPayoffPositive A φ`: for the linear fitness `f(x) = A x`, at every state `x` of the simplex
  and every `i` with `x_i > 0`, `φ_i(x) / x_i - ∑_j φ_j(x) > 0` exactly when `(A x)_i > x · A x`.

## Main results

* `relEntropy_isLocalLyapunovFunction_iff`: for an interior state `p` of the simplex,
  1. along every forward solution, at every `t ≥ 0` at which all coordinates are positive,
     `d/dt D(x(t)) = -(∑_i p_i φ_i(x(t)) / x_i(t) - ∑_i φ_i(x(t)))`;
  2. `D` is a local Lyapunov function of the incentive dynamic at `p` if and only if `p` is an
     incentive stable state;
  3. if `p` is an incentive stable state and `φ` is continuous at every point of a neighbourhood
     of `p`, every forward solution starting in the simplex near `p` stays near `p` and converges
     to `p`;
  4. if moreover `φ` is continuously differentiable at every point of a neighbourhood of `p`,
     every state of the simplex near `p` is the initial state of a forward solution.
* `isPayoffPositive_replicatorField`: for every payoff matrix `A`, the replicator field
  `Domains.Biology.Dynamics.ReplicatorField.field (fun z => A *ᵥ z)`, with coordinates
  `x_i ((A x)_i - x · A x)`, is a payoff-positive incentive for `A`.

## Implementation notes

How the definitions and the replicator incentive compare with Harper and Fryer's:
* `field φ` is defined for every incentive on all of `ℝ^ι`; Harper and Fryer define the incentive
  dynamic for incentives on the simplex (Section 2, equation (1)).
* `IsIncentiveStable`: Harper and Fryer (Section 2, inequality (2)) ask for the inequality in a
  neighbourhood of the state, writing its right-hand side as `∑_i x_i φ_i(x_i) / x_i`.
* `IsLocalLyapunovFunction`: Harper and Fryer (Section 3.4) take a Lyapunov function to be bounded
  below and above near the state by functions of class `K` of `‖x - p‖`, with negative definite
  time-scale derivative.
* `IsPayoffPositive`: Harper and Fryer (Section 4) first normalize the incentive so that
  `∑_j φ_j = 0` and then ask that `φ_i(x) / x_i > 0` exactly when `f_i(x) > x · f(x)`.
* The replicator incentive (`isPayoffPositive_replicatorField`): Harper and Fryer list it as
  `φ_i(x) = x_i (f_i(x) - f̄(x))` (Section 2, Figure 1) and call linear fitness `f(x) = A x`
  typical (Section 2.1). For `f(x) = A x` that incentive is the replicator field
  `Domains.Biology.Dynamics.ReplicatorField.field (fun z => A *ᵥ z)`, with `f̄(x) = x · A x`.

Clause 2 needs no regularity of `φ`: by clause 1's computation the orbital derivative of `D` at an
interior state `x` is minus the incentive stability gap `∑_i p_i φ_i(x) / x_i - ∑_i φ_i(x)`, and
`D(x) > 0` for every other interior state `x` of the simplex (Gibbs' inequality). For clause 3,
a forward solution with `∑_i x_i(0) = 1` keeps `∑_i x_i(t) = 1` as long as it stays where `φ` is
continuous, since `(∑_i x_i)' = (∑_j φ_j(x)) (1 - ∑_i x_i)` (Grönwall), and then `D` is
nonincreasing along it while it stays near `p`; the stability and attraction arguments are
Lyapunov's direct method on the compact annuli
`{y ∈ Δ | a ≤ ‖y - p‖ ≤ b}`. For clause 4, the incentive is multiplied by a smooth bump equal to
`1` near `p`; the truncated field is `C¹` with compact support, hence globally Lipschitz, so it has
a global solution, and clause 3 for the truncated incentive keeps that solution where the bump
equals `1`.

The source states its Theorem 1 for every time scale `ℝ` and `hℤ`, `0 < h ≤ 1`. Only the
continuous-time statement is formalized; for `h = 1` the page gives a counterexample (the
replicator incentive with fitness `x ↦ (6 x_2, 6 x_1)` and `p = (1/2, 1/2)`), which is not
formalized here. The source's Theorem 2 (asymptotic stability of an interior ESS under
payoff-positive dynamics, which the source gives as a paraphrase of a result of Cressman) is
stated, not proved, in `WantedExt.Biology.Dynamics.IncentiveDynamicsWanted`.

## References

* M. Harper and D. Fryer, *Lyapunov functions for time-scale dynamics on Riemannian geometries of
  the simplex*, Dyn. Games Appl. 5(3) (2015) 318–333; numbering of arXiv:1210.5539v4,
  *Stability of evolutionary dynamics on time scales* (the version read): Section 2, Section 3.4,
  Theorem 1, Section 4 and Lemma 1.
-/

@[expose] public section

open Set Finset Filter Topology Real Matrix
open MathlibExt.Biology.Dynamics.Replicator (relEntropy relEntropy_pos relEntropy_self
  continuousAt_relEntropy)
open MathlibExt.Analysis.ODE (IsForwardSolution)

namespace Domains.Biology.Dynamics.IncentiveDynamics

variable {ι : Type*} [Fintype ι]

/-- **The incentive dynamic.** For an incentive `φ : ℝ^ι → ℝ^ι`, the vector field
`x ↦ (φ_i(x) - x_i ∑_j φ_j(x))_i` on `ℝ^ι`, the right-hand side of the incentive dynamic
`x_i' = φ_i(x) - x_i ∑_j φ_j(x)`.

Source: M. Harper and D. Fryer, Dyn. Games Appl. 5(3) (2015) 318–333, numbering of
arXiv:1210.5539v4 (the version read): Section 2, equation (1). -/
def field (φ : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => φ x i - x i * ∑ j, φ x j

/-- **Incentive stable state.** A state `p` with `p_i > 0` for all `i` and `∑_i p_i = 1` is an
incentive stable state of the incentive `φ` when there is `δ > 0` such that
`∑_i φ_i(x) < ∑_i p_i φ_i(x) / x_i` for every `x ≠ p` with `x_i ≥ 0` for all `i`,
`∑_i x_i = 1` and `‖x - p‖ < δ` (sup norm), with division by `0` read as `0`.

Source: M. Harper and D. Fryer, Dyn. Games Appl. 5(3) (2015) 318–333, numbering of
arXiv:1210.5539v4 (the version read): Section 2, inequality (2). -/
def IsIncentiveStable (φ : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ ∃ δ > 0, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
    x ≠ p → ‖x - p‖ < δ → ∑ i, φ x i < ∑ i, p i * φ x i / x i

/-- **Local Lyapunov function of an incentive dynamic.** A function `V : ℝ^ι → ℝ` is a local
Lyapunov function of the incentive dynamic of `φ` at the state `p` when `V p = 0`, `V` is
continuous at `p` within the simplex (the states `x` with `x_i ≥ 0` for all `i` and
`∑_i x_i = 1`), and there is `δ > 0` such that at every state `x ≠ p` of the simplex with
`‖x - p‖ < δ` (sup norm), `V` is differentiable, `V x > 0`, and the orbital derivative
`DV(x)[field φ x]` is negative.

Source: M. Harper and D. Fryer, Dyn. Games Appl. 5(3) (2015) 318–333, numbering of
arXiv:1210.5539v4 (the version read): Section 3.4. -/
def IsLocalLyapunovFunction (φ : (ι → ℝ) → ι → ℝ) (V : (ι → ℝ) → ℝ) (p : ι → ℝ) : Prop :=
  V p = 0 ∧ ContinuousWithinAt V {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} p ∧
    ∃ δ > 0, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → x ≠ p → ‖x - p‖ < δ →
      DifferentiableAt ℝ V x ∧ 0 < V x ∧ fderiv ℝ V x (field φ x) < 0

/-- **Payoff-positive incentive.** For the payoff matrix `A`, with linear fitness `f(x) = A x`,
the incentive `φ` is payoff positive when at every `x` with `x_i ≥ 0` for all `i` and
`∑_i x_i = 1`, and every `i` with `x_i > 0`, `φ_i(x) / x_i - ∑_j φ_j(x) > 0` holds exactly when
`(A x)_i > x · A x`.

Source: M. Harper and D. Fryer, Dyn. Games Appl. 5(3) (2015) 318–333, numbering of
arXiv:1210.5539v4 (the version read): Section 4. -/
def IsPayoffPositive (A : Matrix ι ι ℝ) (φ : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∀ i, 0 < x i →
    (0 < φ x i / x i - ∑ j, φ x j ↔ x ⬝ᵥ A *ᵥ x < (A *ᵥ x) i)

/-- **The replicator field is a payoff-positive incentive.** For every payoff matrix `A`, the
replicator field `φ = Domains.Biology.Dynamics.ReplicatorField.field (fun z => A *ᵥ z)`, with
coordinates `φ_i(x) = x_i ((A x)_i - x · A x)`, is payoff positive for `A`: at every `x` with
`x_i ≥ 0` for all `i` and `∑_i x_i = 1`, and every `i` with `x_i > 0`,
`φ_i(x) / x_i - ∑_j φ_j(x) > 0` holds exactly when `(A x)_i > x · A x`.

Source: derived here. -/
theorem isPayoffPositive_replicatorField (A : Matrix ι ι ℝ) :
    IsPayoffPositive A (ReplicatorField.field fun z => A *ᵥ z) := by
  intro x _ h1 i hi
  have happly (j : ι) : ReplicatorField.field (fun z => A *ᵥ z) x j =
      x j * ((A *ᵥ x) j - x ⬝ᵥ A *ᵥ x) := rfl
  have hsum : ∑ j, ReplicatorField.field (fun z => A *ᵥ z) x j = 0 := by
    simp only [happly, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    simp [dotProduct]
  rw [hsum, sub_zero, happly, mul_div_cancel_left₀ _ hi.ne', sub_pos]

-- A ball about an interior `p` in which every coordinate is positive (the positive orthant is
-- open).
private theorem exists_pos_radius {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ r > 0, ∀ y : ι → ℝ, ‖y - p‖ < r → ∀ i, 0 < y i := by
  have h : ∀ᶠ y in 𝓝 p, ∀ i, 0 < y i :=
    eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hp i))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨r, hr, fun y hy => hrp (by rwa [dist_eq_norm])⟩

-- For `∑_i p_i = 1` and a curve `x` with derivative `field φ (x t)` at `t` and `x t i ≠ 0` for
-- all `i`, `relEntropy p ∘ x` has derivative `-(∑_i p_i φ_i / x_i - ∑_i φ_i)` at `t`.
private theorem hasDerivAt_relEntropy_comp {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (hp1 : ∑ i, p i = 1) {x : ℝ → ι → ℝ} {t : ℝ} (hx : HasDerivAt x (field φ (x t)) t)
    (hx0 : ∀ i, x t i ≠ 0) :
    HasDerivAt (fun s => relEntropy p (x s))
      (-(∑ i, p i * φ (x t) i / x t i - ∑ i, φ (x t) i)) t := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hasDerivAt_pi.1 hx i).log (hx0 i)).const_sub (log (p i))).const_mul (p i)
  unfold relEntropy
  convert hs using 1
  have hterm : ∀ i, p i * -(field φ (x t) i / x t i) =
      -(p i * φ (x t) i / x t i) + p i * ∑ j, φ (x t) j := fun i => by
    simp only [field]
    rw [sub_div, mul_div_cancel_left₀ _ (hx0 i)]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hp1, one_mul]
  ring

-- The Fréchet derivative of `relEntropy p` at a point with nonzero coordinates.
private theorem hasFDerivAt_relEntropy (p : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, y i ≠ 0) :
    HasFDerivAt (relEntropy p)
      (∑ i, (p i * -(y i)⁻¹) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y := by
  have h : ∀ i ∈ (Finset.univ : Finset ι), HasFDerivAt
      (fun z : ι → ℝ => p i * (log (p i) - log (z i)))
      ((p i * -(y i)⁻¹) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y := fun i _ => by
    have h1 := (((hasFDerivAt_apply i y).log (hy i)).const_sub (log (p i))).const_mul (p i)
    convert h1 using 1
    ext v
    simp
    ring
  unfold relEntropy
  exact HasFDerivAt.fun_sum h

-- For `∑_i p_i = 1`, the orbital derivative of `relEntropy p` along `field φ` at a point with
-- nonzero coordinates is minus the incentive stability gap.
private theorem fderiv_relEntropy_field {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ} (hp1 : ∑ i, p i = 1)
    {y : ι → ℝ} (hy : ∀ i, y i ≠ 0) :
    fderiv ℝ (relEntropy p) y (field φ y) = -(∑ i, p i * φ y i / y i - ∑ i, φ y i) := by
  rw [(hasFDerivAt_relEntropy p hy).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, field]
  have hterm : ∀ i, p i * -(y i)⁻¹ * (φ y i - y i * ∑ j, φ y j) =
      -(p i * φ y i / y i) + p i * ∑ j, φ y j := fun i => by
    rw [show p i * -(y i)⁻¹ * (φ y i - y i * ∑ j, φ y j) =
      -(p i * φ y i / y i) + p i * ((y i)⁻¹ * y i) * ∑ j, φ y j by ring,
      inv_mul_cancel₀ (hy i)]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hp1, one_mul]
  ring

-- Clause 2 of the main theorem: for an interior `p` of the simplex, `relEntropy p` is a local
-- Lyapunov function of the incentive dynamic at `p` if and only if `p` is incentive stable.
private theorem isLocalLyapunovFunction_relEntropy_iff {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    IsLocalLyapunovFunction φ (relEntropy p) p ↔ IsIncentiveStable φ p := by
  obtain ⟨r, hr, hrp⟩ := exists_pos_radius hp
  constructor
  · rintro ⟨-, -, δ, hδ, h⟩
    refine ⟨hp, hp1, min δ r, lt_min hδ hr, fun x hx0 hx1 hne hd => ?_⟩
    have hxpos := hrp x (hd.trans_le (min_le_right _ _))
    have := (h x hx0 hx1 hne (hd.trans_le (min_le_left _ _))).2.2
    rw [fderiv_relEntropy_field hp1 fun i => (hxpos i).ne'] at this
    linarith
  · rintro ⟨-, -, δ, hδ, h⟩
    refine ⟨relEntropy_self p, (continuousAt_relEntropy hp).continuousWithinAt, min δ r,
      lt_min hδ hr, fun x hx0 hx1 hne hd => ?_⟩
    have hxpos := hrp x (hd.trans_le (min_le_right _ _))
    refine ⟨(hasFDerivAt_relEntropy p fun i => (hxpos i).ne').differentiableAt,
      relEntropy_pos hp hp1 hxpos hx1 hne, ?_⟩
    rw [fderiv_relEntropy_field hp1 fun i => (hxpos i).ne']
    have := h x hx0 hx1 hne (hd.trans_le (min_le_left _ _))
    linarith

-- For a forward solution of the incentive dynamic with `∑_i x_i(0) = 1`, if `s ↦ ∑_j φ_j(x(s))`
-- is continuous on `[0, T]`, then `∑_i x_i(s) = 1` for every `s ∈ [0, T]` (Grönwall, from
-- `(∑_i x_i)' = -(∑_j φ_j(x)) (∑_i x_i - 1)`).
private theorem sum_eq_one_of_continuousOn {φ : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ}
    (hx : IsForwardSolution (field φ) x) (h0 : ∑ i, x 0 i = 1) {T : ℝ}
    (hc : ContinuousOn (fun s => ∑ j, φ (x s) j) (Icc 0 T)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∑ i, x s i = 1 := by
  set u : ℝ → ℝ := fun s => ∑ i, x s i - 1 with hu_def
  have hu : ∀ s, 0 ≤ s → HasDerivAt u (-(∑ j, φ (x s) j) * u s) s := fun s hs => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_pi.1 (hx s hs) i
    convert h1.sub_const 1 using 1
    simp only [hu_def, field, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f' := fun s => -(∑ j, φ (x s) j) * u s)
    (fun s hs => (hu s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hu s hs.1).hasDerivWithinAt) (by simp [hu_def, h0]) (fun s hs => by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hK ⟨s, Ico_subset_Icc_self hs, rfl⟩) (norm_nonneg _))
    s hs
  simp only [hu_def] at h
  linarith

-- The incentive stability gap vanishes at an interior state.
private theorem gap_self (φ : (ι → ℝ) → ι → ℝ) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∑ i, p i * φ p i / p i - ∑ i, φ p i = 0 := by
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel_left₀ _ (hp i).ne'

-- For an incentive stable `p` and `φ` continuous near `p`, a radius `R > 0` such that the closed
-- ball of radius `R` about `p` has positive coordinates and continuity of `φ`, and its states of
-- the simplex other than `p` have a positive incentive stability gap.
private theorem exists_good_radius {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ} (h : IsIncentiveStable φ p)
    (hc : ∀ᶠ y in 𝓝 p, ContinuousAt φ y) :
    ∃ R > 0, (∀ y : ι → ℝ, ‖y - p‖ ≤ R → (∀ i, 0 < y i) ∧ ContinuousAt φ y) ∧
      ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → ‖y - p‖ ≤ R →
        0 ≤ ∑ i, p i * φ y i / y i - ∑ i, φ y i ∧
          (y ≠ p → 0 < ∑ i, p i * φ y i / y i - ∑ i, φ y i) := by
  obtain ⟨r, hr, hrp⟩ := exists_pos_radius h.1
  obtain ⟨δ, hδ, hiss⟩ := h.2.2
  obtain ⟨ρ, hρ, hρc⟩ := Metric.eventually_nhds_iff.1 hc
  set R := min (min r δ) ρ / 2 with hR_def
  have hR : 0 < R := by positivity
  have hRlt : R < min (min r δ) ρ := half_lt_self (by positivity)
  have hRr : R < r := hRlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hRδ : R < δ := hRlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hRρ : R < ρ := hRlt.trans_le (min_le_right _ _)
  have hpos : ∀ y : ι → ℝ, y ≠ p → (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → ‖y - p‖ ≤ R →
      0 < ∑ i, p i * φ y i / y i - ∑ i, φ y i := fun y hne h0 h1 hy =>
    sub_pos.2 (hiss y h0 h1 hne (hy.trans_lt hRδ))
  refine ⟨R, hR, fun y hy => ⟨hrp y (hy.trans_lt hRr), hρc ?_⟩, fun y h0 h1 hy => ⟨?_, fun hne =>
    hpos y hne h0 h1 hy⟩⟩
  · rw [dist_eq_norm]
    exact hy.trans_lt hRρ
  · by_cases hyp : y = p
    · rw [hyp, gap_self φ h.1]
    · exact (hpos y hyp h0 h1 hy).le

-- A function continuous at every point of the closed ball of radius `b` about `p`, positive at the
-- states of the simplex in it other than `p`, has a positive lower bound on the states `y` of the
-- simplex with `a ≤ ‖y - p‖ ≤ b`, for `0 < a`.
private theorem exists_pos_le_on_annulus {p : ι → ℝ} {F : (ι → ℝ) → ℝ} {a b : ℝ} (ha : 0 < a)
    (hF : ∀ y : ι → ℝ, ‖y - p‖ ≤ b → ContinuousAt F y)
    (hpos : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → y ≠ p → ‖y - p‖ ≤ b → 0 < F y) :
    ∃ m > 0, ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 → a ≤ ‖y - p‖ → ‖y - p‖ ≤ b →
      m ≤ F y := by
  set K := {y : ι → ℝ | ∀ i, 0 ≤ y i} ∩ ({y | ∑ i, y i = 1} ∩ ({y | a ≤ ‖y - p‖} ∩
    {y | ‖y - p‖ ≤ b}))
  have hKcl : IsClosed K := by
    have h1 : IsClosed {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).inter ((isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)))
  have hKc : IsCompact K := (isCompact_closedBall p b).of_isClosed_subset hKcl fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy.2.2.2
  obtain ⟨m, hm, hmK⟩ := hKc.exists_forall_le' (a := 0)
    (fun y hy => (hF y hy.2.2.2).continuousWithinAt) fun y hy => hpos y hy.1 hy.2.1
      (fun hyp => by
        have h2 : a ≤ ‖y - p‖ := hy.2.2.1
        rw [hyp, sub_self, norm_zero] at h2
        exact absurd h2 (not_le.2 ha)) hy.2.2.2
  exact ⟨m, hm, fun y h0 h1 h2 h3 => hmK y ⟨h0, h1, h2, h3⟩⟩

-- The incentive stability gap is continuous at every state with nonzero coordinates at which
-- `φ` is continuous.
private theorem continuousAt_gap {φ : (ι → ℝ) → ι → ℝ} (p : ι → ℝ) {y : ι → ℝ}
    (hφ : ContinuousAt φ y) (hy : ∀ i, y i ≠ 0) :
    ContinuousAt (fun y => ∑ i, p i * φ y i / y i - ∑ i, φ y i) y := by
  have hφi : ∀ i, ContinuousAt (fun y => φ y i) y := fun i =>
    (continuous_apply i).continuousAt.comp hφ
  have h1 : ContinuousAt (fun y => ∑ i, p i * φ y i / y i) y :=
    tendsto_finsetSum (f := fun i y => p i * φ y i / y i) Finset.univ fun i _ =>
      (continuousAt_const.mul (hφi i)).div (continuous_apply i).continuousAt (hy i)
  have h2 : ContinuousAt (fun y => ∑ i, φ y i) y :=
    tendsto_finsetSum (f := fun i y => φ y i) Finset.univ fun i _ => hφi i
  exact h1.sub h2

-- Decrease of the divergence (for `∑_i p_i = 1`): along a forward solution, if on `[t₀, t₁]`
-- (`0 ≤ t₀ ≤ t₁`) all coordinates are positive and the incentive stability gap is at least `c`,
-- then `D(x(t₁)) - D(x(t₀)) ≤ -c (t₁ - t₀)` (mean value inequality with clause 1's derivative).
private theorem relEntropy_comp_sub_le {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (hp1 : ∑ i, p i = 1) {x : ℝ → ι → ℝ} (hx : IsForwardSolution (field φ) x) {t₀ t₁ c : ℝ}
    (ht₀ : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (hpos : ∀ s ∈ Icc t₀ t₁, ∀ i, 0 < x s i)
    (hc : ∀ s ∈ Icc t₀ t₁, c ≤ ∑ i, p i * φ (x s) i / x s i - ∑ i, φ (x s) i) :
    relEntropy p (x t₁) - relEntropy p (x t₀) ≤ -c * (t₁ - t₀) := by
  have hd (s : ℝ) (hs : s ∈ Icc t₀ t₁) := hasDerivAt_relEntropy_comp hp1
    (hx s (ht₀.trans hs.1)) fun i => (hpos s hs i).ne'
  refine (convex_Icc t₀ t₁).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_) t₀ ⟨le_rfl, h01⟩ t₁ ⟨h01, le_rfl⟩ h01
  rw [(hd s (interior_subset hs)).deriv]
  linarith [hc s (interior_subset hs)]

-- `s ↦ ∑_j φ_j(x(s))` is continuous on `[0, T]` when `x` is a forward solution that stays, on
-- `[0, T]`, where `φ` is continuous.
private theorem continuousOn_sum_comp {φ : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ}
    (hx : IsForwardSolution (field φ) x) {T : ℝ}
    (hφ : ∀ s ∈ Icc 0 T, ContinuousAt φ (x s)) :
    ContinuousOn (fun s => ∑ j, φ (x s) j) (Icc 0 T) := fun s hs =>
  ((continuous_finsetSum _ fun j _ => continuous_apply j).continuousAt.comp
    ((hφ s hs).comp (hx s hs.1).continuousAt)).continuousWithinAt

-- Lyapunov stability of an incentive stable state, for `φ` continuous near it.
private theorem lyapunovStable {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ} (h : IsIncentiveStable φ p)
    (hc : ∀ᶠ y in 𝓝 p, ContinuousAt φ y) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x → (∀ i, 0 ≤ x 0 i) →
      ∑ i, x 0 i = 1 → ‖x 0 - p‖ < δ → ∀ t, 0 ≤ t → ‖x t - p‖ < ε := by
  intro ε hε
  obtain ⟨R, hR, hball, hgap⟩ := exists_good_radius h hc
  set e := min ε R with he_def
  have he : 0 < e := lt_min hε hR
  have heR : e ≤ R := min_le_right _ _
  obtain ⟨m, hm, hmV⟩ := exists_pos_le_on_annulus he (b := e) (F := relEntropy p)
    (fun y hy => (MathlibExt.Biology.Dynamics.Replicator.continuousOn_relEntropy p).continuousAt
      (IsOpen.mem_nhds (by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i)
          continuous_const) fun i => ((hball y (hy.trans heR)).1 i).ne'))
    fun y _ h1 hne hy => relEntropy_pos h.1 h.2.1 (hball y (hy.trans heR)).1 h1 hne
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.1 (continuousAt_relEntropy h.1) m hm
  refine ⟨min δ e, lt_min hδ he, fun x hx hx0 hx1 hd t ht => ?_⟩
  by_contra! hge
  have hcont : ContinuousOn (fun s => ‖x s - p‖) (Icc 0 t) := fun s hs =>
    ((hx s hs.1).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  obtain ⟨s, hs, hse, hbefore⟩ := hcont.exists_first_eq ht (hd.trans_le (min_le_right _ _))
    ((min_le_left _ _).trans hge)
  have hin : ∀ u ∈ Icc 0 s, ‖x u - p‖ ≤ R := fun u hu => by
    rcases hu.2.lt_or_eq with hlt | rfl
    · exact (hbefore u ⟨hu.1, hlt⟩).le.trans heR
    · exact hse.le.trans heR
  have hpos : ∀ u ∈ Icc 0 s, ∀ i, 0 < x u i := fun u hu => (hball _ (hin u hu)).1
  have hsum : ∀ u ∈ Icc 0 s, ∑ i, x u i = 1 := fun u hu =>
    sum_eq_one_of_continuousOn hx hx1
      (continuousOn_sum_comp hx fun v hv => (hball _ (hin v hv)).2) hu
  have hdec := relEntropy_comp_sub_le h.2.1 hx le_rfl hs.1 hpos (c := 0) fun u hu =>
    (hgap (x u) (fun i => (hpos u hu i).le) (hsum u hu) (hin u hu)).1
  have hV0 : relEntropy p (x 0) < m := by
    have := hδV (x := x 0) (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
    rw [relEntropy_self, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hsmem : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
  have h1 := hmV (x s) (fun i => (hpos s hsmem i).le) (hsum s hsmem) hse.ge hse.le
  linarith

-- Local attraction of an incentive stable state, for `φ` continuous near it.
private theorem tendsto_of_isIncentiveStable {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (h : IsIncentiveStable φ p) (hc : ∀ᶠ y in 𝓝 p, ContinuousAt φ y) :
    ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x → (∀ i, 0 ≤ x 0 i) →
      ∑ i, x 0 i = 1 → ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p) := by
  obtain ⟨R, hR, hball, hgap⟩ := exists_good_radius h hc
  obtain ⟨δ, hδ, hstab⟩ := lyapunovStable h hc (R / 2) (half_pos hR)
  refine ⟨δ, hδ, fun x hx hx0 hx1 hd => ?_⟩
  have hinR : ∀ s, 0 ≤ s → ‖x s - p‖ ≤ R := fun s hs =>
    (hstab x hx hx0 hx1 hd s hs).le.trans (half_le_self hR.le)
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs => (hball _ (hinR s hs)).1
  have hsum : ∀ s, 0 ≤ s → ∑ i, x s i = 1 := fun s hs =>
    sum_eq_one_of_continuousOn hx hx1
      (continuousOn_sum_comp hx fun v hv => (hball _ (hinR v hv.1)).2) ⟨hs, le_rfl⟩
  have hDc : ∀ y : ι → ℝ, ‖y - p‖ ≤ R → ContinuousAt (relEntropy p) y := fun y hy =>
    (MathlibExt.Biology.Dynamics.Replicator.continuousOn_relEntropy p).continuousAt
      (IsOpen.mem_nhds (by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i)
          continuous_const) fun i => ((hball y hy).1 i).ne')
  rw [Metric.tendsto_atTop]
  intro η hη
  set η' := min η R
  have hη' : 0 < η' := lt_min hη hR
  obtain ⟨m, hm, hmV⟩ := exists_pos_le_on_annulus hη' (b := R) (F := relEntropy p) hDc
    fun y _ h1 hne hy => relEntropy_pos h.1 h.2.1 (hball y hy).1 h1 hne
  obtain ⟨ρ, hρ, hρV⟩ := Metric.continuousAt_iff.1 (continuousAt_relEntropy h.1) m hm
  set ρ' := min ρ η'
  have hρ' : 0 < ρ' := lt_min hρ hη'
  obtain ⟨c, hc0, hcg⟩ := exists_pos_le_on_annulus hρ' (b := R)
    (F := fun y => ∑ i, p i * φ y i / y i - ∑ i, φ y i)
    (fun y hy => continuousAt_gap p (hball y hy).2 fun i => ((hball y hy).1 i).ne')
    fun y h0 h1 hne hy => (hgap y h0 h1 hy).2 hne
  have hclaim : ∃ T, 0 ≤ T ∧ relEntropy p (x T) < m := by
    by_contra! hno
    have hfar : ∀ s, 0 ≤ s → ρ' ≤ ‖x s - p‖ := fun s hs => by
      by_contra! hlt
      have := hρV (x := x s) (by rw [dist_eq_norm]; exact hlt.trans_le (min_le_left _ _))
      rw [relEntropy_self, Real.dist_eq, sub_zero] at this
      linarith [hno s hs, le_abs_self (relEntropy p (x s))]
    set T := relEntropy p (x 0) / c + 1 with hT_def
    have hT : 0 ≤ T := by
      have : 0 ≤ relEntropy p (x 0) / c := div_nonneg (hm.le.trans (hno 0 le_rfl)) hc0.le
      linarith
    have h1 := relEntropy_comp_sub_le h.2.1 hx le_rfl hT (c := c)
      (fun s hs => hpos s hs.1) fun s hs => hcg (x s) (fun i => (hpos s hs.1 i).le)
        (hsum s hs.1) (hfar s hs.1) (hinR s hs.1)
    have hcT : c * T = relEntropy p (x 0) + c := by
      rw [hT_def]
      field_simp
    linarith [hno T hT]
  obtain ⟨T, hT0, hTV⟩ := hclaim
  refine ⟨T, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have hs0 : 0 ≤ s := hT0.trans hs
  have hsT := relEntropy_comp_sub_le h.2.1 hx hT0 hs (c := 0)
    (fun u hu => hpos u (hT0.trans hu.1)) fun u hu =>
      (hgap (x u) (fun i => (hpos u (hT0.trans hu.1) i).le) (hsum u (hT0.trans hu.1))
        (hinR u (hT0.trans hu.1))).1
  by_contra! hge
  have := hmV (x s) (fun i => (hpos s hs0 i).le) (hsum s hs0) ((min_le_left _ _).trans hge)
    (hinR s hs0)
  linarith

-- Forward existence near an incentive stable state, for `φ` continuously differentiable near it:
-- the incentive is cut off by a smooth bump equal to `1` near `p`, the truncated field has a global
-- solution, and Lyapunov stability for the truncated incentive keeps it where the bump is `1`.
private theorem exists_isForwardSolution {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (h : IsIncentiveStable φ p) (hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 φ y) :
    ∃ δ > 0, ∀ x₀ : ι → ℝ, (∀ i, 0 ≤ x₀ i) → ∑ i, x₀ i = 1 → ‖x₀ - p‖ < δ →
      ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsForwardSolution (field φ) x := by
  obtain ⟨r, hr, hrd⟩ := Metric.eventually_nhds_iff.1 hd
  let ψ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ' : (ι → ℝ) → ι → ℝ := fun y => ψ y • φ y
  have hφ'eq : ∀ y : ι → ℝ, ‖y - p‖ ≤ r / 4 → φ' y = φ y := fun y hy => by
    have : ψ y = 1 := ψ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_eq_norm])
    simp only [φ', this, one_smul]
  have hfield : field φ' = (⇑ψ) • field φ := by
    funext y i
    change ψ y * φ y i - y i * ∑ j, ψ y * φ y j = ψ y * (φ y i - y i * ∑ j, φ y j)
    rw [← Finset.mul_sum]
    ring
  have hcd : ContDiff ℝ 1 (field φ') := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : dist y p < r
    · have hφy := hrd hy
      have hφi : ∀ j, ContDiffAt ℝ 1 (fun y => φ y j) y := fun j => contDiffAt_pi.1 hφy j
      have hf : ContDiffAt ℝ 1 (field φ) y := by
        refine contDiffAt_pi.2 fun i => ?_
        have hsum : ContDiffAt ℝ 1 (fun y => ∑ j, φ y j) y := by
          simpa using ContDiffAt.sum (s := Finset.univ) fun j _ => hφi j
        exact (hφi i).sub ((contDiffAt_pi.1 contDiffAt_id i).mul hsum)
      rw [hfield]
      exact ψ.contDiff.contDiffAt.smul hf
    · have hyt : y ∉ tsupport ψ := by
        rw [ψ.tsupport_eq, Metric.mem_closedBall]
        push Not at hy ⊢
        exact (half_lt_self hr).trans_le hy
      have hev : field φ' =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hyt] with z hz
        rw [hfield]
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcs : HasCompactSupport (field φ') := by
    rw [hfield]
    exact ψ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hcd one_ne_zero
  have h' : IsIncentiveStable φ' p := by
    obtain ⟨δ₀, hδ₀, hiss⟩ := h.2.2
    refine ⟨h.1, h.2.1, min δ₀ (r / 4), by positivity, fun x h0 h1 hne hx => ?_⟩
    rw [hφ'eq x (hx.le.trans (min_le_right _ _))]
    exact hiss x h0 h1 hne (hx.trans_le (min_le_left _ _))
  have hc' : ∀ᶠ y in 𝓝 p, ContinuousAt φ' y := by
    filter_upwards [hd] with y hy
    exact ψ.continuous.continuousAt.smul hy.continuousAt
  obtain ⟨δ, hδ, hstab⟩ := lyapunovStable h' hc' (r / 4) (by positivity)
  refine ⟨δ, hδ, fun x₀ h0 h1 hx₀ => ?_⟩
  obtain ⟨x, ⟨hx0, hx⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => field φ') 0 x₀ C (hcd.continuous.comp continuous_snd) fun _ => hC
  have hsol : IsForwardSolution (field φ') x := fun t _ => hx t
  refine ⟨x, hx0, fun t ht => ?_⟩
  have hnear := hstab x hsol (by rw [hx0]; exact h0) (by rw [hx0]; exact h1)
    (by rw [hx0]; exact hx₀) t ht
  have heq : field φ' (x t) = field φ (x t) := by
    unfold field
    rw [hφ'eq (x t) hnear.le]
  rw [← heq]
  exact hx t

/-- **KL divergence as a Lyapunov function of an incentive dynamic.** Let `φ : ℝ^ι → ℝ^ι` be an
incentive and `p` a state with `p_i > 0` for all `i` and `∑_i p_i = 1`; write
`D(x) = relEntropy p x = ∑_i p_i (log p_i - log x_i)`, which is
`∑_i p_i log(p_i / x_i)` at states with positive coordinates. Distances are in the sup norm.
1. Along every forward solution `x` of `x' = field φ x`, at every `t ≥ 0` with `x_i(t) > 0` for
   all `i`, `D ∘ x` has derivative `-(∑_i p_i φ_i(x(t)) / x_i(t) - ∑_i φ_i(x(t)))`.
2. `D` is a local Lyapunov function of the incentive dynamic at `p` if and only if `p` is an
   incentive stable state of `φ`.
3. If `p` is an incentive stable state and `φ` is continuous at every point of a neighbourhood of
   `p`, then for every `ε > 0` there is `δ > 0` such that every forward solution starting at a
   state of the simplex within `δ` of `p` stays within `ε` of `p` at every `t ≥ 0`, and there is
   `δ > 0` such that every forward solution starting at a state of the simplex within `δ` of `p`
   converges to `p`.
4. If `p` is an incentive stable state and `φ` is continuously differentiable at every point of a
   neighbourhood of `p`, there is `δ > 0` such that every state of the simplex within `δ` of `p` is
   the initial state of a forward solution.

Harper and Fryer state Theorem 1 for every time scale `ℝ` and `hℤ`, `0 < h ≤ 1`, without a
regularity hypothesis on the incentive.

Source: M. Harper and D. Fryer, Dyn. Games Appl. 5(3) (2015) 318–333, numbering of
arXiv:1210.5539v4 (the version read): Theorem 1 for the time scale `ℝ`, Section 3.4, and
Lemma 1 with its equality for the time scale `ℝ`. -/
theorem relEntropy_isLocalLyapunovFunction_iff {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x → ∀ t, 0 ≤ t → (∀ i, 0 < x t i) →
      HasDerivAt (fun s => relEntropy p (x s))
        (-(∑ i, p i * φ (x t) i / x t i - ∑ i, φ (x t) i)) t) ∧
    (IsLocalLyapunovFunction φ (relEntropy p) p ↔ IsIncentiveStable φ p) ∧
    (IsIncentiveStable φ p → (∀ᶠ y in 𝓝 p, ContinuousAt φ y) →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x →
        (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → ‖x 0 - p‖ < δ → ∀ t, 0 ≤ t → ‖x t - p‖ < ε) ∧
      ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x → (∀ i, 0 ≤ x 0 i) →
        ∑ i, x 0 i = 1 → ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p)) ∧
    (IsIncentiveStable φ p → (∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 φ y) →
      ∃ δ > 0, ∀ x₀ : ι → ℝ, (∀ i, 0 ≤ x₀ i) → ∑ i, x₀ i = 1 → ‖x₀ - p‖ < δ →
        ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsForwardSolution (field φ) x) :=
  ⟨fun _ hx t ht hpos => hasDerivAt_relEntropy_comp hp1 (hx t ht) fun i => (hpos i).ne',
    isLocalLyapunovFunction_relEntropy_iff hp hp1,
    fun h hc => ⟨lyapunovStable h hc, tendsto_of_isIncentiveStable h hc⟩,
    fun h hd => exists_isForwardSolution h hd⟩

end Domains.Biology.Dynamics.IncentiveDynamics
