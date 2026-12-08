/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.PlanarCompetitive
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Compact

/-!
# Fixed points of the collective growth map

Two particle types, red `0` and blue `1`, grow inside a collective according to the competitive
Lotka–Volterra system `Nᵢ' = rᵢ Nᵢ (1 - aᵢ₀ N₀ - aᵢ₁ N₁)`, which is the generalized
Lotka–Volterra field `lvField r M` with `Mᵢⱼ = -rᵢ aᵢⱼ`. A collective founded by `B` particles of
colour `φ`, the fraction of red particles, grows for a time `T`; its colour then is
`G(φ) = growthMap r a φ T B`. For `r₀ > r₁ > 0` and `aᵢⱼ ≥ 0`: `G` fixes `0` and `1`, and has a
fixed point in `(0, 1)` when `0` and `1` are both stable or both unstable; when
`B aᵢⱼ e^{r₀ T}` is small (quasi-exponential growth), every colour in `(0, 1)` increases, so `1`
is stable and `0` is not; and when the two types coexist, `G(φ)` tends to the colour of the
coexistence equilibrium as `T → ∞`. The equilibria of the Lotka–Volterra system and their linear
stability are listed as well (after Doulcier, Lambert, De Monte and Rainey).

## Main definitions

* `IsStableFixedPt g p`: `p` is a fixed point of `g` that attracts a neighbourhood in `[0, 1]`.
* `growthMap r a φ T B`: the colour after a growth phase.

## Main results

* `growthMap_fixedPoints`: well-posedness; the fixed points `0` and `1`, and an interior fixed
  point when `0` and `1` have the same stability; the quasi-exponential regime; the coexistence
  limit, with a fixed point near the coexistence colour for large `T`.
* `competitiveLV_equilibria`: the derivative of the field, its equilibria, and when its Jacobian
  matrix there is Hurwitz.

## Implementation notes

* Undocumented public parts: `interaction r a` (the matrix `-rᵢ aᵢⱼ`), `solution r a y₀` (a
  solution on `[0, ∞)` from `y₀`, chosen when one exists) and `jacobian r a N` (the Jacobian
  matrix of the field at `N`).
* Solutions exist on `[0, ∞)` from nonnegative initial points: the field is polynomial, the
  coordinates stay nonnegative (orthant invariance) and below `Nᵢ(0) e^{rᵢ t}`, so the maximal
  solution leaves no compact set in finite time. A coordinate that starts positive stays positive,
  as `(Nᵢ e^{C t})' ≥ 0` for a large `C`; uniqueness and the continuity of `G` follow from
  Grönwall's inequality.
* The interior fixed point: otherwise `G(φ) - φ` has one sign on `(0, 1)`. If `G(φ) > φ` there,
  every orbit from `(0, 1]` increases to a fixed point, which is `1`, so `1` is stable and `0` is
  not; the reflection `φ ↦ 1 - φ` gives the other sign. The source's proof uses the derivatives of
  `G` at `0` and `1`; this argument uses only continuity.
* Quasi-exponential growth: the ratio `N₀/N₁` has logarithmic derivative
  `(r₀ - r₁) - r₀ (a₀₀ N₀ + a₀₁ N₁) + r₁ (a₁₀ N₀ + a₁₁ N₁) ≥ (r₀ - r₁) - r₀ m (N₀ + N₁)`, which is
  positive while `N₀ + N₁ ≤ B e^{r₀ T}`.
* Coexistence: each coordinate stays below `max (Nᵢ(0), 1/aᵢᵢ)`, is eventually below any level
  above `1/aᵢᵢ`, and hence stays above a positive level, so the orbit stays in a compact subset of
  the open quadrant. There the field is competitive (`∂F₀/∂N₁ ≤ 0` and `∂F₁/∂N₀ ≤ 0`), so the
  orbit converges to a zero of the field
  (`MathlibExt.Analysis.ODE.PlanarCompetitive.exists_tendsto_of_competitive`), which is the
  coexistence equilibrium.

## References

* G. Doulcier, A. Lambert, S. De Monte and P. B. Rainey, *Eco-evolutionary dynamics of nested
  Darwinian populations and the emergence of community-level heredity*, eLife 9 (2020) e53433
  (the version read: PubMed Central PMC7440921): Results, "From particle ecology to collective
  phenotype"; Appendix 2, Equation 1, the definition of the growth function and Propositions 1–3
  with their proofs.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.CollectiveGrowthMap

open Filter Topology Set
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)

-- The interaction matrix `-rᵢ aᵢⱼ` that writes the competitive Lotka–Volterra system with growth
-- rates `r` and competition coefficients `a` as the generalized Lotka–Volterra field `lvField`.
def interaction (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => -(r i * a i j)

variable {r : Fin 2 → ℝ} {a : Matrix (Fin 2) (Fin 2) ℝ}

private lemma field_apply (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ)
    (i : Fin 2) :
    lvField r (interaction r a) y i = r i * y i * (1 - (a i 0 * y 0 + a i 1 * y 1)) := by
  simp only [lvField, interaction, Fin.sum_univ_two]
  ring

private lemma contDiff_field (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ 1 (lvField r (interaction r a)) := by
  have : lvField r (interaction r a) = fun y i => r i * y i * (1 - (a i 0 * y 0 + a i 1 * y 1)) :=
    funext fun y => funext fun i => field_apply r a y i
  rw [this]
  exact contDiff_pi.2 fun i => by fun_prop

private lemma lipschitz_ball (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) :
    ∃ L, LipschitzOnWith L (lvField r (interaction r a)) (Metric.closedBall 0 R) :=
  (contDiff_field r a).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)

/-! ### Solutions -/

section Solutions

-- Nonnegativity and the exponential bound `yᵢ(t) ≤ yᵢ(0) e^{rᵢ t}`, on any time interval
-- containing `0`.
private lemma bounds (hr : ∀ i, 0 < r i) (ha : ∀ i j, 0 ≤ a i j) {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t ∈ I, HasDerivAt x (lvField r (interaction r a) (x t)) t)
    (hx₀ : ∀ i, 0 ≤ x 0 i) :
    ∀ t ∈ I, 0 ≤ t → ∀ i, 0 ≤ x t i ∧ x t i ≤ x 0 i * Real.exp (r i * t) := by
  have hnn := MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    (f := fun _ => lvField r (interaction r a)) hI
    (fun _ _ _ _ _ R => let ⟨L, hL⟩ := lipschitz_ball r a R; ⟨L, fun _ _ => hL⟩)
    (fun _ _ y _ i hyi => by rw [field_apply, hyi]; ring_nf; exact le_rfl)
    (fun t ht => (hx t ht).hasDerivWithinAt) h0 hx₀
  intro t ht ht0 i
  refine ⟨hnn t ht ht0 i, ?_⟩
  have hsub : Icc 0 t ⊆ I := hI.out h0 ht
  have hw : AntitoneOn (fun s => x s i * Real.exp (-r i * s)) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (f' := fun s => lvField r (interaction r a) (x s) i * Real.exp (-r i * s) +
        x s i * (Real.exp (-r i * s) * -r i)) ?_ ?_ ?_
    · intro s hs
      have hd := hasDerivAt_pi.1 (hx s (hsub hs)) i
      exact (hd.continuousAt.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hd := hasDerivAt_pi.1 (hx s (hsub (Ioo_subset_Icc_self hs))) i
      have he : HasDerivAt (fun s => Real.exp (-r i * s)) (Real.exp (-r i * s) * -r i) s := by
        simpa using ((hasDerivAt_id s).const_mul (-r i)).exp
      exact (hd.mul he).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hsI : s ∈ I := hsub (Ioo_subset_Icc_self hs)
      have hy0 := hnn s hsI hs0 0
      have hy1 := hnn s hsI hs0 1
      have hyi := hnn s hsI hs0 i
      rw [field_apply]
      have hE := Real.exp_pos (-r i * s)
      have hsum : 0 ≤ a i 0 * x s 0 + a i 1 * x s 1 :=
        add_nonneg (mul_nonneg (ha i 0) hy0) (mul_nonneg (ha i 1) hy1)
      have : r i * x s i * (1 - (a i 0 * x s 0 + a i 1 * x s 1)) * Real.exp (-r i * s) +
          x s i * (Real.exp (-r i * s) * -r i) =
          -(r i * x s i * (a i 0 * x s 0 + a i 1 * x s 1) * Real.exp (-r i * s)) := by ring
      rw [this, neg_nonpos]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hr i).le hyi) hsum) hE.le
  have h := hw ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have e : x t i = x t i * Real.exp (-r i * t) * Real.exp (r i * t) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

-- A global forward solution from every nonnegative initial point.
private lemma exists_solution (hr : ∀ i, 0 < r i) (ha : ∀ i j, 0 ≤ a i j) {y₀ : Fin 2 → ℝ}
    (hy₀ : ∀ i, 0 ≤ y₀ i) :
    ∃ y : ℝ → Fin 2 → ℝ, y 0 = y₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt y (lvField r (interaction r a) (y t)) t := by
  set F := lvField r (interaction r a) with hFdef
  have hFl : LocallyLipschitz F := (contDiff_field r a).locallyLipschitz
  obtain ⟨I, x, hx₀, -, h0I, hIcc, hx, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      Set.univ (fun p : ℝ × (Fin 2 → ℝ) => F p.2) 0 y₀ isOpen_univ trivial
      ((contDiff_field r a).continuous.comp continuous_snd).continuousOn
      (fun p _ => by
        obtain ⟨L, N, hN, hL⟩ := hFl p.2
        exact ⟨L, univ ×ˢ N, prod_mem_nhds univ_mem hN,
          fun _ u v hu hv => hL.dist_le_mul u hu.1.2 v hv.1.2⟩)
  have hI : I.OrdConnected := ⟨hIcc⟩
  have hxd : ∀ t ∈ I, HasDerivAt x (F (x t)) t := fun t ht => (hx t ht).2
  have hb := bounds hr ha hI h0I hxd (by rw [hx₀]; exact hy₀)
  have hunb : ¬ BddAbove I := by
    rintro ⟨b, hb'⟩
    let v : Fin 2 → ℝ := fun i => y₀ i * Real.exp (r i * b)
    let K : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 b ×ˢ Icc 0 v
    obtain ⟨c, hc, hcExit⟩ := (hexit K (isCompact_Icc.prod isCompact_Icc) (subset_univ _)).1
    let t := max c 0
    have ht : t ∈ I := by
      rcases le_total c 0 with h | h
      · simpa only [t, max_eq_right h] using h0I
      · simpa only [t, max_eq_left h] using hc
    have htb : t ≤ b := hb' ht
    have ht0 : 0 ≤ t := le_max_right _ _
    refine hcExit t ht (le_max_left _ _) ⟨⟨ht0, htb⟩, fun i => ?_, fun i => ?_⟩
    · exact (hb t ht ht0 i).1
    · obtain ⟨-, h2⟩ := hb t ht ht0 i
      rw [hx₀] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htb (hr i).le)) (hy₀ i))
  have hsub : Ici 0 ⊆ I := by
    rw [not_bddAbove_iff] at hunb
    intro t ht
    obtain ⟨s, hs, hts⟩ := hunb t
    exact hIcc 0 h0I s hs ⟨ht, hts.le⟩
  exact ⟨x, hx₀, fun t ht => hxd t (hsub ht)⟩

end Solutions

-- A solution of `y' = lvField r (interaction r a) y` on `[0, ∞)` with `y 0 = y₀`, chosen when one
-- exists, and the constant `y₀` otherwise.
noncomputable def solution (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 2 → ℝ) :
    ℝ → Fin 2 → ℝ :=
  open Classical in
  if h : ∃ y : ℝ → Fin 2 → ℝ, y 0 = y₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt y (lvField r (interaction r a) (y t)) t
  then h.choose else fun _ => y₀

section SolutionFacts

variable (hr : ∀ i, 0 < r i) (ha : ∀ i j, 0 ≤ a i j)
include hr ha

private lemma solution_spec {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 ≤ y₀ i) :
    solution r a y₀ 0 = y₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt (solution r a y₀) (lvField r (interaction r a)
        (solution r a y₀ t)) t := by
  have h := exists_solution hr ha hy₀
  simp only [solution, h, ↓reduceDIte]
  exact h.choose_spec

private lemma solution_bounds {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 ≤ y₀ i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 2) : 0 ≤ solution r a y₀ t i ∧ solution r a y₀ t i ≤ y₀ i * Real.exp (r i * t) := by
  obtain ⟨h0, hd⟩ := solution_spec hr ha hy₀
  have := bounds hr ha ordConnected_Ici self_mem_Ici (fun s hs => hd s hs)
    (by rw [h0]; exact hy₀) t ht ht i
  rwa [h0] at this

private lemma solution_eq_zero {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 ≤ y₀ i) {i : Fin 2}
    (hi : y₀ i = 0) {t : ℝ} (ht : 0 ≤ t) : solution r a y₀ t i = 0 := by
  obtain ⟨h1, h2⟩ := solution_bounds hr ha hy₀ ht i
  rw [hi, zero_mul] at h2
  exact le_antisymm h2 h1

private lemma solution_pos {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 ≤ y₀ i) {i : Fin 2}
    (hi : 0 < y₀ i) {t : ℝ} (ht : 0 ≤ t) : 0 < solution r a y₀ t i := by
  obtain ⟨h0, hd⟩ := solution_spec hr ha hy₀
  set y := solution r a y₀ with hy
  set R : ℝ := y₀ 0 * Real.exp (r 0 * t) + y₀ 1 * Real.exp (r 1 * t) with hR
  have hyR : ∀ s ∈ Icc 0 t, ∀ j, 0 ≤ y s j ∧ y s j ≤ R := by
    intro s hs j
    obtain ⟨h1, h2⟩ := solution_bounds hr ha hy₀ hs.1 j
    refine ⟨h1, h2.trans ?_⟩
    have e0 : y₀ 0 * Real.exp (r 0 * s) ≤ y₀ 0 * Real.exp (r 0 * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (hr 0).le))
        (hy₀ 0)
    have e1 : y₀ 1 * Real.exp (r 1 * s) ≤ y₀ 1 * Real.exp (r 1 * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (hr 1).le))
        (hy₀ 1)
    have p0 := mul_nonneg (hy₀ 0) (Real.exp_pos (r 0 * t)).le
    have p1 := mul_nonneg (hy₀ 1) (Real.exp_pos (r 1 * t)).le
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at e0 ⊢; linarith
    · simp only [Fin.mk_one, Fin.isValue] at e1 ⊢; linarith
  set C : ℝ := r i * ((a i 0 + a i 1) * R) with hC
  have hw : MonotoneOn (fun s => y s i * Real.exp (C * s)) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (f' := fun s => lvField r (interaction r a) (y s) i * Real.exp (C * s) +
        y s i * (Real.exp (C * s) * C)) ?_ ?_ ?_
    · intro s hs
      exact ((hasDerivAt_pi.1 (hd s hs.1) i).continuousAt.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have he : HasDerivAt (fun s => Real.exp (C * s)) (Real.exp (C * s) * C) s := by
        simpa using ((hasDerivAt_id s).const_mul C).exp
      exact ((hasDerivAt_pi.1 (hd s hs.1.le) i).mul he).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
      obtain ⟨hy0, hy0R⟩ := hyR s hsI 0
      obtain ⟨hy1, hy1R⟩ := hyR s hsI 1
      obtain ⟨hyi, -⟩ := hyR s hsI i
      rw [field_apply]
      have hE := Real.exp_pos (C * s)
      have key : 0 ≤ r i * (1 - (a i 0 * y s 0 + a i 1 * y s 1)) + C := by
        rw [hC]
        have h1 : a i 0 * y s 0 ≤ a i 0 * R := mul_le_mul_of_nonneg_left hy0R (ha i 0)
        have h2 : a i 1 * y s 1 ≤ a i 1 * R := mul_le_mul_of_nonneg_left hy1R (ha i 1)
        have : r i * (1 - (a i 0 * y s 0 + a i 1 * y s 1)) + r i * ((a i 0 + a i 1) * R) =
            r i * (1 + ((a i 0 * R - a i 0 * y s 0) + (a i 1 * R - a i 1 * y s 1))) := by ring
        rw [this]
        exact mul_nonneg (hr i).le (by linarith)
      have : r i * y s i * (1 - (a i 0 * y s 0 + a i 1 * y s 1)) * Real.exp (C * s) +
          y s i * (Real.exp (C * s) * C) =
          y s i * (r i * (1 - (a i 0 * y s 0 + a i 1 * y s 1)) + C) * Real.exp (C * s) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hyi key) hE.le
  have h := hw ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  rw [h0] at h
  have hpos : 0 < y t i * Real.exp (C * t) := lt_of_lt_of_le hi h
  exact pos_of_mul_pos_left hpos (Real.exp_pos _).le

omit hr ha in
-- Two solutions that stay in a ball where the field is `L`-Lipschitz separate at most like
-- `e^{L t}` (Grönwall).
private lemma dist_solution_le {y z : ℝ → Fin 2 → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (lvField r (interaction r a) (y t)) t)
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (lvField r (interaction r a) (z t)) t) {T R : ℝ}
    (hT : 0 ≤ T) (hyR : ∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall 0 R)
    (hzR : ∀ t ∈ Icc 0 T, z t ∈ Metric.closedBall 0 R) {L : NNReal}
    (hL : LipschitzOnWith L (lvField r (interaction r a)) (Metric.closedBall 0 R)) :
    dist (y T) (z T) ≤ dist (y 0) (z 0) * Real.exp (L * T) := by
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => lvField r (interaction r a))
    (s := fun _ => Metric.closedBall 0 R) (K := L) (a := 0) (b := T) (δ := dist (y 0) (z 0))
    (fun _ _ => hL) (fun t ht => (hy t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hy t ht.1).hasDerivWithinAt) (fun t ht => hyR t (Ico_subset_Icc_self ht))
    (fun t ht => (hz t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hz t ht.1).hasDerivWithinAt) (fun t ht => hzR t (Ico_subset_Icc_self ht))
    le_rfl T ⟨hT, le_rfl⟩
  simpa using this

-- Any solution of the initial-value problem agrees with `solution` on `[0, ∞)`.
private lemma solution_unique {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 ≤ y₀ i) {z : ℝ → Fin 2 → ℝ}
    (hz0 : z 0 = y₀) (hz : ∀ t, 0 ≤ t → HasDerivAt z (lvField r (interaction r a) (z t)) t)
    {t : ℝ} (ht : 0 ≤ t) : z t = solution r a y₀ t := by
  obtain ⟨h0, hd⟩ := solution_spec hr ha hy₀
  have hcz : ContinuousOn z (Icc 0 t) := fun s hs => (hz s hs.1).continuousAt.continuousWithinAt
  have hcy : ContinuousOn (solution r a y₀) (Icc 0 t) :=
    fun s hs => (hd s hs.1).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcz
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcy
  obtain ⟨L, hL⟩ := lipschitz_ball r a (max R₁ R₂)
  have h := dist_solution_le hz hd ht
    (fun s hs => mem_closedBall_zero_iff.2 ((hR₁ s hs).trans (le_max_left _ _)))
    (fun s hs => mem_closedBall_zero_iff.2 ((hR₂ s hs).trans (le_max_right _ _))) hL
  rw [hz0, h0, dist_self, zero_mul] at h
  exact dist_le_zero.1 h

end SolutionFacts

/-- **Stable fixed point of a map of the colours.** For a map `g : ℝ → ℝ` and a point `p`,
`IsStableFixedPt g p` holds when `g p = p` and there is `ε > 0` such that, for every `φ ∈ [0, 1]`
with `|φ - p| < ε`, the iterates `gⁿ(φ)` tend to `p` as `n → ∞`. A fixed point that is not stable
is unstable.

Source: introduced here, for the stability of the fixed points of the growth function in
G. Doulcier, A. Lambert, S. De Monte and P. B. Rainey, *Eco-evolutionary dynamics of nested
Darwinian populations and the emergence of community-level heredity*, eLife 9 (2020) e53433 (the
version read: PubMed Central PMC7440921), Results, "From particle ecology to collective
phenotype", where "such a fixed point is stable if the colours of collectives starting in its
neighbourhood all converge to it, and unstable otherwise", which is stated there for the growth
function on the colours in `[0, 1]`. -/
def IsStableFixedPt (g : ℝ → ℝ) (p : ℝ) : Prop :=
  g p = p ∧ ∃ ε > 0, ∀ φ ∈ Icc (0 : ℝ) 1, |φ - p| < ε → Tendsto (fun n => g^[n] φ) atTop (𝓝 p)

/-- **Collective growth map.** Two particle types, red `0` and blue `1`, grow inside a collective
according to the competitive Lotka–Volterra system
`N₀' = r₀ N₀ (1 - a₀₀ N₀ - a₀₁ N₁)`, `N₁' = r₁ N₁ (1 - a₁₀ N₀ - a₁₁ N₁)`,
which is the generalized Lotka–Volterra field `lvField r M` with `Mᵢⱼ = -rᵢ aᵢⱼ`
(`interaction r a`). For a colour `φ`, a growth time `T` and a bottleneck size `B`,
`growthMap r a φ T B = N₀(T) / (N₀(T) + N₁(T))`, with `x/0` read as `0`, where
`N = solution r a (B φ, B (1 - φ))` is a solution of this system on `[0, ∞)` with
`N₀(0) = B φ` and `N₁(0) = B (1 - φ)`, chosen when one exists, and the constant initial value
otherwise. It is the colour, the fraction of red particles, at time `T`.

Source: introduced here, for the growth function `G_θ(φ, T, B)` of G. Doulcier, A. Lambert,
S. De Monte and P. B. Rainey, *Eco-evolutionary dynamics of nested Darwinian populations and the
emergence of community-level heredity*, eLife 9 (2020) e53433 (the version read: PubMed Central
PMC7440921), Appendix 2, Equation 1 and the definition of the growth function, which are stated
there for `rᵢ ≥ 0`, `aᵢⱼ ≥ 0`, `B, T > 0` and the scaling factor `K = 1`. -/
noncomputable def growthMap (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) (φ T B : ℝ) : ℝ :=
  solution r a ![B * φ, B * (1 - φ)] T 0 /
    (solution r a ![B * φ, B * (1 - φ)] T 0 + solution r a ![B * φ, B * (1 - φ)] T 1)

/-! ### The growth map -/

section GrowthMap

variable (hr : ∀ i, 0 < r i) (ha : ∀ i j, 0 ≤ a i j)
include hr ha

omit hr ha in
private lemma founder_nonneg {φ B : ℝ} (hB : 0 < B) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    ∀ i, 0 ≤ (![B * φ, B * (1 - φ)] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact mul_nonneg hB.le hφ.1
  · exact mul_nonneg hB.le (by linarith [hφ.2])

private lemma growthMap_zero {T B : ℝ} (hT : 0 ≤ T) (hB : 0 < B) : growthMap r a 0 T B = 0 := by
  have hn := founder_nonneg hB (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  have h0 := solution_eq_zero hr ha hn (i := 0) (by simp) hT
  rw [growthMap, h0, zero_div]

private lemma growthMap_one {T B : ℝ} (hT : 0 ≤ T) (hB : 0 < B) : growthMap r a 1 T B = 1 := by
  have hn := founder_nonneg hB (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have h1 := solution_eq_zero hr ha hn (i := 1) (by simp) hT
  have h0 := solution_pos hr ha hn (i := 0) (by simp [hB]) hT
  rw [growthMap, h1, add_zero, div_self h0.ne']

private lemma growthMap_mem_Ioo {T B φ : ℝ} (hT : 0 ≤ T) (hB : 0 < B) (hφ : φ ∈ Ioo (0 : ℝ) 1) :
    growthMap r a φ T B ∈ Ioo (0 : ℝ) 1 := by
  have hn := founder_nonneg hB (Ioo_subset_Icc_self hφ)
  have h0 := solution_pos hr ha hn (i := 0) (by simp [mul_pos hB hφ.1]) hT
  have h1 := solution_pos hr ha hn (i := 1) (by simp [mul_pos hB (sub_pos.2 hφ.2)]) hT
  rw [growthMap]
  constructor
  · exact div_pos h0 (add_pos h0 h1)
  · rw [div_lt_one (add_pos h0 h1)]
    linarith

private lemma denom_pos {T B φ : ℝ} (hT : 0 ≤ T) (hB : 0 < B) (hφ : φ ∈ Icc (0 : ℝ) 1) :
    0 < solution r a ![B * φ, B * (1 - φ)] T 0 + solution r a ![B * φ, B * (1 - φ)] T 1 := by
  have hn := founder_nonneg hB hφ
  rcases hφ.1.eq_or_lt with h | h
  · subst h
    have := solution_pos hr ha hn (i := 1) (by simp [hB]) hT
    linarith [(solution_bounds hr ha hn hT 0).1]
  · have := solution_pos hr ha hn (i := 0) (by simp [mul_pos hB h]) hT
    linarith [(solution_bounds hr ha hn hT 1).1]

private lemma continuousOn_growthMap {T B : ℝ} (hT : 0 ≤ T) (hB : 0 < B) :
    ContinuousOn (fun φ => growthMap r a φ T B) (Icc 0 1) := by
  set S : ℝ → Fin 2 → ℝ := fun φ => solution r a ![B * φ, B * (1 - φ)] T with hS
  set R : ℝ := B * (Real.exp (r 0 * T) + Real.exp (r 1 * T)) with hR
  obtain ⟨L, hL⟩ := lipschitz_ball r a R
  have hR0 : 0 ≤ R := by positivity
  have hball : ∀ φ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      solution r a ![B * φ, B * (1 - φ)] t ∈ Metric.closedBall 0 R := by
    intro φ hφ t ht
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    intro i
    obtain ⟨h1, h2⟩ := solution_bounds hr ha (founder_nonneg hB hφ) ht.1 i
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    refine h2.trans ?_
    have hfi : (![B * φ, B * (1 - φ)] : Fin 2 → ℝ) i ≤ B := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        nlinarith [hφ.2]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [hφ.1]
    have hexp : Real.exp (r i * t) ≤ Real.exp (r 0 * T) + Real.exp (r 1 * T) := by
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (hr i).le)
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue] at this ⊢
        linarith [Real.exp_pos (r 1 * T)]
      · simp only [Fin.mk_one, Fin.isValue] at this ⊢
        linarith [Real.exp_pos (r 0 * T)]
    calc (![B * φ, B * (1 - φ)] : Fin 2 → ℝ) i * Real.exp (r i * t)
        ≤ B * Real.exp (r i * t) :=
          mul_le_mul_of_nonneg_right hfi (Real.exp_pos _).le
      _ ≤ R := mul_le_mul_of_nonneg_left hexp hB.le
  have hlip : LipschitzOnWith ⟨B * Real.exp (L * T), by positivity⟩ S (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun φ hφ ψ hψ => ?_
    obtain ⟨-, hdφ⟩ := solution_spec hr ha (founder_nonneg hB hφ)
    obtain ⟨-, hdψ⟩ := solution_spec hr ha (founder_nonneg hB hψ)
    have h := dist_solution_le hdφ hdψ hT (hball φ hφ) (hball ψ hψ) hL
    rw [(solution_spec hr ha (founder_nonneg hB hφ)).1,
      (solution_spec hr ha (founder_nonneg hB hψ)).1] at h
    have h0 : dist (![B * φ, B * (1 - φ)] : Fin 2 → ℝ) ![B * ψ, B * (1 - ψ)] ≤ B * dist φ ψ := by
      refine dist_pi_le_iff (by positivity) |>.2 fun i => ?_
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.dist_eq]
        rw [← mul_sub, abs_mul, abs_of_pos hB]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.dist_eq]
        rw [← mul_sub, abs_mul, abs_of_pos hB, show 1 - φ - (1 - ψ) = -(φ - ψ) by ring, abs_neg]
    calc dist (S φ) (S ψ) ≤ dist (![B * φ, B * (1 - φ)] : Fin 2 → ℝ) ![B * ψ, B * (1 - ψ)] *
          Real.exp (L * T) := h
      _ ≤ B * dist φ ψ * Real.exp (L * T) :=
          mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
      _ = (⟨B * Real.exp (L * T), by positivity⟩ : NNReal) * dist φ ψ := by
          dsimp only
          ring
  have hc := hlip.continuousOn
  have hc0 : ContinuousOn (fun φ => S φ 0) (Icc 0 1) := (continuous_apply 0).comp_continuousOn hc
  have hc1 : ContinuousOn (fun φ => S φ 1) (Icc 0 1) := (continuous_apply 1).comp_continuousOn hc
  exact hc0.div (hc0.add hc1) fun φ hφ => (denom_pos hr ha hT hB hφ).ne'

end GrowthMap

/-! ### Fixed points of maps of `[0, 1]` -/

section Interval

variable {g : ℝ → ℝ}

-- A map of `[0, 1]` that fixes `0` and `1`, maps `(0, 1)` into itself and moves every point of
-- `(0, 1)` up has `1` stable and `0` unstable.
private lemma stable_one_of_lt (hg : ContinuousOn g (Icc 0 1)) (h1 : g 1 = 1)
    (hmaps : ∀ φ ∈ Ioo (0 : ℝ) 1, g φ ∈ Ioo (0 : ℝ) 1) (hlt : ∀ φ ∈ Ioo (0 : ℝ) 1, φ < g φ) :
    IsStableFixedPt g 1 ∧ ¬ IsStableFixedPt g 0 := by
  have horb : ∀ φ ∈ Ioo (0 : ℝ) 1, ∀ n, g^[n] φ ∈ Ioo (0 : ℝ) 1 := by
    intro φ hφ n
    induction n with
    | zero => simpa using hφ
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  have hmono : ∀ φ ∈ Ioo (0 : ℝ) 1, Monotone (fun n => g^[n] φ) := by
    intro φ hφ
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (hlt _ (horb φ hφ n)).le
  refine ⟨⟨h1, 1, one_pos, fun φ hφ hφ1 => ?_⟩, ?_⟩
  · have hφ0 : 0 < φ := by
      have := (abs_sub_lt_iff.1 hφ1).2
      linarith
    rcases hφ.2.eq_or_lt with h | h
    · subst h
      simp only [Function.iterate_fixed h1]
      exact tendsto_const_nhds
    · have hφ' : φ ∈ Ioo (0 : ℝ) 1 := ⟨hφ0, h⟩
      have hbdd : BddAbove (Set.range fun n => g^[n] φ) :=
        ⟨1, by rintro _ ⟨n, rfl⟩; exact (horb φ hφ' n).2.le⟩
      have hlim := tendsto_atTop_ciSup (hmono φ hφ') hbdd
      set L := ⨆ n, g^[n] φ with hLdef
      have hL1 : L ≤ 1 := ciSup_le fun n => (horb φ hφ' n).2.le
      have hLφ : φ ≤ L := le_ciSup hbdd 0
      have hL0 : 0 < L := lt_of_lt_of_le hφ0 hLφ
      have hgL : g L = L := by
        have hin : Tendsto (fun n => g^[n] φ) atTop (𝓝[Icc 0 1] L) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
            Ioo_subset_Icc_self (horb φ hφ' n)⟩
        have h1' : Tendsto (fun n => g (g^[n] φ)) atTop (𝓝 (g L)) :=
          (hg L ⟨hL0.le, hL1⟩).tendsto.comp hin
        have h2' : Tendsto (fun n => g (g^[n] φ)) atTop (𝓝 L) := by
          have e : (fun n => g (g^[n] φ)) = fun n => g^[n + 1] φ :=
            funext fun n => (Function.iterate_succ_apply' g n φ).symm
          rw [e]
          exact hlim.comp (tendsto_add_atTop_nat 1)
        exact tendsto_nhds_unique h1' h2'
      have hL : L = 1 := by
        by_contra hne
        have := hlt L ⟨hL0, lt_of_le_of_ne hL1 hne⟩
        linarith
      rw [← hL]
      exact hlim
  · rintro ⟨-, ε, hε, hconv⟩
    set φ := min (ε / 2) (1 / 2) with hφdef
    have hφ0 : 0 < φ := lt_min (half_pos hε) one_half_pos
    have hφ1 : φ < 1 := lt_of_le_of_lt (min_le_right _ _) one_half_lt_one
    have hφ' : φ ∈ Ioo (0 : ℝ) 1 := ⟨hφ0, hφ1⟩
    have hlim := hconv φ (Ioo_subset_Icc_self hφ')
      (by rw [sub_zero, abs_of_pos hφ0]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    have hge : ∀ n, φ ≤ g^[n] φ := fun n => hmono φ hφ' (Nat.zero_le n)
    have := ge_of_tendsto hlim (Eventually.of_forall hge)
    linarith

private lemma iterate_mirror (g : ℝ → ℝ) (n : ℕ) (φ : ℝ) :
    (fun φ => 1 - g (1 - φ))^[n] φ = 1 - g^[n] (1 - φ) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, sub_sub_cancel, ← Function.iterate_succ_apply]

-- Stability is preserved by the reflection `φ ↦ 1 - φ` of `[0, 1]`.
private lemma isStableFixedPt_mirror (g : ℝ → ℝ) (p : ℝ) :
    IsStableFixedPt (fun φ => 1 - g (1 - φ)) (1 - p) ↔ IsStableFixedPt g p := by
  unfold IsStableFixedPt
  simp only [sub_sub_cancel, iterate_mirror]
  refine Iff.and (by constructor <;> intro h <;> linarith) ?_
  refine exists_congr fun ε => and_congr_right fun _ => ?_
  constructor
  · intro h ψ hψ hψp
    have hmem : 1 - ψ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    have h' := h (1 - ψ) hmem (by rw [show 1 - ψ - (1 - p) = -(ψ - p) by ring, abs_neg]; exact hψp)
    simp only [sub_sub_cancel] at h'
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h'
    simpa using this
  · intro h φ hφ hφp
    have hmem : 1 - φ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have h' := h (1 - φ) hmem (by rw [show 1 - φ - p = -(φ - (1 - p)) by ring, abs_neg]; exact hφp)
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub h'

-- A map of `[0, 1]` that fixes `0` and `1` and maps `(0, 1)` into itself, with `0` and `1` both
-- stable or both unstable, has a fixed point in `(0, 1)`.
private lemma exists_fixed_of_iff (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 = 0) (h1 : g 1 = 1)
    (hmaps : ∀ φ ∈ Ioo (0 : ℝ) 1, g φ ∈ Ioo (0 : ℝ) 1)
    (hsame : IsStableFixedPt g 0 ↔ IsStableFixedPt g 1) : ∃ φ ∈ Ioo (0 : ℝ) 1, g φ = φ := by
  by_contra hno
  push Not at hno
  have hsign : (∀ φ ∈ Ioo (0 : ℝ) 1, φ < g φ) ∨ (∀ φ ∈ Ioo (0 : ℝ) 1, g φ < φ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, hga⟩, ⟨b, hb, hgb⟩⟩ := hcon
    have hd : ContinuousOn (fun φ => g φ - φ) (Ioo 0 1) :=
      (hg.mono Ioo_subset_Icc_self).sub continuousOn_id
    obtain ⟨c, hc, hdc⟩ := isPreconnected_Ioo.intermediate_value ha hb hd
      (show (0 : ℝ) ∈ Icc (g a - a) (g b - b) from ⟨by linarith, by linarith⟩)
    exact hno c hc (by simpa [sub_eq_zero] using hdc)
  rcases hsign with hlt | hgt
  · obtain ⟨hs1, hns0⟩ := stable_one_of_lt hg h1 hmaps hlt
    exact hns0 (hsame.2 hs1)
  · set m : ℝ → ℝ := fun φ => 1 - g (1 - φ) with hm
    have hmc : ContinuousOn m (Icc 0 1) := by
      refine continuousOn_const.sub (hg.comp (continuousOn_const.sub continuousOn_id) ?_)
      intro φ hφ
      exact ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have hm1 : m 1 = 1 := by simp [hm, h0]
    have hmmaps : ∀ φ ∈ Ioo (0 : ℝ) 1, m φ ∈ Ioo (0 : ℝ) 1 := by
      intro φ hφ
      have := hmaps (1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      exact ⟨by simp only [hm]; linarith [this.2], by simp only [hm]; linarith [this.1]⟩
    have hmlt : ∀ φ ∈ Ioo (0 : ℝ) 1, φ < m φ := by
      intro φ hφ
      have := hgt (1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      simp only [hm]
      linarith
    obtain ⟨hs1, hns0⟩ := stable_one_of_lt hmc hm1 hmmaps hmlt
    have e1 := isStableFixedPt_mirror g 0
    have e0 := isStableFixedPt_mirror g 1
    rw [sub_zero] at e1
    rw [sub_self] at e0
    exact hns0 (e0.2 (hsame.1 (e1.1 hs1)))

end Interval

/-! ### Quasi-exponential growth -/

section Growth

-- Under `B m e^{r₀ T} < 1 - r₁/r₀`, with `m` a bound on the `aᵢⱼ`, the ratio `N₀/N₁` increases
-- strictly on `[0, T]`, so the colour increases.
private lemma lt_growthMap (hr1 : 0 < r 1) (hr10 : r 1 < r 0) (ha : ∀ i j, 0 ≤ a i j)
    {T B m : ℝ} (hT : 0 < T) (hB : 0 < B) (hm : ∀ i j, a i j ≤ m)
    (hcond : B * m * Real.exp (r 0 * T) < 1 - r 1 / r 0) {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) :
    φ < growthMap r a φ T B := by
  have hr : ∀ i, 0 < r i := fun i => by
    fin_cases i
    · exact hr1.trans hr10
    · exact hr1
  have hr0 : 0 < r 0 := hr 0
  have hm0 : 0 ≤ m := (ha 0 0).trans (hm 0 0)
  have hn := founder_nonneg hB (Ioo_subset_Icc_self hφ)
  obtain ⟨h0, hd⟩ := solution_spec hr ha hn
  set y := solution r a ![B * φ, B * (1 - φ)] with hy
  have hp0 : ∀ t, 0 ≤ t → 0 < y t 0 := fun t ht =>
    solution_pos hr ha hn (i := 0) (by simp [mul_pos hB hφ.1]) ht
  have hp1 : ∀ t, 0 ≤ t → 0 < y t 1 := fun t ht =>
    solution_pos hr ha hn (i := 1) (by simp [mul_pos hB (sub_pos.2 hφ.2)]) ht
  -- the total stays below `B e^{r₀ T}`
  have htot : ∀ t ∈ Icc 0 T, y t 0 + y t 1 ≤ B * Real.exp (r 0 * T) := by
    intro t ht
    have b0 := (solution_bounds hr ha hn ht.1 0).2
    have b1 := (solution_bounds hr ha hn ht.1 1).2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at b0 b1
    have e0 : Real.exp (r 0 * t) ≤ Real.exp (r 0 * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hr0.le)
    have e1 : Real.exp (r 1 * t) ≤ Real.exp (r 0 * T) :=
      Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
    have hBφ : 0 ≤ B * φ := mul_nonneg hB.le hφ.1.le
    have hBφ' : 0 ≤ B * (1 - φ) := mul_nonneg hB.le (sub_pos.2 hφ.2).le
    calc y t 0 + y t 1 ≤ B * φ * Real.exp (r 0 * T) + B * (1 - φ) * Real.exp (r 0 * T) :=
          add_le_add (b0.trans (mul_le_mul_of_nonneg_left e0 hBφ))
            (b1.trans (mul_le_mul_of_nonneg_left e1 hBφ'))
      _ = B * Real.exp (r 0 * T) := by ring
  set ρ : ℝ → ℝ := fun t => y t 0 / y t 1 with hρ
  have hρd : ∀ t, 0 ≤ t → HasDerivAt ρ ((lvField r (interaction r a) (y t) 0 * y t 1 -
      y t 0 * lvField r (interaction r a) (y t) 1) / y t 1 ^ 2) t := fun t ht =>
    (hasDerivAt_pi.1 (hd t ht) 0).div (hasDerivAt_pi.1 (hd t ht) 1) (hp1 t ht).ne'
  have hmono : StrictMonoOn ρ (Icc 0 T) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
      (fun t ht => (hρd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact (hρd t ht.1.le).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have y0 := hp0 t ht0
    have y1 := hp1 t ht0
    rw [field_apply, field_apply]
    apply div_pos _ (pow_pos y1 2)
    have hsum : r 0 * (a 0 0 * y t 0 + a 0 1 * y t 1) ≤ r 0 * (m * (y t 0 + y t 1)) := by
      apply mul_le_mul_of_nonneg_left _ hr0.le
      nlinarith [hm 0 0, hm 0 1, y0, y1]
    have hsum' : r 0 * (m * (y t 0 + y t 1)) ≤ r 0 * (m * (B * Real.exp (r 0 * T))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htot t (Ioo_subset_Icc_self ht)) hm0)
        hr0.le
    have hc : r 0 * (m * (B * Real.exp (r 0 * T))) < r 0 - r 1 := by
      have := mul_lt_mul_of_pos_left hcond hr0
      rw [mul_sub, mul_div_cancel₀ _ hr0.ne', mul_one] at this
      linarith
    have hneg : 0 ≤ r 1 * (a 1 0 * y t 0 + a 1 1 * y t 1) :=
      mul_nonneg hr1.le (add_nonneg (mul_nonneg (ha 1 0) y0.le) (mul_nonneg (ha 1 1) y1.le))
    have key : 0 < (r 0 - r 1) - r 0 * (a 0 0 * y t 0 + a 0 1 * y t 1) +
        r 1 * (a 1 0 * y t 0 + a 1 1 * y t 1) := by linarith
    have e : r 0 * y t 0 * (1 - (a 0 0 * y t 0 + a 0 1 * y t 1)) * y t 1 -
        y t 0 * (r 1 * y t 1 * (1 - (a 1 0 * y t 0 + a 1 1 * y t 1))) =
        y t 0 * y t 1 * ((r 0 - r 1) - r 0 * (a 0 0 * y t 0 + a 0 1 * y t 1) +
          r 1 * (a 1 0 * y t 0 + a 1 1 * y t 1)) := by ring
    rw [e]
    exact mul_pos (mul_pos y0 y1) key
  have hlt := hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  simp only [hρ, h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlt
  have yT0 := hp0 T hT.le
  have yT1 := hp1 T hT.le
  have hBφ' : 0 < B * (1 - φ) := mul_pos hB (sub_pos.2 hφ.2)
  rw [div_lt_div_iff₀ hBφ' yT1] at hlt
  rw [growthMap, ← hy, lt_div_iff₀ (add_pos yT0 yT1)]
  have h' : B * (φ * y T 1) < B * (y T 0 * (1 - φ)) := by linarith
  have := lt_of_mul_lt_mul_left h' hB.le
  linarith

end Growth

/-! ### Equilibria of the Lotka–Volterra system -/

-- The Jacobian matrix of the competitive Lotka–Volterra field at `y`.
def jacobian (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![r 0 * (1 - 2 * a 0 0 * y 0 - a 0 1 * y 1), -(r 0 * a 0 1 * y 0);
    -(r 1 * a 1 0 * y 1), r 1 * (1 - a 1 0 * y 0 - 2 * a 1 1 * y 1)]

private lemma hasFDerivAt_field (r : Fin 2 → ℝ) (a : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (lvField r (interaction r a))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian r a y))) y := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z : Fin 2 → ℝ => lvField r (interaction r a) z 0) _ _
    simp only [field_apply]
    refine ((hX.const_mul (r 0)).fun_mul (((hX.const_mul (a 0 0)).fun_add
      (hY.const_mul (a 0 1))).const_sub 1)).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    ring
  · change HasFDerivAt (fun z : Fin 2 → ℝ => lvField r (interaction r a) z 1) _ _
    simp only [field_apply]
    refine ((hY.const_mul (r 1)).fun_mul (((hX.const_mul (a 1 0)).fun_add
      (hY.const_mul (a 1 1))).const_sub 1)).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    ring

private lemma isHurwitz_iff' (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitz ↔ M.trace < 0 ∧ 0 < M.det :=
  MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos M

-- At a zero of the field in the open quadrant, both per-capita rates vanish, and the Jacobian
-- has trace `-(r₀ a₀₀ y₀ + r₁ a₁₁ y₁)` and determinant `r₀ r₁ y₀ y₁ (a₀₀ a₁₁ - a₀₁ a₁₀)`.
private lemma interior_zero (hr : ∀ i, 0 < r i) {y : Fin 2 → ℝ} (hy0 : 0 < y 0) (hy1 : 0 < y 1)
    (hF : lvField r (interaction r a) y = 0) :
    a 0 0 * y 0 + a 0 1 * y 1 = 1 ∧ a 1 0 * y 0 + a 1 1 * y 1 = 1 ∧
      (jacobian r a y).trace = -(r 0 * a 0 0 * y 0 + r 1 * a 1 1 * y 1) ∧
      (jacobian r a y).det = r 0 * r 1 * y 0 * y 1 * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by
  have e0 := congrFun hF 0
  have e1 := congrFun hF 1
  rw [field_apply, Pi.zero_apply] at e0 e1
  have h1 : a 0 0 * y 0 + a 0 1 * y 1 = 1 := by
    have := (mul_eq_zero.1 e0).resolve_left (mul_pos (hr 0) hy0).ne'
    linarith
  have h2 : a 1 0 * y 0 + a 1 1 * y 1 = 1 := by
    have := (mul_eq_zero.1 e1).resolve_left (mul_pos (hr 1) hy1).ne'
    linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [Matrix.trace_fin_two]
    simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (-r 0) * h1 + (-r 1) * h2
  · rw [Matrix.det_fin_two]
    simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (r 0 * r 1 * (a 1 0 * y 0 + a 1 1 * y 1 - 1 + a 1 1 * y 1)) * h1 +
      (r 0 * r 1 * a 0 0 * y 0) * h2

private lemma det_pos_of_coexist (ha : ∀ i j, 0 ≤ a i j) (h01 : a 0 1 < a 1 1)
    (h10 : a 1 0 < a 0 0) : 0 < a 0 0 * a 1 1 - a 0 1 * a 1 0 := by
  have := ha 0 1
  have := ha 1 0
  nlinarith

-- The coexistence equilibrium `((a₁₁ - a₀₁)/D, (a₀₀ - a₁₀)/D)`, `D = a₀₀ a₁₁ - a₀₁ a₁₀`.
private lemma coexistence_zero (ha : ∀ i j, 0 ≤ a i j) (h01 : a 0 1 < a 1 1)
    (h10 : a 1 0 < a 0 0) :
    let y : Fin 2 → ℝ := ![(a 1 1 - a 0 1) / (a 0 0 * a 1 1 - a 0 1 * a 1 0),
      (a 0 0 - a 1 0) / (a 0 0 * a 1 1 - a 0 1 * a 1 0)]
    0 < y 0 ∧ 0 < y 1 ∧ lvField r (interaction r a) y = 0 := by
  intro y
  have hD := det_pos_of_coexist ha h01 h10
  have hy0 : 0 < y 0 := div_pos (by linarith) hD
  have hy1 : 0 < y 1 := div_pos (by linarith) hD
  refine ⟨hy0, hy1, funext fun i => ?_⟩
  rw [field_apply, Pi.zero_apply]
  have hy0v : y 0 = (a 1 1 - a 0 1) / (a 0 0 * a 1 1 - a 0 1 * a 1 0) := rfl
  have hy1v : y 1 = (a 0 0 - a 1 0) / (a 0 0 * a 1 1 - a 0 1 * a 1 0) := rfl
  have e0 : a 0 0 * y 0 + a 0 1 * y 1 = 1 := by
    rw [hy0v, hy1v, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD.ne']
    ring
  have e1 : a 1 0 * y 0 + a 1 1 * y 1 = 1 := by
    rw [hy0v, hy1v, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD.ne']
    ring
  have hsum : ∀ i, a i 0 * y 0 + a i 1 * y 1 = 1 := by
    intro i
    fin_cases i
    · exact e0
    · exact e1
  rw [hsum i, sub_self, mul_zero]

/-! ### Coexistence: the limit of the growth map -/

section Coexistence

-- A function whose derivative is nonpositive wherever it is at least `m` stays at most `m`.
private lemma le_of_deriv_nonpos {f f' : ℝ → ℝ} {t₀ m : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) (h₀ : f t₀ ≤ m)
    (hb : ∀ t, t₀ ≤ t → m ≤ f t → f' t ≤ 0) : ∀ t, t₀ ≤ t → f t ≤ m := by
  intro t ht
  have key : ∀ ε > 0, f t ≤ m + ε * (t - t₀) := by
    intro ε hε
    have hB' : ∀ s, HasDerivAt (fun s => m + ε * (s - t₀)) ε s := fun s => by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul ε).const_add m
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f') (a := t₀) (b := t)
      (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hf s hs.1).hasDerivWithinAt)
      (B := fun s => m + ε * (s - t₀)) (B' := fun _ => ε) (by simpa using h₀)
      (fun s _ => (hB' s).continuousAt.continuousWithinAt)
      (fun s _ => (hB' s).hasDerivWithinAt)
      (fun s hs hfs => lt_of_le_of_lt (hb s hs.1 (by
        rw [hfs]; exact le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.2 hs.1)))) hε)
    exact this ⟨ht, le_rfl⟩
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
    exact h₀
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := key (δ / (t - t₀)) (div_pos hδ (sub_pos.2 h))
    rwa [div_mul_cancel₀ _ (sub_pos.2 h).ne'] at this

-- A function whose derivative is nonnegative wherever it is at most `m` stays at least `m`.
private lemma ge_of_deriv_nonneg {f f' : ℝ → ℝ} {t₀ m : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) (h₀ : m ≤ f t₀)
    (hb : ∀ t, t₀ ≤ t → f t ≤ m → 0 ≤ f' t) : ∀ t, t₀ ≤ t → m ≤ f t := by
  have h := le_of_deriv_nonpos (f := fun t => -f t) (f' := fun t => -f' t) (t₀ := t₀) (m := -m)
    (fun t ht => (hf t ht).neg) (by linarith)
    (fun t ht hle => by have := hb t ht (by linarith); linarith)
  intro t ht
  have := h t ht
  linarith

variable (hr : ∀ i, 0 < r i) (ha : ∀ i j, 0 ≤ a i j)
include hr ha

omit hr ha in
private lemma sum_eq (y : Fin 2 → ℝ) {i j : Fin 2} (hij : i ≠ j) :
    a i 0 * y 0 + a i 1 * y 1 = a i i * y i + a i j * y j := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  ring

-- From a positive initial point: upper bound `max (y₀ᵢ, 1/aᵢᵢ)`.
private lemma coord_le_max {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 < y₀ i) {i j : Fin 2} (hij : i ≠ j)
    (hii : 0 < a i i) : ∀ t, 0 ≤ t → solution r a y₀ t i ≤ max (y₀ i) (1 / a i i) := by
  have hn : ∀ i, 0 ≤ y₀ i := fun i => (hy₀ i).le
  obtain ⟨h0, hd⟩ := solution_spec hr ha hn
  refine le_of_deriv_nonpos (fun t ht => hasDerivAt_pi.1 (hd t ht) i)
    (by rw [h0]; exact le_max_left _ _) fun t ht hle => ?_
  rw [field_apply, sum_eq _ hij]
  have hyi := (solution_bounds hr ha hn ht i).1
  have hyj := (solution_bounds hr ha hn ht j).1
  have h1 : 1 ≤ a i i * solution r a y₀ t i := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hle) hii.le
    rwa [mul_one_div_cancel hii.ne'] at this
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hr i).le hyi)
    (by nlinarith [mul_nonneg (ha i j) hyj])

-- Eventually below any level above the carrying capacity `1/aᵢᵢ`.
private lemma eventually_coord_le {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 < y₀ i) {i j : Fin 2}
    (hij : i ≠ j) (hii : 0 < a i i) {m : ℝ} (hm : 1 / a i i < m) :
    ∃ t₁, 0 ≤ t₁ ∧ ∀ t, t₁ ≤ t → solution r a y₀ t i ≤ m := by
  have hn : ∀ i, 0 ≤ y₀ i := fun i => (hy₀ i).le
  obtain ⟨h0, hd⟩ := solution_spec hr ha hn
  set y := solution r a y₀ with hy
  have hm0 : 0 < m := lt_trans (by positivity) hm
  have hm1 : 1 < a i i * m := by
    have := mul_lt_mul_of_pos_left hm hii
    rwa [mul_one_div_cancel hii.ne'] at this
  -- the derivative is nonpositive above `m`
  have hdec : ∀ t, 0 ≤ t → m ≤ y t i → lvField r (interaction r a) (y t) i ≤
      -(r i * m * (a i i * m - 1)) := by
    intro t ht hle
    rw [field_apply, sum_eq _ hij]
    have hyj := (solution_bounds hr ha hn ht j).1
    have hq : y t i * (1 - a i i * y t i) ≤ m * (1 - a i i * m) := by
      have h1 : 0 ≤ y t i - m := sub_nonneg.2 hle
      have h2 : 0 ≤ a i i * (y t i + m) - 1 := by nlinarith
      nlinarith [mul_nonneg h1 h2]
    have : r i * y t i * (1 - (a i i * y t i + a i j * y t j)) ≤
        r i * (y t i * (1 - a i i * y t i)) := by
      have := mul_nonneg (mul_nonneg (hr i).le ((solution_bounds hr ha hn ht i).1))
        (mul_nonneg (ha i j) hyj)
      nlinarith
    nlinarith [hr i]
  by_cases hex : ∃ t₁, 0 ≤ t₁ ∧ y t₁ i ≤ m
  · obtain ⟨t₁, ht₁, hle⟩ := hex
    refine ⟨t₁, ht₁, le_of_deriv_nonpos (fun t ht => hasDerivAt_pi.1 (hd t (ht₁.trans ht)) i)
      hle fun t ht hge => ?_⟩
    have := hdec t (ht₁.trans ht) hge
    have : 0 < r i * m * (a i i * m - 1) := mul_pos (mul_pos (hr i) hm0) (by linarith)
    linarith
  · push Not at hex
    exfalso
    set c := r i * m * (a i i * m - 1) with hc
    have hcpos : 0 < c := mul_pos (mul_pos (hr i) hm0) (by linarith)
    have hanti : AntitoneOn (fun t => y t i + c * t) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun t => lvField r (interaction r a) (y t) i + c * 1)
        (fun t ht => ((hasDerivAt_pi.1 (hd t ht) i).continuousAt.add
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact ((hasDerivAt_pi.1 (hd t (le_of_lt ht)) i).add
          ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have := hdec t (le_of_lt ht) (hex t (le_of_lt ht)).le
        linarith
    set t := y₀ i / c with ht
    have ht0 : 0 ≤ t := div_nonneg (hy₀ i).le hcpos.le
    have := hanti (self_mem_Ici) ht0 ht0
    simp only [mul_zero, add_zero, h0] at this
    rw [ht, mul_div_cancel₀ _ hcpos.ne'] at this
    have := hex t ht0
    linarith

-- In the coexistence case each coordinate stays above a positive level.
private lemma exists_coord_ge {y₀ : Fin 2 → ℝ} (hy₀ : ∀ i, 0 < y₀ i) {i j : Fin 2} (hij : i ≠ j)
    (hii : 0 < a i i) (hjj : 0 < a j j) (hlt : a i j < a j j) :
    ∃ δ, 0 < δ ∧ ∀ t, 0 ≤ t → δ ≤ solution r a y₀ t i := by
  have hn : ∀ i, 0 ≤ y₀ i := fun i => (hy₀ i).le
  obtain ⟨h0, hd⟩ := solution_spec hr ha hn
  set y := solution r a y₀ with hy
  have hpos : ∀ t, 0 ≤ t → 0 < y t i := fun t ht => solution_pos hr ha hn (hy₀ i) ht
  have hsj : 0 < a j j + a i j := by linarith [ha i j]
  set m := 2 / (a j j + a i j) with hmdef
  have hm : 1 / a j j < m := by
    rw [hmdef, div_lt_div_iff₀ hjj hsj]
    linarith
  have hijm : a i j * m < 1 := by
    rw [hmdef, mul_div_assoc', div_lt_one hsj]
    linarith
  obtain ⟨t₁, ht₁, hjle⟩ := eventually_coord_le hr ha hy₀ hij.symm hjj hm
  set κ := (1 - a i j * m) / a i i with hκ
  have hκpos : 0 < κ := div_pos (by linarith) hii
  set δ₁ := min (y t₁ i) κ with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min (hpos t₁ ht₁) hκpos
  have hlate : ∀ t, t₁ ≤ t → δ₁ ≤ y t i := by
    refine ge_of_deriv_nonneg (fun t ht => hasDerivAt_pi.1 (hd t (ht₁.trans ht)) i)
      (min_le_left _ _) fun t ht hle => ?_
    rw [field_apply, sum_eq _ hij]
    have hyj := hjle t ht
    have hyj0 := (solution_bounds hr ha hn (ht₁.trans ht) j).1
    have h1 : a i i * y t i ≤ 1 - a i j * m := by
      have := mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) hii.le
      rwa [hκ, mul_div_cancel₀ _ hii.ne'] at this
    have h2 : a i j * y t j ≤ a i j * m := mul_le_mul_of_nonneg_left hyj (ha i j)
    exact mul_nonneg (mul_nonneg (hr i).le (hpos t (ht₁.trans ht)).le) (by linarith)
  obtain ⟨t₂, ht₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht₁)
    (fun t ht => (hasDerivAt_pi.1 (hd t ht.1) i).continuousAt.continuousWithinAt)
  refine ⟨min δ₁ (y t₂ i), lt_min hδ₁pos (hpos t₂ ht₂.1), fun t ht => ?_⟩
  rcases le_total t t₁ with h | h
  · exact (min_le_right _ _).trans (hmin ⟨ht, h⟩)
  · exact (min_le_left _ _).trans (hlate t h)

-- In the coexistence case the solution from a positive initial point converges to the
-- coexistence equilibrium, whose colour is `x*`.
private lemma tendsto_colour (h01 : a 0 1 < a 1 1) (h10 : a 1 0 < a 0 0) {y₀ : Fin 2 → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) :
    Tendsto (fun T => solution r a y₀ T 0 / (solution r a y₀ T 0 + solution r a y₀ T 1)) atTop
      (𝓝 ((a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)))) := by
  have hn : ∀ i, 0 ≤ y₀ i := fun i => (hy₀ i).le
  obtain ⟨h0, hd⟩ := solution_spec hr ha hn
  set y := solution r a y₀ with hy
  have h00 : 0 < a 0 0 := lt_of_le_of_lt (ha 1 0) h10
  have h11 : 0 < a 1 1 := lt_of_le_of_lt (ha 0 1) h01
  obtain ⟨δ₀, hδ₀, hge0⟩ := exists_coord_ge hr ha hy₀ (i := 0) (j := 1) (by decide) h00 h11 h01
  obtain ⟨δ₁, hδ₁, hge1⟩ := exists_coord_ge hr ha hy₀ (i := 1) (j := 0) (by decide) h11 h00 h10
  have hle0 := coord_le_max hr ha hy₀ (i := 0) (j := 1) (by decide) h00
  have hle1 := coord_le_max hr ha hy₀ (i := 1) (j := 0) (by decide) h11
  set U : Set (Fin 2 → ℝ) := {z | 0 < z 0} ∩ {z | 0 < z 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  set K : Set (Fin 2 → ℝ) := Icc ![δ₀, δ₁] ![max (y₀ 0) (1 / a 0 0), max (y₀ 1) (1 / a 1 1)]
    with hK
  have hKU : K ⊆ U := fun z hz =>
    ⟨lt_of_lt_of_le hδ₀ (hz.1 0), lt_of_lt_of_le hδ₁ (hz.1 1)⟩
  have hcomp : ∀ z ∈ U, fderiv ℝ (lvField r (interaction r a)) z (Pi.single 1 1) 0 ≤ 0 ∧
      fderiv ℝ (lvField r (interaction r a)) z (Pi.single 0 1) 1 ≤ 0 := by
    intro z hz
    rw [(hasFDerivAt_field r a z).fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec_single_one]
    simp only [jacobian]
    exact ⟨neg_nonpos.2 (mul_nonneg (mul_nonneg (hr 0).le (ha 0 1)) hz.1.le),
      neg_nonpos.2 (mul_nonneg (mul_nonneg (hr 1).le (ha 1 0)) hz.2.le)⟩
  obtain ⟨p, hpK, hp0, hlim⟩ :=
    MathlibExt.Analysis.ODE.PlanarCompetitive.exists_tendsto_of_competitive hUo
      (contDiff_field r a).contDiffOn hcomp isCompact_Icc hKU
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => ⟨fun i => by
        fin_cases i
        · exact hge0 t ht
        · exact hge1 t ht, fun i => by
        fin_cases i
        · exact hle0 t ht
        · exact hle1 t ht⟩)
  have hpU := hKU hpK
  obtain ⟨h1, h2, -, -⟩ := interior_zero hr hpU.1 hpU.2 hp0
  have hD := det_pos_of_coexist ha h01 h10
  have hp : p 0 / (p 0 + p 1) = (a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) := by
    have e0 : (a 0 0 * a 1 1 - a 0 1 * a 1 0) * p 0 = a 1 1 - a 0 1 := by
      linear_combination a 1 1 * h1 - a 0 1 * h2
    have e1 : (a 0 0 * a 1 1 - a 0 1 * a 1 0) * p 1 = a 0 0 - a 1 0 := by
      linear_combination a 0 0 * h2 - a 1 0 * h1
    have hsum : 0 < p 0 + p 1 := add_pos hpU.1 hpU.2
    have hden : 0 < (a 0 0 + a 1 1) - (a 1 0 + a 0 1) := by linarith
    rw [div_eq_div_iff hsum.ne' hden.ne']
    have : p 0 * ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) * (a 0 0 * a 1 1 - a 0 1 * a 1 0) =
        (a 1 1 - a 0 1) * (p 0 + p 1) * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by
      linear_combination (((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) * e0 -
        (a 1 1 - a 0 1) * (e0 + e1))
    exact mul_right_cancel₀ hD.ne' this
  rw [← hp]
  exact ((continuous_apply 0).continuousAt.tendsto.comp hlim).div
    (((continuous_apply 0).continuousAt.tendsto.comp hlim).add
      ((continuous_apply 1).continuousAt.tendsto.comp hlim))
    (add_pos hpU.1 hpU.2).ne'

end Coexistence

/-! ### The theorems -/

/-- **Equilibria of the competitive Lotka–Volterra system and their linear stability.** Let
`r₀, r₁ > 0` and `aᵢⱼ ≥ 0`, let `F` be the competitive Lotka–Volterra field
`F(N)ᵢ = rᵢ Nᵢ (1 - aᵢ₀ N₀ - aᵢ₁ N₁)` on `ℝ²` (`lvField r (interaction r a)`), and let `J(N)`
be the matrix with rows `(r₀ (1 - 2 a₀₀ N₀ - a₀₁ N₁), -r₀ a₀₁ N₀)` and
`(-r₁ a₁₀ N₁, r₁ (1 - a₁₀ N₀ - 2 a₁₁ N₁))` (`jacobian r a N`). Call a real `2 × 2` matrix Hurwitz
when every complex eigenvalue has negative real part.
1. `F` has derivative `J(N)` at every `N`.
2. Extinction: `F(0, 0) = 0`, and `J(0, 0)` is not Hurwitz.
3. Red alone: if `a₀₀ > 0`, then `F(1/a₀₀, 0) = 0`, and `J(1/a₀₀, 0)` is Hurwitz exactly when
   `a₀₀ < a₁₀`.
4. Blue alone: if `a₁₁ > 0`, then `F(0, 1/a₁₁) = 0`, and `J(0, 1/a₁₁)` is Hurwitz exactly when
   `a₁₁ < a₀₁`.
5. Coexistence: `F` has a zero with both coordinates positive at which `J` is Hurwitz exactly
   when `a₀₁ < a₁₁` and `a₁₀ < a₀₀`; the colour `N₀/(N₀ + N₁)` of such a zero is
   `x* = (a₁₁ - a₀₁) / (Tr - CoTr)`, with `Tr = a₀₀ + a₁₁` and `CoTr = a₁₀ + a₀₁`.

Source: G. Doulcier, A. Lambert, S. De Monte and P. B. Rainey, *Eco-evolutionary dynamics of
nested Darwinian populations and the emergence of community-level heredity*, eLife 9 (2020)
e53433 (the version read: PubMed Central PMC7440921), Appendix 2, Proposition 3 and the table of
equilibria and conditions for stability in its proof, for Equation 1 with `K = 1`; item 1, and
item 5 as a statement about every zero in the open quadrant, are derived here. -/
theorem competitiveLV_equilibria {r : Fin 2 → ℝ} {a : Matrix (Fin 2) (Fin 2) ℝ}
    (hr : ∀ i, 0 < r i) (ha : ∀ i j, 0 ≤ a i j) :
    (∀ N, HasFDerivAt (lvField r (interaction r a))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian r a N))) N) ∧
    (lvField r (interaction r a) 0 = 0 ∧ ¬ (jacobian r a 0).IsHurwitz) ∧
    (0 < a 0 0 → lvField r (interaction r a) ![1 / a 0 0, 0] = 0 ∧
      ((jacobian r a ![1 / a 0 0, 0]).IsHurwitz ↔ a 0 0 < a 1 0)) ∧
    (0 < a 1 1 → lvField r (interaction r a) ![0, 1 / a 1 1] = 0 ∧
      ((jacobian r a ![0, 1 / a 1 1]).IsHurwitz ↔ a 1 1 < a 0 1)) ∧
    ((∃ N : Fin 2 → ℝ, 0 < N 0 ∧ 0 < N 1 ∧ lvField r (interaction r a) N = 0 ∧
        (jacobian r a N).IsHurwitz) ↔ a 0 1 < a 1 1 ∧ a 1 0 < a 0 0) ∧
    ∀ N : Fin 2 → ℝ, 0 < N 0 → 0 < N 1 → lvField r (interaction r a) N = 0 →
      (jacobian r a N).IsHurwitz →
      N 0 / (N 0 + N 1) = (a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) := by
  have hr0 := hr 0
  have hr1 := hr 1
  -- the coexistence facts: positivity of the determinant of `a` and the colour
  have hcol : ∀ N : Fin 2 → ℝ, 0 < N 0 → 0 < N 1 → lvField r (interaction r a) N = 0 →
      (jacobian r a N).IsHurwitz → 0 < a 0 0 * a 1 1 - a 0 1 * a 1 0 ∧ a 0 1 < a 1 1 ∧
        a 1 0 < a 0 0 ∧
        N 0 / (N 0 + N 1) = (a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) := by
    intro N hN0 hN1 hF hH
    obtain ⟨h1, h2, -, hdet⟩ := interior_zero hr hN0 hN1 hF
    have hdetpos := ((isHurwitz_iff' _).1 hH).2
    rw [hdet] at hdetpos
    have hD : 0 < a 0 0 * a 1 1 - a 0 1 * a 1 0 :=
      pos_of_mul_pos_right hdetpos (by positivity)
    have e0 : (a 0 0 * a 1 1 - a 0 1 * a 1 0) * N 0 = a 1 1 - a 0 1 := by
      linear_combination a 1 1 * h1 - a 0 1 * h2
    have e1 : (a 0 0 * a 1 1 - a 0 1 * a 1 0) * N 1 = a 0 0 - a 1 0 := by
      linear_combination a 0 0 * h2 - a 1 0 * h1
    have hlt1 : a 0 1 < a 1 1 := by nlinarith [mul_pos hD hN0]
    have hlt2 : a 1 0 < a 0 0 := by nlinarith [mul_pos hD hN1]
    refine ⟨hD, hlt1, hlt2, ?_⟩
    have hsum : 0 < N 0 + N 1 := add_pos hN0 hN1
    have hden : 0 < (a 0 0 + a 1 1) - (a 1 0 + a 0 1) := by linarith
    rw [div_eq_div_iff hsum.ne' hden.ne']
    have : N 0 * ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) * (a 0 0 * a 1 1 - a 0 1 * a 1 0) =
        (a 1 1 - a 0 1) * (N 0 + N 1) * (a 0 0 * a 1 1 - a 0 1 * a 1 0) := by
      linear_combination (((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) * e0 - (a 1 1 - a 0 1) * (e0 + e1))
    exact mul_right_cancel₀ hD.ne' this
  refine ⟨hasFDerivAt_field r a, ⟨?_, ?_⟩, fun h00 => ⟨?_, ?_⟩, fun h11 => ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun N hN0 hN1 hF hH => (hcol N hN0 hN1 hF hH).2.2.2⟩
  · funext i
    simp [field_apply]
  · rw [isHurwitz_iff', Matrix.trace_fin_two]
    simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.zero_apply]
    intro h
    linarith [h.1]
  · funext i
    fin_cases i <;> simp [field_apply, h00.ne']
  · have hJ : jacobian r a ![1 / a 0 0, 0] =
        !![-r 0, -(r 0 * a 0 1 / a 0 0); 0, r 1 * (a 0 0 - a 1 0) / a 0 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jacobian] <;> field_simp
      ring
    rw [hJ, isHurwitz_iff', Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    constructor
    · rintro ⟨-, hdet⟩
      by_contra hcon
      push Not at hcon
      have hX : 0 ≤ r 1 * (a 0 0 - a 1 0) / a 0 0 :=
        div_nonneg (mul_nonneg hr1.le (by linarith)) h00.le
      nlinarith
    · intro h
      have hX : r 1 * (a 0 0 - a 1 0) / a 0 0 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr1 (by linarith)) h00
      constructor <;> nlinarith
  · funext i
    fin_cases i <;> simp [field_apply, h11.ne']
  · have hJ : jacobian r a ![0, 1 / a 1 1] =
        !![r 0 * (a 1 1 - a 0 1) / a 1 1, 0; -(r 1 * a 1 0 / a 1 1), -r 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jacobian] <;> field_simp
      ring
    rw [hJ, isHurwitz_iff', Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    constructor
    · rintro ⟨-, hdet⟩
      by_contra hcon
      push Not at hcon
      have hX : 0 ≤ r 0 * (a 1 1 - a 0 1) / a 1 1 :=
        div_nonneg (mul_nonneg hr0.le (by linarith)) h11.le
      nlinarith
    · intro h
      have hX : r 0 * (a 1 1 - a 0 1) / a 1 1 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr0 (by linarith)) h11
      constructor <;> nlinarith
  · rintro ⟨N, hN0, hN1, hF, hH⟩
    obtain ⟨-, h1, h2, -⟩ := hcol N hN0 hN1 hF hH
    exact ⟨h1, h2⟩
  · rintro ⟨h01, h10⟩
    obtain ⟨hy0, hy1, hF⟩ := coexistence_zero (r := r) ha h01 h10
    refine ⟨_, hy0, hy1, hF, ?_⟩
    obtain ⟨-, -, htr, hdet⟩ := interior_zero hr hy0 hy1 hF
    rw [isHurwitz_iff', htr, hdet]
    have h00 : 0 < a 0 0 := lt_of_le_of_lt (ha 1 0) h10
    have hD := det_pos_of_coexist ha h01 h10
    constructor
    · have := mul_pos (mul_pos hr0 h00) hy0
      have := mul_nonneg (mul_nonneg hr1.le (ha 1 1)) hy1.le
      linarith
    · positivity

/-- **Fixed points of the collective growth map.** Let `r₀ > r₁ > 0` be the growth rates of the
red and blue particles and `aᵢⱼ ≥ 0` their competition coefficients, and write `G(φ) =
growthMap r a φ T B` for the colour after a growth phase of duration `T` from `B` particles of
colour `φ`; stability of a fixed point is attraction of a neighbourhood in `[0, 1]` under the
iteration of `G` (`IsStableFixedPt`).
0. For `B > 0` and `0 ≤ φ ≤ 1`, `solution r a (B φ, B (1 - φ))` solves the competitive
   Lotka–Volterra system on `[0, ∞)` from `(B φ, B (1 - φ))`, every solution there agrees with
   it, and `N₀(t) + N₁(t) > 0` for `t ≥ 0`.
1. For `T, B > 0`: `G(0) = 0` and `G(1) = 1`, `G` is continuous on `[0, 1]` and maps `(0, 1)` into
   itself, and if `0` and `1` are both stable or both unstable, then `G` has a fixed point in
   `(0, 1)`.
2. For `T, B > 0` and `m ≥ aᵢⱼ` for all `i, j` with `B m e^{r₀ T} < 1 - r₁/r₀`: `φ < G(φ)` for
   every `φ ∈ (0, 1)` (so `G` has no fixed point in `(0, 1)`), `1` is stable and `0` is not.
   In particular there are `T₀ > 0` and `c > 0` such that this holds whenever `0 < T < T₀` and
   `B m < c`.
3. If `a₀₁ < a₁₁` and `a₁₀ < a₀₀` (coexistence), then for `B > 0` and every `φ ∈ (0, 1)`,
   `G(φ) → x* = (a₁₁ - a₀₁) / ((a₀₀ + a₁₁) - (a₁₀ + a₀₁))` as `T → ∞`; hence for every `ε > 0`
   and all large `T`, `G` has a fixed point in `(0, 1)` within `ε` of `x*`.

Source's version: Doulcier, Lambert, De Monte and Rainey state item 2 for `T` close to `0` and
`B a_max ≪ 1` (Proposition 2), and state in Proposition 3 that as `T → ∞` the fixed points of the
growth function and their stability correspond to the equilibria of Equation 1.

Source: G. Doulcier, A. Lambert, S. De Monte and P. B. Rainey, *Eco-evolutionary dynamics of
nested Darwinian populations and the emergence of community-level heredity*, eLife 9 (2020)
e53433 (the version read: PubMed Central PMC7440921), Appendix 2, for Equation 1 with `K = 1`:
Proposition 1 and its proof (item 1) and Proposition 2 (item 2); item 0, the explicit condition
and constants of item 2, and item 3, which concerns the coexistence case of Proposition 3, are
derived here. -/
theorem growthMap_fixedPoints {r : Fin 2 → ℝ} {a : Matrix (Fin 2) (Fin 2) ℝ} (hr1 : 0 < r 1)
    (hr10 : r 1 < r 0) (ha : ∀ i j, 0 ≤ a i j) :
    (∀ B φ, 0 < B → φ ∈ Icc (0 : ℝ) 1 →
      solution r a ![B * φ, B * (1 - φ)] 0 = ![B * φ, B * (1 - φ)] ∧
      (∀ t, 0 ≤ t → HasDerivAt (solution r a ![B * φ, B * (1 - φ)])
        (lvField r (interaction r a) (solution r a ![B * φ, B * (1 - φ)] t)) t) ∧
      (∀ y : ℝ → Fin 2 → ℝ, y 0 = ![B * φ, B * (1 - φ)] →
        (∀ t, 0 ≤ t → HasDerivAt y (lvField r (interaction r a) (y t)) t) →
        ∀ t, 0 ≤ t → y t = solution r a ![B * φ, B * (1 - φ)] t) ∧
      ∀ t, 0 ≤ t →
        0 < solution r a ![B * φ, B * (1 - φ)] t 0 + solution r a ![B * φ, B * (1 - φ)] t 1) ∧
    (∀ T B, 0 < T → 0 < B →
      growthMap r a 0 T B = 0 ∧ growthMap r a 1 T B = 1 ∧
      ContinuousOn (fun φ => growthMap r a φ T B) (Icc 0 1) ∧
      (∀ φ ∈ Ioo (0 : ℝ) 1, growthMap r a φ T B ∈ Ioo (0 : ℝ) 1) ∧
      ((IsStableFixedPt (fun φ => growthMap r a φ T B) 0 ↔
          IsStableFixedPt (fun φ => growthMap r a φ T B) 1) →
        ∃ φ ∈ Ioo (0 : ℝ) 1, growthMap r a φ T B = φ)) ∧
    (∀ T B m, 0 < T → 0 < B → (∀ i j, a i j ≤ m) →
      B * m * Real.exp (r 0 * T) < 1 - r 1 / r 0 →
      (∀ φ ∈ Ioo (0 : ℝ) 1, φ < growthMap r a φ T B) ∧
      IsStableFixedPt (fun φ => growthMap r a φ T B) 1 ∧
      ¬ IsStableFixedPt (fun φ => growthMap r a φ T B) 0) ∧
    (∃ T₀ > 0, ∃ c > 0, ∀ T B m, 0 < T → T < T₀ → 0 < B → (∀ i j, a i j ≤ m) → B * m < c →
      (∀ φ ∈ Ioo (0 : ℝ) 1, φ < growthMap r a φ T B) ∧
      IsStableFixedPt (fun φ => growthMap r a φ T B) 1 ∧
      ¬ IsStableFixedPt (fun φ => growthMap r a φ T B) 0) ∧
    (a 0 1 < a 1 1 → a 1 0 < a 0 0 → ∀ B, 0 < B →
      (∀ φ ∈ Ioo (0 : ℝ) 1, Tendsto (fun T => growthMap r a φ T B) atTop
        (𝓝 ((a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1))))) ∧
      ∀ ε > 0, ∃ T₁, ∀ T, T₁ ≤ T → ∃ φ ∈ Ioo (0 : ℝ) 1,
        |φ - (a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1))| < ε ∧
          growthMap r a φ T B = φ) := by
  have hr : ∀ i, 0 < r i := fun i => by
    fin_cases i
    · exact hr1.trans hr10
    · exact hr1
  have hr0 : 0 < r 0 := hr 0
  -- item 2 from the explicit condition
  have item2 : ∀ T B m, 0 < T → 0 < B → (∀ i j, a i j ≤ m) →
      B * m * Real.exp (r 0 * T) < 1 - r 1 / r 0 →
      (∀ φ ∈ Ioo (0 : ℝ) 1, φ < growthMap r a φ T B) ∧
      IsStableFixedPt (fun φ => growthMap r a φ T B) 1 ∧
      ¬ IsStableFixedPt (fun φ => growthMap r a φ T B) 0 := by
    intro T B m hT hB hm hcond
    have hlt := fun φ hφ => lt_growthMap hr1 hr10 ha hT hB hm hcond (φ := φ) hφ
    exact ⟨hlt, stable_one_of_lt (continuousOn_growthMap hr ha hT.le hB)
      (growthMap_one hr ha hT.le hB) (fun φ hφ => growthMap_mem_Ioo hr ha hT.le hB hφ) hlt⟩
  refine ⟨fun B φ hB hφ => ?_, fun T B hT hB => ?_, item2, ?_, fun h01 h10 B hB => ?_⟩
  · have hn := founder_nonneg hB hφ
    obtain ⟨h0, hd⟩ := solution_spec hr ha hn
    exact ⟨h0, hd, fun y hy0 hy t ht => solution_unique hr ha hn hy0 hy ht,
      fun t ht => denom_pos hr ha ht hB hφ⟩
  · have hc := continuousOn_growthMap hr ha hT.le hB
    have h0 := growthMap_zero hr ha (a := a) hT.le hB
    have h1 := growthMap_one hr ha (a := a) hT.le hB
    have hmaps := fun φ (hφ : φ ∈ Ioo (0 : ℝ) 1) => growthMap_mem_Ioo hr ha hT.le hB hφ
    exact ⟨h0, h1, hc, hmaps, exists_fixed_of_iff hc h0 h1 hmaps⟩
  · have hc1 : 0 < 1 - r 1 / r 0 := by rw [sub_pos, div_lt_one hr0]; exact hr10
    refine ⟨1 / r 0, by positivity, (1 - r 1 / r 0) / Real.exp 1, by positivity,
      fun T B m hT hT₀ hB hm hBm => item2 T B m hT hB hm ?_⟩
    have hm0 : 0 ≤ m := (ha 0 0).trans (hm 0 0)
    have hBm0 : 0 ≤ B * m := mul_nonneg hB.le hm0
    have hexp : Real.exp (r 0 * T) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.2
      rw [lt_div_iff₀ hr0] at hT₀
      linarith
    calc B * m * Real.exp (r 0 * T) ≤ B * m * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp hBm0
      _ < (1 - r 1 / r 0) / Real.exp 1 * Real.exp 1 :=
          mul_lt_mul_of_pos_right hBm (Real.exp_pos 1)
      _ = 1 - r 1 / r 0 := div_mul_cancel₀ _ (Real.exp_pos 1).ne'
  · set x := (a 1 1 - a 0 1) / ((a 0 0 + a 1 1) - (a 1 0 + a 0 1)) with hx
    have hlim : ∀ φ ∈ Ioo (0 : ℝ) 1, Tendsto (fun T => growthMap r a φ T B) atTop (𝓝 x) := by
      intro φ hφ
      have hy₀ : ∀ i, 0 < (![B * φ, B * (1 - φ)] : Fin 2 → ℝ) i := by
        intro i
        fin_cases i
        · exact mul_pos hB hφ.1
        · exact mul_pos hB (sub_pos.2 hφ.2)
      exact tendsto_colour hr ha h01 h10 hy₀
    refine ⟨hlim, fun ε hε => ?_⟩
    have hx0 : 0 < x := div_pos (by linarith) (by linarith)
    have hx1 : x < 1 := by
      rw [hx, div_lt_one (by linarith)]
      linarith
    set η := min ε (min x (1 - x)) / 2 with hη
    have hηpos : 0 < η := half_pos (lt_min hε (lt_min hx0 (by linarith)))
    have hηx : η < x := by
      have : min ε (min x (1 - x)) ≤ x := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hηx' : η < 1 - x := by
      have : min ε (min x (1 - x)) ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hηε : η < ε := by
      have : min ε (min x (1 - x)) ≤ ε := min_le_left _ _
      linarith
    have hlo : x - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hhi : x + η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e1 := (hlim _ hlo).eventually (lt_mem_nhds (show x - η < x by linarith))
    have e2 := (hlim _ hhi).eventually (gt_mem_nhds (show x < x + η by linarith))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_gt_atTop 0)))
    refine ⟨T₁, fun T hT => ?_⟩
    obtain ⟨hg1, hg2, hT0⟩ := hT₁ T hT
    have hc := (continuousOn_growthMap hr ha hT0.le hB).mono
      (Icc_subset_Icc hlo.1.le hhi.2.le)
    obtain ⟨φ, hφ, hφfix⟩ := intermediate_value_Icc' (show x - η ≤ x + η by linarith)
      (hc.sub continuousOn_id) (show (0 : ℝ) ∈ Icc (growthMap r a (x + η) T B - (x + η))
        (growthMap r a (x - η) T B - (x - η)) from ⟨by linarith, by linarith⟩)
    refine ⟨φ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_, by simpa [sub_eq_zero] using hφfix⟩
    rw [abs_lt]
    constructor <;> linarith [hφ.1, hφ.2]

end Domains.Biology.Dynamics.CollectiveGrowthMap
