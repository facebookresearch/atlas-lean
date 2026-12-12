/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.ComplexBalancedStability
public import Domains.Biology.Dynamics.DeficiencyZero.API
public import Mathlib.Topology.ClusterPt
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Dynamics.PolynomialNetworks.MassAction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Order.Compact

/-!
# Global Attractor Conjecture for single-linkage-class complex-balanced systems (Anderson 2011)

A chemical reaction network `N : ReactionNetwork S ρ` on finitely many species `S` and reactions
`ρ` has a **single linkage class** (`HasSingleLinkageClass N`) when its undirected reaction graph
`N.linkageGraph` on `N.complexes` is connected (equivalently, `N.numLinkageClasses = 1`).

For a complex-balanced mass-action system with positive rate constants `k > 0` and a positive
complex-balanced equilibrium `c* > 0`:

1. Complex balance with positive rates implies weak reversibility
   (`isWeaklyReversible_of_isComplexBalanced`), so single linkage class implies strong connectivity
   of the reaction digraph on `N.complexes`.
2. Any forward trajectory on `[0, ∞)` starting in the positive orthant stays positive
   (`pos_of_pos_zero`) and bounded (`bounded_of_isComplexBalanced`), via the pseudo-Helmholtz
   Lyapunov function `pseudoHelmholtz`. Moreover, every positive initial state admits a global
   positive forward solution (`exists_global_solution_of_isComplexBalanced`).
3. **Boundary repulsion / persistence** (`persistent_of_hasSingleLinkageClass`,
   `no_boundary_clusterPt_of_hasSingleLinkageClass`): when `N` has a single linkage class, every
   global forward trajectory starting in the positive orthant stays uniformly bounded away from
   `∂ ℝ_{≥ 0}^S` and has no boundary `ω`-limit points.
4. **Global Attractor Conjecture, single linkage class**
   (`tendsto_equilibrium_of_hasSingleLinkageClass`, `globalAttractor_of_hasSingleLinkageClass`):
   every forward trajectory starting at `x₀ > 0` converges as `t → ∞` to the unique positive
   complex-balanced equilibrium in the stoichiometric compatibility class `(x₀ + 𝒮) ∩ ℝ_{> 0}^S`.

## Proof architecture

The boundary-repulsion proof combines three ingredients:
* A stoichiometric log-gap lower bound: along any point `x ∈ (0, M]^S` in the compatibility class
  of a positive equilibrium `c*`, the nonnegative sum
  `∑_s (x_s - c*_s)(log x_s - log c*_s) = (x - c*) ⬝ᵥ (log x - log c*)` blows up as
  `min_s x_s → 0⁺`, forcing the spread `max_y log ψ_y(x) - min_y log ψ_y(x)` of relative complex
  monomials `ψ_y(x) = ∏_s (x_s / c*_s)^{y_s}` to blow up.
* A path-dissipation estimate: strong connectivity of the single linkage class connects the
  maximal complex `y_max` to the minimal complex `y_min` by a directed walk of length at most
  `|N.complexes|`. Along this walk, the Horn–Jackson dissipation `-helmholtzRate k c* x` grows
  arbitrarily large relative to `M(x) = max_y ψ_y(x)` (and hence relative to `‖massActionField‖`)
  whenever `min_s x_s` is sufficiently small.
* Nested-scale induction with the `C¹` capped barrier
  `F_ε(x) = ∑_s ψ_ε(x_s)`, where `ψ_ε(u) = u log(u / ε) - u + ε` for `u ≤ ε` and `0` for `u ≥ ε`:
  since `|ψ'_ε(x_s) - (log x_s - log c*_s)|` is uniformly bounded on `(0, M]`, `F_ε` is
  nonincreasing whenever `min_s x_s ≤ δ(ε)`. Inducting over `|S|` nested scales rules out
  `m, m - 1, …, 1` species being simultaneously small, yielding a uniform lower bound `δ > 0`.

## References

* D. F. Anderson, "A proof of the global attractor conjecture in the single linkage class case",
  SIAM J. Appl. Math. 71 (2011), 1487–1508.
* F. Horn and R. Jackson, "General mass action kinetics", Arch. Rational Mech. Anal. 47 (1972),
  81–116.
* M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer (2019).
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Finset Set Filter
open scoped Topology NNReal

namespace Domains.Biology.Dynamics.AndersonSingleLinkageGAC

/-! ### Section 1: Single linkage class and weak reversibility -/

/-- A reaction network has a **single linkage class** if its undirected reaction graph on
`N.complexes` is connected (nonempty and all complexes mutually reachable). -/
def HasSingleLinkageClass {S ρ : Type*} (N : ReactionNetwork S ρ) : Prop :=
  N.linkageGraph.Connected

/-- For a network with finitely many reactions, having a single linkage class is equivalent to
`N.numLinkageClasses = 1`. -/
theorem hasSingleLinkageClass_iff_numLinkageClasses_eq_one {S ρ : Type*} [Finite ρ]
    (N : ReactionNetwork S ρ) :
    HasSingleLinkageClass N ↔ N.numLinkageClasses = 1 := by
  constructor
  · intro h
    have : Nonempty N.complexes := h.nonempty
    have : Subsingleton N.linkageGraph.ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | h y => exact SimpleGraph.ConnectedComponent.eq.2 (h.preconnected x y)
    rw [ReactionNetwork.numLinkageClasses]
    exact Nat.card_unique
  · intro h
    rw [ReactionNetwork.numLinkageClasses] at h
    have hsurj : Function.Surjective N.linkageGraph.connectedComponentMk := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h x => exact ⟨x, rfl⟩
    have : Finite N.linkageGraph.ConnectedComponent :=
      Finite.of_surjective N.linkageGraph.connectedComponentMk hsurj
    have hne : Nonempty N.linkageGraph.ConnectedComponent := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      rw [Nat.card_of_isEmpty] at h
      exact zero_ne_one h
    obtain ⟨c₀⟩ := hne
    have hsub : Subsingleton N.linkageGraph.ConnectedComponent :=
      (Nat.card_eq_one_iff_unique.mp h).1
    have hneC : Nonempty N.complexes := by
      induction c₀ using SimpleGraph.ConnectedComponent.ind with
      | h x => exact ⟨x⟩
    exact ⟨fun x y => SimpleGraph.ConnectedComponent.eq.1 (Subsingleton.elim _ _)⟩

/-- **Complex balance implies weak reversibility.** If a mass-action network with positive rate
constants `k` has a positive complex-balanced state `c*`, then the network is weakly reversible:
every reaction `src r → prod r` lies on a directed reaction cycle. -/
theorem isWeaklyReversible_of_isComplexBalanced {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar) :
    N.IsWeaklyReversible := by
  classical
  intro r₀
  let P : (S → ℕ) → Prop := Relation.ReflTransGen N.Reacts (N.prod r₀)
  let g : (S → ℕ) → ℝ := fun z => if P z then 1 else 0
  have hsum := N.sum_rate_mul_prod_eq hcb g
  have hzero : ∑ r, N.rate k cstar r * (g (N.prod r) - g (N.src r)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hsum
  have hrate (r : ρ) : 0 < N.rate k cstar r :=
    mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hcstar s) _)
  have hnonneg (r : ρ) : 0 ≤ N.rate k cstar r * (g (N.prod r) - g (N.src r)) := by
    refine mul_nonneg (hrate r).le ?_
    dsimp [g]
    by_cases hs : P (N.src r)
    · have hp : P (N.prod r) := hs.tail ⟨r, rfl, rfl⟩
      simp [hs, hp]
    · simp only [hs, ite_false, sub_zero]
      split_ifs <;> norm_num
  have hr₀ := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hnonneg r).mp hzero r₀
    (Finset.mem_univ r₀)
  have hdiff : g (N.prod r₀) - g (N.src r₀) = 0 :=
    (mul_eq_zero.mp hr₀).resolve_left (hrate r₀).ne'
  have hprod : g (N.prod r₀) = 1 := by simp [g, P, Relation.ReflTransGen.refl]
  rw [hprod, sub_eq_zero] at hdiff
  by_contra hnot
  have hsrc : g (N.src r₀) = 0 := by simp [g, P, hnot]
  rw [hsrc] at hdiff
  exact one_ne_zero hdiff

/-- In a single-linkage-class complex-balanced network with positive rate constants, every complex
reaches every other complex by a directed reaction path. -/
theorem stronglyConnected_of_hasSingleLinkageClass_of_isComplexBalanced {S ρ : Type*}
    [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) :
    ∀ y y', y ∈ N.complexes → y' ∈ N.complexes → Relation.ReflTransGen N.Reacts y y' := by
  intro y y' hy hy'
  have hwr := isWeaklyReversible_of_isComplexBalanced N hk hcstar hcb
  exact hwr.reflTransGen_iff_reachable.2 (hslc.preconnected ⟨y, hy⟩ ⟨y', hy'⟩)

/-! ### Section 2: Positivity, boundedness, and global existence -/

/-- Shifted Horn–Jackson energy `E(a, z) = G(a, z) - G(a, a) ≥ 0`. -/
private noncomputable def energy {S : Type*} [Fintype S] (a z : S → ℝ) : ℝ :=
  pseudoHelmholtz a z - pseudoHelmholtz a a

private theorem energy_eq_sum {S : Type*} [Fintype S] (a z : S → ℝ) :
    energy a z = ∑ s, (z s * (Real.log (z s) - Real.log (a s) - 1) + a s) := by
  simp only [energy, pseudoHelmholtz, sub_self, zero_sub, mul_neg, mul_one,
    Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_add_distrib]

private theorem scalar_energy_nonneg {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    0 ≤ z * (Real.log z - Real.log a - 1) + a := by
  have h := Real.self_sub_one_le_mul_log (x := z / a) (by positivity)
  rw [Real.log_div hz.ne' ha.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h ha.le
  field_simp at hm
  nlinarith

private theorem energy_nonneg {S : Type*} [Fintype S] {a z : S → ℝ}
    (ha : ∀ s, 0 < a s) (hz : ∀ s, 0 < z s) : 0 ≤ energy a z := by
  rw [energy_eq_sum]
  exact Finset.sum_nonneg fun s _ => scalar_energy_nonneg (ha s) (hz s)

/-- Coercivity of each scalar Horn–Jackson summand: `z ≤ e² a + (z(log z - log a - 1) + a)`. -/
private theorem le_exp_two_mul_add_scalar_energy {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    z ≤ Real.exp 2 * a + (z * (Real.log z - Real.log a - 1) + a) := by
  have hnn := scalar_energy_nonneg ha hz
  rcases le_or_gt z (Real.exp 2 * a) with hle | hgt
  · linarith
  · have hlog : Real.log (Real.exp 2 * a) < Real.log z :=
      Real.log_lt_log (by positivity) hgt
    rw [Real.log_mul (Real.exp_pos 2).ne' ha.ne', Real.log_exp] at hlog
    have h1 : 1 ≤ Real.log z - Real.log a - 1 := by linarith
    have h2 : z ≤ z * (Real.log z - Real.log a - 1) := by nlinarith
    have h3 : 0 ≤ Real.exp 2 * a := by positivity
    linarith

/-- Coordinatewise upper bound from the Horn–Jackson energy. -/
private theorem coord_le_of_energy {S : Type*} [Fintype S] {a z : S → ℝ}
    (ha : ∀ s, 0 < a s) (hz : ∀ s, 0 < z s) (s : S) :
    z s ≤ Real.exp 2 * a s + energy a z := by
  have hterm : z s * (Real.log (z s) - Real.log (a s) - 1) + a s ≤ energy a z := by
    rw [energy_eq_sum]
    exact Finset.single_le_sum (fun s' _ => scalar_energy_nonneg (ha s') (hz s'))
      (Finset.mem_univ s)
  linarith [le_exp_two_mul_add_scalar_energy (ha s) (hz s)]

/-- On a nonnegative bounded box `[0, B]^S`, each species coordinate of the mass-action field
satisfies `f_s(z) ≥ -L * z_s` for a uniform constant `L ≥ 0`. -/
private theorem massActionField_ge_neg_mul {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r) {B : ℝ} (hB : 1 ≤ B) :
    ∃ L ≥ 0, ∀ z : S → ℝ, (∀ s, 0 ≤ z s ∧ z s ≤ B) →
      ∀ s, -L * z s ≤ N.massActionField k z s := by
  classical
  let L : ℝ := ∑ r : ρ, k r * (∑ s : S, (N.src r s : ℝ)) * B ^ (∑ s : S, N.src r s)
  have hL : 0 ≤ L := Finset.sum_nonneg fun r _ => by
    have h1 : 0 ≤ ∑ s : S, (N.src r s : ℝ) := Finset.sum_nonneg fun s _ => Nat.cast_nonneg _
    have h2 : 0 ≤ B ^ (∑ s : S, N.src r s) := pow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg (hk r) h1) h2
  refine ⟨L, hL, fun z hz s => ?_⟩
  simp only [massActionField, L, neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  have hprod_nn : 0 ≤ ∏ s', z s' ^ N.src r s' :=
    Finset.prod_nonneg fun s' _ => pow_nonneg (hz s').1 _
  by_cases hsrc : N.src r s = 0
  · have hterm_nn : 0 ≤ k r * (∏ s', z s' ^ N.src r s') * ((N.prod r s : ℝ) - N.src r s) := by
      rw [hsrc, Nat.cast_zero, sub_zero]
      exact mul_nonneg (mul_nonneg (hk r) hprod_nn) (Nat.cast_nonneg _)
    have hneg : -(k r * (∑ s', (N.src r s' : ℝ)) * B ^ (∑ s', N.src r s') * z s) ≤ 0 := by
      rw [neg_nonpos]
      have h1 : 0 ≤ ∑ s', (N.src r s' : ℝ) := Finset.sum_nonneg fun s' _ => Nat.cast_nonneg _
      have h2 : 0 ≤ B ^ (∑ s', N.src r s') := pow_nonneg (by linarith) _
      exact mul_nonneg (mul_nonneg (mul_nonneg (hk r) h1) h2) (hz s).1
    linarith
  · have hpos : 1 ≤ N.src r s := Nat.one_le_iff_ne_zero.mpr hsrc
    have hsplit : ∏ s', z s' ^ N.src r s' =
        z s * (z s ^ (N.src r s - 1) * ∏ s' ∈ univ.erase s, z s' ^ N.src r s') := by
      rw [← Finset.mul_prod_erase univ (fun s' => z s' ^ N.src r s') (Finset.mem_univ s)]
      have hpow : z s ^ N.src r s = z s * z s ^ (N.src r s - 1) := by
        conv_lhs => rw [← Nat.add_sub_cancel' hpos]
        rw [pow_add, pow_one]
      rw [hpow, mul_assoc]
    have hrest_le : z s ^ (N.src r s - 1) * ∏ s' ∈ univ.erase s, z s' ^ N.src r s' ≤
        B ^ (∑ s', N.src r s') := by
      have h1 : z s ^ (N.src r s - 1) ≤ B ^ (N.src r s) :=
        (pow_le_pow_left₀ (hz s).1 (hz s).2 _).trans (pow_le_pow_right₀ hB (Nat.sub_le _ _))
      have h2 : ∏ s' ∈ univ.erase s, z s' ^ N.src r s' ≤
          ∏ s' ∈ univ.erase s, B ^ N.src r s' := by
        induction (univ.erase s) using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (pow_le_pow_left₀ (hz a).1 (hz a).2 _) ih
            (Finset.prod_nonneg fun s' _ => pow_nonneg (hz s').1 _)
            (pow_nonneg (by linarith) _)
      have h3 : B ^ N.src r s * ∏ s' ∈ univ.erase s, B ^ N.src r s' =
          ∏ s', B ^ N.src r s' :=
        Finset.mul_prod_erase univ (fun s' => B ^ N.src r s') (Finset.mem_univ s)
      calc
        z s ^ (N.src r s - 1) * ∏ s' ∈ univ.erase s, z s' ^ N.src r s'
            ≤ B ^ N.src r s * ∏ s' ∈ univ.erase s, B ^ N.src r s' :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => pow_nonneg (hz s').1 _)
            (pow_nonneg (by linarith) _)
        _ = ∏ s', B ^ N.src r s' := h3
        _ = B ^ (∑ s', N.src r s') := by rw [Finset.prod_pow_eq_pow_sum]
    have hprod_le : ∏ s', z s' ^ N.src r s' ≤ B ^ (∑ s', N.src r s') * z s := by
      rw [hsplit, mul_comm (B ^ _)]
      exact mul_le_mul_of_nonneg_left hrest_le (hz s).1
    have hsrc_le : (N.src r s : ℝ) ≤ ∑ s', (N.src r s' : ℝ) :=
      Finset.single_le_sum (fun s' _ => Nat.cast_nonneg _) (Finset.mem_univ s)
    have hprod_cast : -(N.src r s : ℝ) ≤ (N.prod r s : ℝ) - N.src r s := by
      linarith [Nat.cast_nonneg (α := ℝ) (N.prod r s)]
    have hstep1 : -(k r * (∏ s', z s' ^ N.src r s') * (N.src r s : ℝ)) ≤
        k r * (∏ s', z s' ^ N.src r s') * ((N.prod r s : ℝ) - N.src r s) := by
      have hkrp : 0 ≤ k r * ∏ s', z s' ^ N.src r s' := mul_nonneg (hk r) hprod_nn
      nlinarith
    have hstep2 : k r * (∏ s', z s' ^ N.src r s') * (N.src r s : ℝ) ≤
        k r * (∑ s', (N.src r s' : ℝ)) * B ^ (∑ s', N.src r s') * z s := by
      have ha : k r * (∏ s', z s' ^ N.src r s') * (N.src r s : ℝ) ≤
          k r * (B ^ (∑ s', N.src r s') * z s) * (∑ s', (N.src r s' : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (hk r)) hsrc_le
          (Nat.cast_nonneg _) (mul_nonneg (hk r) (mul_nonneg (pow_nonneg (by linarith) _) (hz s).1))
      linarith
    linarith

/-- On a compact interval `[0, τ]`, a nonnegative mass-action solution starting strictly positive
stays strictly positive at `τ`. -/
private theorem pos_at_end_of_nonneg_Icc {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r)
    {x : ℝ → S → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hx : ∀ t ∈ Icc 0 τ, HasDerivAt x (N.massActionField k (x t)) t)
    (hnn : ∀ t ∈ Icc 0 τ, ∀ s, 0 ≤ x t s) (hx0 : ∀ s, 0 < x 0 s) (s : S) :
    0 < x τ s := by
  have hcont : ContinuousOn x (Icc 0 τ) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B : ℝ := max C 1
  have hB : 1 ≤ B := le_max_right C 1
  have hbox (t : ℝ) (ht : t ∈ Icc 0 τ) (s' : S) : 0 ≤ x t s' ∧ x t s' ≤ B := by
    refine ⟨hnn t ht s', ?_⟩
    have h1 := (norm_le_pi_norm (x t) s').trans (hC t ht)
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left C 1))
  obtain ⟨L, _, hL⟩ := massActionField_ge_neg_mul N hk hB
  let h : ℝ → ℝ := fun t => Real.exp (L * t) * x t s
  have hder : ∀ t ∈ Icc 0 τ,
      HasDerivAt h (Real.exp (L * t) * (N.massActionField k (x t) s + L * x t s)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u => Real.exp (L * u)) (Real.exp (L * t) * L) t := by
      have := ((hasDerivAt_id t).const_mul L).exp
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun u => x u s) (N.massActionField k (x t) s) t :=
      hasDerivAt_pi.mp (hx t ht) s
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn h (Icc 0 τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Icc 0 τ := interior_subset ht
      rw [(hder t hmem).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hL (x t) (hbox t hmem) s])
  have hle : h 0 ≤ h τ := hmono ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
  have h0 : 0 < h 0 := by simpa [h] using hx0 s
  have hpos : 0 < Real.exp (L * τ) * x τ s := h0.trans_le hle
  exact pos_of_mul_pos_right hpos (Real.exp_pos _).le

/-- Continuity of a finite pointwise infimum on a set. -/
private theorem continuousOn_finset_inf' {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {s : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => t.inf' ht fun i => f i x) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a u ha hu ih =>
    have h1 : ContinuousOn (f a) s := hf a (Finset.mem_cons_self a u)
    have h2 : ContinuousOn (fun x => u.inf' hu fun i => f i x) s :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x => (cons a u ha).inf' (cons_nonempty _) fun i => f i x) =
        fun x => f a x ⊓ u.inf' hu fun i => f i x :=
      funext fun x => Finset.inf'_cons hu (fun i => f i x)
    rw [heq]
    exact h1.inf h2

/-- **Forward invariance of the positive orthant.** Every mass-action solution on `[0, ∞)` with
nonnegative rate constants starting in the positive orthant stays strictly positive for all
`t ≥ 0`. -/
theorem pos_of_pos_zero {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∀ t, 0 ≤ t → ∀ s, 0 < x t s := by
  by_cases hS : IsEmpty S
  · intro _ _ s; exact isEmptyElim s
  have : Nonempty S := not_isEmpty_iff.mp hS
  intro T hT
  by_contra hbad
  push Not at hbad
  obtain ⟨s_bad, hs_bad⟩ := hbad
  let g : ℝ → ℝ := fun t => univ.inf' univ_nonempty fun s => x t s
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hci : ∀ s ∈ (univ : Finset S), ContinuousOn (fun t => x t s) (Icc 0 T) :=
      fun s _ t ht => (hasDerivAt_pi.mp (hx t ht.1) s).continuousAt.continuousWithinAt
    exact continuousOn_finset_inf' univ_nonempty hci
  have hg0 : 0 < g 0 := (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ => hx0 s
  have hgT : g T ≤ 0 := (Finset.inf'_le (fun s => x T s) (Finset.mem_univ s_bad)).trans hs_bad
  obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc' hT hg_cont ⟨hgT, hg0.le⟩
  let K := Icc 0 T ∩ g ⁻¹' {0}
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨τ, hτ, hmin⟩ := hK.exists_isMinOn ⟨u, hu, hueq⟩ continuousOn_id
  have hτ0 : 0 ≤ τ := hτ.1.1
  have hτT : τ ≤ T := hτ.1.2
  have hτg : g τ = 0 := hτ.2
  have hnn : ∀ t ∈ Icc 0 τ, ∀ s, 0 ≤ x t s := by
    intro t ht s
    suffices 0 ≤ g t from this.trans (Finset.inf'_le (fun s' => x t s') (Finset.mem_univ s))
    by_contra hneg
    push Not at hneg
    obtain ⟨v, hv, hveq⟩ := intermediate_value_Icc' ht.1
      (hg_cont.mono (Icc_subset_Icc le_rfl (ht.2.trans hτT))) ⟨hneg.le, hg0.le⟩
    have hvlt : v < t := lt_of_le_of_ne hv.2 fun h => by rw [h] at hveq; linarith
    have hm : τ ≤ v := hmin ⟨⟨hv.1, hv.2.trans (ht.2.trans hτT)⟩, hveq⟩
    linarith [ht.2]
  have hposτ : ∀ s, 0 < x τ s :=
    pos_at_end_of_nonneg_Icc N hk hτ0 (fun t ht => hx t ht.1) hnn hx0
  have hgτ_pos : 0 < g τ := (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ => hposτ s
  linarith

/-- **Boundedness of positive complex-balanced trajectories.** Along any forward solution of a
complex-balanced mass-action system with positive rate constants starting in the positive orthant,
all species concentrations remain positive and uniformly bounded above on `[0, ∞)`. -/
theorem bounded_of_isComplexBalanced {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ M > 0, ∀ t, 0 ≤ t → ∀ s, 0 < x t s ∧ x t s ≤ M := by
  have hpos := pos_of_pos_zero N (fun r => (hk r).le) hx hx0
  have hanti := N.antitoneOn_pseudoHelmholtz hk hcstar hcb hx hpos
  let M : ℝ := 1 + Real.exp 2 * (∑ s, cstar s) + energy cstar (x 0)
  have hM : 0 < M := by
    have h1 : 0 ≤ ∑ s, cstar s := Finset.sum_nonneg fun s _ => (hcstar s).le
    have h2 : 0 ≤ energy cstar (x 0) := energy_nonneg hcstar hx0
    have h3 : 0 ≤ Real.exp 2 * (∑ s, cstar s) := mul_nonneg (Real.exp_pos 2).le h1
    dsimp [M]; linarith
  refine ⟨M, hM, fun t ht s => ⟨hpos t ht s, ?_⟩⟩
  have hE : energy cstar (x t) ≤ energy cstar (x 0) :=
    sub_le_sub_right (hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht) _
  have hcs : cstar s ≤ ∑ s', cstar s' :=
    Finset.single_le_sum (fun s' _ => (hcstar s').le) (Finset.mem_univ s)
  have h1 := coord_le_of_energy hcstar (hpos t ht) s
  have h2 : Real.exp 2 * cstar s ≤ Real.exp 2 * ∑ s', cstar s' :=
    mul_le_mul_of_nonneg_left hcs (Real.exp_pos 2).le
  dsimp [M]; linarith

private noncomputable def clipBox {S : Type*} (M : ℝ) (z : S → ℝ) : S → ℝ :=
  fun s => max 0 (min M (z s))

private theorem clipBox_mem {S : Type*} {M : ℝ} (hM : 0 ≤ M) (z : S → ℝ) (s : S) :
    0 ≤ clipBox M z s ∧ clipBox M z s ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

private theorem clipBox_eq_self {S : Type*} {M : ℝ} {z : S → ℝ}
    (hz : ∀ s, 0 ≤ z s ∧ z s ≤ M) : clipBox M z = z := by
  ext s
  dsimp [clipBox]
  rw [min_eq_right (hz s).2, max_eq_right (hz s).1]

private theorem clipBox_lipschitz {S : Type*} [Fintype S] (M : ℝ) :
    LipschitzWith 1 (clipBox (S := S) M) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (z - w))).mpr
  intro s
  have heval : LipschitzWith 1 (fun u : S → ℝ => u s) := LipschitzWith.eval s
  have h := (heval.const_min M).const_max 0
  simpa [clipBox] using h.norm_sub_le z w

/-- **Global forward existence from every positive state.** For any complex-balanced mass-action
system with positive rate constants, every positive initial state `x₀ > 0` starts a global
positive forward solution on `[0, ∞)` with two-sided derivatives at every `t ≥ 0`. -/
theorem exists_global_solution_of_isComplexBalanced {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ x : ℝ → S → ℝ, x 0 = x₀ ∧ (∀ t, 0 ≤ t → ∀ s, 0 < x t s) ∧
      ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t := by
  by_cases hS : IsEmpty S
  · refine ⟨fun _ => x₀, rfl, fun _ _ s => isEmptyElim s, fun t _ => ?_⟩
    have h0 : N.massActionField k x₀ = 0 := funext fun s => isEmptyElim s
    rw [h0]; exact hasDerivAt_const t x₀
  have : Nonempty S := not_isEmpty_iff.mp hS
  let M : ℝ := 1 + Real.exp 2 * (∑ s, cstar s) + energy cstar x₀
  have hM : 0 < M := by
    have h1 : 0 ≤ ∑ s, cstar s := Finset.sum_nonneg fun s _ => (hcstar s).le
    have h2 : 0 ≤ energy cstar x₀ := energy_nonneg hcstar hx₀
    have h3 : 0 ≤ Real.exp 2 * (∑ s, cstar s) := mul_nonneg (Real.exp_pos 2).le h1
    dsimp [M]; linarith
  have hx₀_lt : ∀ s, x₀ s < M := by
    intro s
    have h1 := coord_le_of_energy hcstar hx₀ s
    have hcs : cstar s ≤ ∑ s', cstar s' :=
      Finset.single_le_sum (fun s' _ => (hcstar s').le) (Finset.mem_univ s)
    have h2 : Real.exp 2 * cstar s ≤ Real.exp 2 * ∑ s', cstar s' :=
      mul_le_mul_of_nonneg_left hcs (Real.exp_pos 2).le
    dsimp [M]; linarith
  obtain ⟨K, hK⟩ := (N.massActionField_contDiff k).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0 : S → ℝ) (fun _ => M))
    (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => M))
  let g := N.massActionField k ∘ clipBox M
  have hgLip : LipschitzWith K g := by
    have h := hK.comp (clipBox_lipschitz (S := S) M).lipschitzOnWith (s := Set.univ)
      (fun z _ => ⟨fun s => (clipBox_mem hM.le z s).1, fun s => (clipBox_mem hM.le z s).2⟩)
    simpa only [mul_one, lipschitzOnWith_univ] using h
  obtain ⟨x, ⟨hx0, hx⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 x₀ K (hgLip.continuous.comp continuous_snd) fun _ => hgLip
  have hin : ∀ t, 0 ≤ t → ∀ s, 0 < x t s ∧ x t s < M := by
    intro T hT
    by_contra hbad
    push Not at hbad
    let m : ℝ → ℝ := fun t => univ.inf' univ_nonempty fun s => min (x t s) (M - x t s)
    have hm_cont : ContinuousOn m (Icc 0 T) := by
      refine continuousOn_finset_inf' univ_nonempty fun s _ t _ => ?_
      have hc : ContinuousAt (fun u => x u s) t := (hasDerivAt_pi.mp (hx t) s).continuousAt
      exact (ContinuousAt.inf hc (continuousAt_const.sub hc)).continuousWithinAt
    have hm0 : 0 < m 0 := (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ => by
      rw [hx0]; exact lt_min (hx₀ s) (sub_pos.mpr (hx₀_lt s))
    obtain ⟨s_bad, hs_bad⟩ := hbad
    have hmT : m T ≤ 0 := by
      refine (Finset.inf'_le (fun s => min (x T s) (M - x T s)) (Finset.mem_univ s_bad)).trans ?_
      by_cases hpos : 0 < x T s_bad
      · exact (min_le_right _ _).trans (sub_nonpos.mpr (hs_bad hpos))
      · exact (min_le_left _ _).trans (not_lt.mp hpos)
    obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc' hT hm_cont ⟨hmT, hm0.le⟩
    let Cset := Icc 0 T ∩ m ⁻¹' {0}
    have hCset : IsCompact Cset :=
      isCompact_Icc.of_isClosed_subset
        (hm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    obtain ⟨τ, hτ, hmin⟩ := hCset.exists_isMinOn ⟨u, hu, hueq⟩ continuousOn_id
    have hτ0 : 0 ≤ τ := hτ.1.1
    have hτT : τ ≤ T := hτ.1.2
    have hτm : m τ = 0 := hτ.2
    have hbox : ∀ t ∈ Icc 0 τ, ∀ s, 0 ≤ x t s ∧ x t s ≤ M := by
      intro t ht s
      have hmt : 0 ≤ m t := by
        by_contra hneg
        push Not at hneg
        obtain ⟨v, hv, hveq⟩ := intermediate_value_Icc' ht.1
          (hm_cont.mono (Icc_subset_Icc le_rfl (ht.2.trans hτT))) ⟨hneg.le, hm0.le⟩
        have hvlt : v < t := lt_of_le_of_ne hv.2 fun h => by rw [h] at hveq; linarith
        have hm' : τ ≤ v := hmin ⟨⟨hv.1, hv.2.trans (ht.2.trans hτT)⟩, hveq⟩
        linarith [ht.2]
      have hmin_s := hmt.trans (Finset.inf'_le (fun s' => min (x t s') (M - x t s'))
        (Finset.mem_univ s))
      exact ⟨hmin_s.trans (min_le_left _ _), by linarith [hmin_s.trans (min_le_right _ _)]⟩
    have hxIcc : ∀ t ∈ Icc 0 τ, HasDerivAt x (N.massActionField k (x t)) t := by
      intro t ht
      have hclip : g (x t) = N.massActionField k (x t) := by
        dsimp [g]; rw [clipBox_eq_self (hbox t ht)]
      simpa only [hclip] using hx t
    have hposIcc : ∀ t ∈ Icc 0 τ, ∀ s, 0 < x t s := fun t ht =>
      pos_at_end_of_nonneg_Icc N (fun r => (hk r).le) ht.1
        (fun v hv => hxIcc v ⟨hv.1, hv.2.trans ht.2⟩)
        (fun v hv s => (hbox v ⟨hv.1, hv.2.trans ht.2⟩ s).1) (by simpa [hx0] using hx₀)
    have hderE : ∀ t ∈ Icc 0 τ,
        HasDerivAt (fun v => energy cstar (x v)) (N.helmholtzRate k cstar (x t)) t :=
      fun t ht => (N.hasDerivAt_pseudoHelmholtz cstar (hxIcc t ht) (hposIcc t ht)).sub_const _
    have hmonoE : AntitoneOn (fun t => energy cstar (x t)) (Icc 0 τ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        (fun t ht => (hderE t ht).continuousAt.continuousWithinAt)
      · exact fun t ht => (hderE t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hderE t (interior_subset ht)).deriv]
        exact N.helmholtzRate_nonpos hk hcstar hcb (hposIcc t (interior_subset ht))
    have hEτ : energy cstar (x τ) ≤ energy cstar x₀ := by
      simpa [hx0] using hmonoE ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
    have hltM : ∀ s, x τ s < M := by
      intro s
      have h1 := coord_le_of_energy hcstar (hposIcc τ ⟨hτ0, le_rfl⟩) s
      have hcs : cstar s ≤ ∑ s', cstar s' :=
        Finset.single_le_sum (fun s' _ => (hcstar s').le) (Finset.mem_univ s)
      have h2 : Real.exp 2 * cstar s ≤ Real.exp 2 * ∑ s', cstar s' :=
        mul_le_mul_of_nonneg_left hcs (Real.exp_pos 2).le
      dsimp [M]; linarith
    have hmτ_pos : 0 < m τ := (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ =>
      lt_min (hposIcc τ ⟨hτ0, le_rfl⟩ s) (sub_pos.mpr (hltM s))
    linarith
  refine ⟨x, hx0, fun t ht s => (hin t ht s).1, fun t ht => ?_⟩
  have hclip : g (x t) = N.massActionField k (x t) := by
    dsimp [g]
    exact congrArg (N.massActionField k)
      (clipBox_eq_self fun s => ⟨(hin t ht s).1.le, (hin t ht s).2.le⟩)
  simpa only [hclip] using hx t

/-! ### Section 3: Stoichiometric compatibility and log-gap lower bound -/

/-- Solutions remain inside the stoichiometric compatibility class of their initial state. -/
private theorem solution_sub_mem {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) : x t - x 0 ∈ N.stoichiometricSubspace := by
  let W := N.stoichiometricSubspace
  let : NormedAddCommGroup ((S → ℝ) ⧸ W) :=
    Submodule.Quotient.normedAddCommGroup (S := W) (hS := W.isClosed_of_finiteDimensional)
  let q := W.mkQ.toContinuousLinearMap
  have hd (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun v => q (x v)) (q (N.massActionField k (x u))) u :=
    q.hasFDerivAt.comp_hasDerivAt u (hx u hu)
  have hz (u : ℝ) : q (N.massActionField k (x u)) = 0 := by
    change W.mkQ (N.massActionField k (x u)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact N.massActionField_mem k (x u)
  have hd0 (u : ℝ) (hu : 0 ≤ u) := (hd u hu).congr_deriv (hz u)
  have he : q (x t) = q (x 0) :=
    eq_of_has_deriv_right_eq
      (fun u hu => (hd0 u hu.1).hasDerivWithinAt)
      (fun u _ => (hasDerivAt_const u (q (x 0))).hasDerivWithinAt)
      (fun u hu => (hd0 u hu.1).continuousAt.continuousWithinAt)
      continuousOn_const rfl t ⟨ht, le_rfl⟩
  have hz : W.mkQ (x t - x 0) = 0 := by
    change q (x t - x 0) = 0
    rw [map_sub, he, sub_self]
  rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hz

/-- The reaction vector `prod r - src r : S → ℝ`. -/
private def reactionVec {S ρ : Type*} (N : ReactionNetwork S ρ) (r : ρ) : S → ℝ :=
  fun s => (N.prod r s : ℝ) - N.src r s

/-- Every vector in `N.stoichiometricSubspace` is a linear combination of the reaction vectors
with coefficients bounded by a fixed multiple of its norm. -/
private theorem exists_bounded_stoichiometric_coeffs {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) :
    ∃ C ≥ (0 : ℝ), ∀ w ∈ N.stoichiometricSubspace,
      ∃ β : ρ → ℝ, w = ∑ r, β r • reactionVec N r ∧ ∀ r, |β r| ≤ C * ‖w‖ := by
  classical
  let L : (ρ → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun β => ∑ r, β r • reactionVec N r
      map_add' := fun β γ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c β => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hmem : ∀ β, L β ∈ N.stoichiometricSubspace := fun β =>
    N.stoichiometricSubspace.sum_mem fun r _ =>
      N.stoichiometricSubspace.smul_mem (β r) (Submodule.subset_span ⟨r, rfl⟩)
  let L' : (ρ → ℝ) →ₗ[ℝ] N.stoichiometricSubspace :=
    L.codRestrict N.stoichiometricSubspace hmem
  have hsurj : Function.Surjective L' := by
    rintro ⟨w, hw⟩
    suffices w ∈ LinearMap.range L by
      obtain ⟨β, hβ⟩ := this
      exact ⟨β, Subtype.ext hβ⟩
    have hle : N.stoichiometricSubspace ≤ LinearMap.range L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      refine ⟨(Pi.single r (1 : ℝ) : ρ → ℝ), ?_⟩
      change ∑ q, (Pi.single r (1 : ℝ) : ρ → ℝ) q • reactionVec N q = reactionVec N r
      rw [Finset.sum_eq_single r (fun q _ hq => by simp [Pi.single_eq_of_ne hq])
        (fun h => absurd (Finset.mem_univ r) h)]
      simp
    exact hle hw
  obtain ⟨T, hT⟩ := L'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let Tc : N.stoichiometricSubspace →L[ℝ] (ρ → ℝ) := T.toContinuousLinearMap
  refine ⟨‖Tc‖, norm_nonneg Tc, fun w hw => ⟨T ⟨w, hw⟩, ?_, fun r => ?_⟩⟩
  · have h := congrArg (fun f => (f ⟨w, hw⟩ : S → ℝ)) hT
    exact h.symm
  · have h1 : |T ⟨w, hw⟩ r| ≤ ‖T ⟨w, hw⟩‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (T ⟨w, hw⟩) r
    have h2 : ‖Tc ⟨w, hw⟩‖ ≤ ‖Tc‖ * ‖(⟨w, hw⟩ : N.stoichiometricSubspace)‖ := Tc.le_opNorm _
    exact h1.trans h2

/-- Pairing `∑_s z_s μ_s` of a complex `z` with a real vector `μ`. -/
private noncomputable def pairing {S : Type*} [Fintype S] (μ : S → ℝ) (z : S → ℕ) : ℝ :=
  ∑ s, (z s : ℝ) * μ s

private theorem dotProduct_reactionVec {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ)
    (μ : S → ℝ) (r : ρ) :
    reactionVec N r ⬝ᵥ μ = pairing μ (N.prod r) - pairing μ (N.src r) := by
  simp only [dotProduct, reactionVec, pairing, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Stoichiometric log-gap bound.** For positive `x ≤ M` in the stoichiometric compatibility
class of a positive `c*`, the nonnegative quantity `(x_s - c*_s)(log x_s - log c*_s)` is
controlled by the maximal reaction log-monomial jump `|pairing (log x - log c*) (prod r) - …|`. -/
private theorem stoichiometric_log_gap {S ρ : Type*} [Fintype S] [Finite ρ]
    (N : ReactionNetwork S ρ) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) {M : ℝ} (hM : 0 < M) :
    ∃ C ≥ (0 : ℝ), ∀ x : S → ℝ, (∀ s, 0 < x s ∧ x s ≤ M) →
      x - cstar ∈ N.stoichiometricSubspace →
      ∀ s₀ : S, ∀ D ≥ (0 : ℝ),
        (∀ r : ρ, |pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.prod r) -
          pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.src r)| ≤ D) →
        (x s₀ - cstar s₀) * (Real.log (x s₀) - Real.log (cstar s₀)) ≤ C * D := by
  let := Fintype.ofFinite ρ
  obtain ⟨C₀, hC₀, hcoeffs⟩ := exists_bounded_stoichiometric_coeffs N
  let B : ℝ := M + ‖cstar‖
  have hB : 0 ≤ B := add_nonneg hM.le (norm_nonneg cstar)
  let C : ℝ := (Fintype.card ρ : ℝ) * (C₀ * B)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun x hx hclass s₀ D hD hjump => ?_⟩
  set μ : S → ℝ := fun s => Real.log (x s) - Real.log (cstar s)
  have hterm_nn : ∀ s ∈ (univ : Finset S), 0 ≤ (x s - cstar s) * μ s := by
    intro s _
    rcases le_total (x s) (cstar s) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (Real.log_le_log (hx s).1 h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.log_le_log (hcstar s) h))
  have hsingle : (x s₀ - cstar s₀) * μ s₀ ≤ (x - cstar) ⬝ᵥ μ := by
    simpa only [dotProduct, Pi.sub_apply] using
      Finset.single_le_sum hterm_nn (Finset.mem_univ s₀)
  obtain ⟨β, hβeq, hβbd⟩ := hcoeffs (x - cstar) hclass
  have hnorm_le : ‖x - cstar‖ ≤ B := by
    have hxnorm : ‖x‖ ≤ M := by
      refine (pi_norm_le_iff_of_nonneg hM.le).2 fun s => ?_
      rw [Real.norm_eq_abs, abs_of_pos (hx s).1]
      exact (hx s).2
    have htri := norm_sub_le x cstar
    dsimp [B]; linarith
  have hdot : (x - cstar) ⬝ᵥ μ =
      ∑ r, β r * (pairing μ (N.prod r) - pairing μ (N.src r)) := by
    rw [hβeq, sum_dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_reactionVec]
  have hsum_le : (x - cstar) ⬝ᵥ μ ≤ C * D := by
    rw [hdot]
    calc
      ∑ r, β r * (pairing μ (N.prod r) - pairing μ (N.src r))
          ≤ ∑ r : ρ, (C₀ * B) * D := by
        refine Finset.sum_le_sum fun r _ => ?_
        calc
          β r * (pairing μ (N.prod r) - pairing μ (N.src r))
              ≤ |β r * (pairing μ (N.prod r) - pairing μ (N.src r))| := le_abs_self _
          _ = |β r| * |pairing μ (N.prod r) - pairing μ (N.src r)| := abs_mul _ _
          _ ≤ (C₀ * B) * D := by
            refine mul_le_mul ((hβbd r).trans (mul_le_mul_of_nonneg_left hnorm_le hC₀))
              (hjump r) (abs_nonneg _) (mul_nonneg hC₀ hB)
      _ = C * D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [C]; ring
  exact hsingle.trans hsum_le

/-! ### Section 4: Path-dissipation estimate for single linkage classes -/

/-- Any directed path in a finite reaction network can be shortened to length at most
`Nat.card N.complexes`. -/
private theorem exists_short_walk {S ρ : Type*} [Finite ρ] (N : ReactionNetwork S ρ)
    {y y' : S → ℕ} (hy : y ∈ N.complexes) (hpath : Relation.ReflTransGen N.Reacts y y') :
    ∃ L ≤ Nat.card N.complexes, ∃ p : ℕ → S → ℕ,
      p 0 = y ∧ p L = y' ∧ ∀ i < L, N.Reacts (p i) (p (i + 1)) := by
  classical
  have hex : ∃ L : ℕ, ∃ p : ℕ → S → ℕ,
      p 0 = y ∧ p L = y' ∧ ∀ i < L, N.Reacts (p i) (p (i + 1)) := by
    induction hpath with
    | refl => exact ⟨0, fun _ => y, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, p, hp0, hpL, hpstep⟩ := ih
      refine ⟨L + 1, fun i => if i ≤ L then p i else c, by simp [hp0], by simp, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have h1 : i ≤ L := hlt.le
        have h2 : i + 1 ≤ L := hlt
        simpa [h1, h2] using hpstep i hlt
      · rw [heq]
        have h1 : L ≤ L := le_rfl
        have h2 : ¬ L + 1 ≤ L := by omega
        simpa [h1, h2, hpL] using hbc
  let L := Nat.find hex
  obtain ⟨p, hp0, hpL, hpstep⟩ := Nat.find_spec hex
  have hno_rep : ∀ a b : Fin (L + 1), a.val < b.val → p a.val ≠ p b.val := by
    intro a b hlt hab
    let d := b.val - a.val
    have hd : 0 < d := Nat.sub_pos_of_lt hlt
    let L' := L - d
    have hb : b.val ≤ L := Nat.le_of_lt_succ b.isLt
    have hL'lt : L' < L := by omega
    let q : ℕ → S → ℕ := fun m => if m ≤ a.val then p m else p (m + d)
    have hq0 : q 0 = y := by simp [q, hp0]
    have hqL' : q L' = y' := by
      dsimp [q]
      split_ifs with h
      · have haL' : a.val = L' := by omega
        have hbL : b.val = L := by omega
        rw [← haL', hab, hbL, hpL]
      · have hadd : L' + d = L := by omega
        rw [hadd, hpL]
    have hqstep : ∀ i < L', N.Reacts (q i) (q (i + 1)) := by
      intro i hi
      dsimp [q]
      by_cases h1 : i < a.val
      · have h2 : i ≤ a.val := h1.le
        have h3 : i + 1 ≤ a.val := h1
        simpa [h2, h3] using hpstep i (by omega)
      · by_cases h2 : i = a.val
        · rw [h2]
          have h3 : ¬ a.val + 1 ≤ a.val := by omega
          simp only [le_refl, ite_true, h3, ite_false]
          have hadd : a.val + 1 + d = b.val + 1 := by omega
          rw [hab, hadd]
          exact hpstep b.val (by omega)
        · have h3 : ¬ i ≤ a.val := by omega
          have h4 : ¬ i + 1 ≤ a.val := by omega
          simp only [h3, h4, ite_false]
          have hadd : i + 1 + d = (i + d) + 1 := by omega
          rw [hadd]
          exact hpstep (i + d) (by omega)
    exact Nat.find_min hex hL'lt ⟨q, hq0, hqL', hqstep⟩
  have hinj : Function.Injective (fun i : Fin (L + 1) => p i.val) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hno_rep a b hlt hab
    · exact hno_rep b a hgt hab.symm
  have hmem : ∀ i : Fin (L + 1), p i.val ∈ N.complexes := by
    intro ⟨i, hi⟩
    induction i with
    | zero => simpa [hp0] using hy
    | succ k _ => exact (hpstep k (by omega)).right_mem
  let f : Fin (L + 1) → N.complexes := fun i => ⟨p i.val, hmem i⟩
  have hfinj : Function.Injective f := fun a b h => hinj (congrArg Subtype.val h)
  have hcard : L + 1 ≤ Nat.card N.complexes := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hfinj
  exact ⟨L, by omega, p, hp0, hpL, hpstep⟩

/-- Iterated exponential bound controlling the log-monomial drop along a path of length `m` when
each step has normalized Horn–Jackson dissipation at most `K`. -/
private noncomputable def towerBound (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => towerBound K m + 1 + K * Real.exp (towerBound K m)

private theorem towerBound_nonneg {K : ℝ} (hK : 0 ≤ K) : ∀ m, 0 ≤ towerBound K m
  | 0 => le_rfl
  | m + 1 => by
    dsimp [towerBound]
    have h1 := towerBound_nonneg hK m
    have h2 : 0 ≤ K * Real.exp (towerBound K m) := mul_nonneg hK (Real.exp_pos _).le
    linarith

private theorem towerBound_mono {K : ℝ} (hK : 0 ≤ K) : Monotone (towerBound K) := by
  refine monotone_nat_of_le_succ fun m => ?_
  dsimp [towerBound]
  have h2 : 0 ≤ K * Real.exp (towerBound K m) := mul_nonneg hK (Real.exp_pos _).le
  linarith

/-- One step of the path-dissipation induction: if `e^v - e^u - e^u(v - u) ≤ K` and `u ≥ -B`,
then `v ≥ -B - 1 - K e^B`. -/
private theorem step_lower_of_exp_gap {K B u v : ℝ} (hK : 0 ≤ K) (hu : -B ≤ u)
    (hgap : Real.exp v - Real.exp u - Real.exp u * (v - u) ≤ K) :
    -(B + 1 + K * Real.exp B) ≤ v := by
  have h1 : Real.exp u * (u - v - 1) ≤ K := by
    have hv := Real.exp_pos v
    linarith
  have h2 : u - v - 1 ≤ K * Real.exp (-u) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm] at this
    exact this
  have h3 : Real.exp (-u) ≤ Real.exp B := Real.exp_le_exp.mpr (by linarith)
  have h4 : K * Real.exp (-u) ≤ K * Real.exp B := mul_le_mul_of_nonneg_left h3 hK
  linarith

private theorem rate_eq_mul_exp {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} {cstar x : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hx : ∀ s, 0 < x s) (r : ρ) :
    N.rate k x r = N.rate k cstar r *
      Real.exp (pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.src r)) := by
  simp only [rate, pairing, Real.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hx s), Real.exp_log (hcstar s), ← mul_pow,
    mul_div_cancel₀ _ (hcstar s).ne']

/-- Horn–Jackson dissipation written as a nonnegative sum of exponential gaps. -/
private theorem neg_helmholtzRate_eq_sum {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} {cstar : S → ℝ}
    (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : S → ℝ} (hx : ∀ s, 0 < x s) :
    -N.helmholtzRate k cstar x = ∑ r, N.rate k cstar r *
      (Real.exp (pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.prod r)) -
        Real.exp (pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.src r)) -
        Real.exp (pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.src r)) *
          (pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.prod r) -
            pairing (fun s => Real.log (x s) - Real.log (cstar s)) (N.src r))) := by
  set μ : S → ℝ := fun s => Real.log (x s) - Real.log (cstar s)
  have hsum : N.helmholtzRate k cstar x =
      ∑ r, N.rate k x r * (pairing μ (N.prod r) - pairing μ (N.src r)) := by
    simp only [helmholtzRate, massActionField, rate, pairing, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have key := N.sum_rate_mul_prod_eq hcb (fun z => Real.exp (pairing μ z))
  rw [hsum]
  simp only [rate_eq_mul_exp N hcstar hx, mul_sub, Finset.sum_sub_distrib, key]
  rw [← sub_eq_zero]
  simp only [mul_assoc]
  ring

private theorem exp_gap_nonneg (a b : ℝ) :
    0 ≤ Real.exp b - Real.exp a - Real.exp a * (b - a) := by
  have h := Real.add_one_le_exp (b - a)
  have he : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  nlinarith [Real.exp_pos a]

/-- **Dissipation domination near the boundary (single linkage class).** For any constant `K ≥ 0`,
there is `δ > 0` such that at every state `x ∈ (0, M]^S` in the compatibility class of `c*` with
at least one coordinate `≤ δ`, the Horn–Jackson dissipation `-helmholtzRate k c* x` dominates
`K * ‖massActionField k x‖` (specifically, `K * ∑_s |massActionField k x s|`). -/
private theorem exists_boundary_dissipation_domination {S ρ : Type*} [Fintype S] [Fintype ρ]
    [Nonempty S] (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {M : ℝ} (hM : 0 < M) (K : ℝ) (hK : 0 ≤ K) :
    ∃ δ > 0, ∀ x : S → ℝ, (∀ s, 0 < x s ∧ x s ≤ M) →
      x - cstar ∈ N.stoichiometricSubspace → (∃ s, x s ≤ δ) →
      K * (∑ s, |N.massActionField k x s|) ≤ -N.helmholtzRate k cstar x := by
  classical
  have hsc := stronglyConnected_of_hasSingleLinkageClass_of_isComplexBalanced N hslc hk hcstar hcb
  obtain ⟨⟨y₀, hy₀⟩⟩ := hslc.nonempty
  obtain ⟨r₀, _⟩ := mem_complexes.mp hy₀
  have : Nonempty ρ := ⟨r₀⟩
  let κmin : ℝ := univ.inf' univ_nonempty fun r => N.rate k cstar r
  have hκmin : 0 < κmin := (Finset.lt_inf'_iff univ_nonempty).mpr fun r _ =>
    mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hcstar s) _)
  let Cf : ℝ := ∑ r : ρ, N.rate k cstar r * ∑ s : S, |(N.prod r s : ℝ) - N.src r s|
  have hCf : 0 ≤ Cf := Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hcstar s) _)).le
      (Finset.sum_nonneg fun s _ => abs_nonneg _)
  let K' : ℝ := K * Cf / κmin
  have hK' : 0 ≤ K' := by positivity
  obtain ⟨Cs, hCs, hgap⟩ := stoichiometric_log_gap N hcstar hM
  let nC : ℕ := Nat.card N.complexes
  let Tbound : ℝ := towerBound K' nC
  have hTbound : 0 ≤ Tbound := towerBound_nonneg hK' nC
  let cmin : ℝ := univ.inf' univ_nonempty cstar
  have hcmin : 0 < cmin := (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ => hcstar s
  let δ : ℝ := (cmin / 2) * Real.exp (-(2 * (Cs * Tbound + 1) / cmin))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x hx hclass ⟨s₀, hs₀⟩ => ?_⟩
  set μ : S → ℝ := fun s => Real.log (x s) - Real.log (cstar s)
  let := Fintype.ofFinite N.complexes
  have hCne : (univ : Finset N.complexes).Nonempty := ⟨⟨y₀, hy₀⟩, Finset.mem_univ _⟩
  obtain ⟨cmax, _, hcmax⟩ := Finset.exists_max_image univ (fun c : N.complexes => pairing μ c.val)
    hCne
  obtain ⟨cminC, _, hcminC⟩ := Finset.exists_min_image univ (fun c : N.complexes => pairing μ c.val)
    hCne
  let Amax : ℝ := pairing μ cmax.val
  let Amin : ℝ := pairing μ cminC.val
  let Mψ : ℝ := Real.exp Amax
  have hMψ : 0 < Mψ := Real.exp_pos Amax
  have hfield_le : ∑ s, |N.massActionField k x s| ≤ Cf * Mψ := by
    calc
      ∑ s, |N.massActionField k x s|
          ≤ ∑ s, ∑ r, |N.rate k x r * ((N.prod r s : ℝ) - N.src r s)| := by
        refine Finset.sum_le_sum fun s _ => ?_
        simpa [massActionField, rate] using
          Finset.abs_sum_le_sum_abs (fun r => N.rate k x r * ((N.prod r s : ℝ) - N.src r s)) univ
      _ = ∑ r, ∑ s, N.rate k x r * |(N.prod r s : ℝ) - N.src r s| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        have hrpos : 0 < N.rate k x r :=
          mul_pos (hk r) (Finset.prod_pos fun s' _ => pow_pos (hx s').1 _)
        rw [abs_mul, abs_of_pos hrpos]
      _ ≤ ∑ r, (N.rate k cstar r * Mψ) * ∑ s, |(N.prod r s : ℝ) - N.src r s| := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.mul_sum, rate_eq_mul_exp N hcstar (fun s => (hx s).1) r]
        have hsrc_le : Real.exp (pairing μ (N.src r)) ≤ Mψ :=
          Real.exp_le_exp.mpr (hcmax ⟨N.src r, src_mem_complexes r⟩ (Finset.mem_univ _))
        have hκr : 0 ≤ N.rate k cstar r :=
          (mul_pos (hk r) (Finset.prod_pos fun s' _ => pow_pos (hcstar s') _)).le
        have hsum_nn : 0 ≤ ∑ s, |(N.prod r s : ℝ) - N.src r s| :=
          Finset.sum_nonneg fun s _ => abs_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsrc_le hκr) hsum_nn
      _ = Cf * Mψ := by
        dsimp [Cf]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
  suffices hdom : K' * κmin * Mψ ≤ -N.helmholtzRate k cstar x by
    have h1 : K * (∑ s, |N.massActionField k x s|) ≤ K * (Cf * Mψ) :=
      mul_le_mul_of_nonneg_left hfield_le hK
    have h2 : K * (Cf * Mψ) = K' * κmin * Mψ := by
      dsimp [K']; field_simp [hκmin.ne']
    linarith
  by_contra hlt
  push Not at hlt
  have hstep_le : ∀ r : ρ,
      Real.exp (pairing μ (N.prod r) - Amax) - Real.exp (pairing μ (N.src r) - Amax) -
        Real.exp (pairing μ (N.src r) - Amax) *
          ((pairing μ (N.prod r) - Amax) - (pairing μ (N.src r) - Amax)) ≤ K' := by
    intro r
    have hterm : N.rate k cstar r *
        (Real.exp (pairing μ (N.prod r)) - Real.exp (pairing μ (N.src r)) -
          Real.exp (pairing μ (N.src r)) * (pairing μ (N.prod r) - pairing μ (N.src r))) ≤
        -N.helmholtzRate k cstar x := by
      rw [neg_helmholtzRate_eq_sum N hcstar hcb (fun s => (hx s).1)]
      exact Finset.single_le_sum
        (f := fun q => N.rate k cstar q *
          (Real.exp (pairing μ (N.prod q)) - Real.exp (pairing μ (N.src q)) -
            Real.exp (pairing μ (N.src q)) * (pairing μ (N.prod q) - pairing μ (N.src q))))
        (fun q _ => mul_nonneg
          (mul_pos (hk q) (Finset.prod_pos fun s' _ => pow_pos (hcstar s') _)).le
          (exp_gap_nonneg _ _))
        (Finset.mem_univ r)
    have hκr : κmin ≤ N.rate k cstar r :=
      Finset.inf'_le (fun q => N.rate k cstar q) (Finset.mem_univ r)
    have hgap_nn := exp_gap_nonneg (pairing μ (N.src r)) (pairing μ (N.prod r))
    have h1 : κmin * (Real.exp (pairing μ (N.prod r)) - Real.exp (pairing μ (N.src r)) -
        Real.exp (pairing μ (N.src r)) * (pairing μ (N.prod r) - pairing μ (N.src r))) ≤
        K' * κmin * Mψ :=
      ((mul_le_mul_of_nonneg_right hκr hgap_nn).trans hterm).trans hlt.le
    have h2 : Real.exp (pairing μ (N.prod r)) - Real.exp (pairing μ (N.src r)) -
        Real.exp (pairing μ (N.src r)) * (pairing μ (N.prod r) - pairing μ (N.src r)) ≤
        K' * Mψ := by
      nlinarith
    have hdiv := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-Amax)).le
    have hscale : (Real.exp (pairing μ (N.prod r)) - Real.exp (pairing μ (N.src r)) -
        Real.exp (pairing μ (N.src r)) * (pairing μ (N.prod r) - pairing μ (N.src r))) *
        Real.exp (-Amax) =
        Real.exp (pairing μ (N.prod r) - Amax) - Real.exp (pairing μ (N.src r) - Amax) -
        Real.exp (pairing μ (N.src r) - Amax) *
          ((pairing μ (N.prod r) - Amax) - (pairing μ (N.src r) - Amax)) := by
      simp only [sub_mul, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
      ring
    have hrhs : K' * Mψ * Real.exp (-Amax) = K' := by
      dsimp [Mψ]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  obtain ⟨L, hLn, p, hp0, hpL, hpstep⟩ :=
    exists_short_walk N cmax.property (hsc cmax.val cminC.val cmax.property cminC.property)
  have hwalk : ∀ i ≤ L, -towerBound K' i ≤ pairing μ (p i) - Amax := by
    intro i hi
    induction i with
    | zero => simp [hp0, Amax, towerBound]
    | succ k ih =>
      have hkL : k < L := Nat.lt_of_succ_le hi
      obtain ⟨r, hr1, hr2⟩ := hpstep k hkL
      have hsr := hstep_le r
      rw [hr1, hr2] at hsr
      exact step_lower_of_exp_gap hK' (ih hkL.le) hsr
  have hspread : Amax - Amin ≤ Tbound := by
    have hL := hwalk L le_rfl
    rw [hpL] at hL
    have hLn' : L ≤ nC := hLn
    have hmono := towerBound_mono hK' hLn'
    dsimp [Amin, Tbound] at *
    linarith
  have hjump : ∀ r : ρ, |pairing μ (N.prod r) - pairing μ (N.src r)| ≤ Tbound := by
    intro r
    have hp1 : Amin ≤ pairing μ (N.prod r) :=
      hcminC ⟨N.prod r, prod_mem_complexes r⟩ (Finset.mem_univ _)
    have hp2 : pairing μ (N.prod r) ≤ Amax :=
      hcmax ⟨N.prod r, prod_mem_complexes r⟩ (Finset.mem_univ _)
    have hs1 : Amin ≤ pairing μ (N.src r) :=
      hcminC ⟨N.src r, src_mem_complexes r⟩ (Finset.mem_univ _)
    have hs2 : pairing μ (N.src r) ≤ Amax :=
      hcmax ⟨N.src r, src_mem_complexes r⟩ (Finset.mem_univ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hupper := hgap x hx hclass s₀ Tbound hTbound hjump
  have hc₀ : cmin ≤ cstar s₀ := Finset.inf'_le cstar (Finset.mem_univ s₀)
  have hexp_le : Real.exp (-(2 * (Cs * Tbound + 1) / cmin)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * (Cs * Tbound + 1) / cmin := by positivity
    linarith
  have hδ_half : δ ≤ cstar s₀ / 2 := by
    dsimp [δ]
    have h1 : cmin / 2 * Real.exp (-(2 * (Cs * Tbound + 1) / cmin)) ≤ cmin / 2 * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    linarith
  have hdiff_ge : cmin / 2 ≤ cstar s₀ - x s₀ := by linarith
  have hlog_ge : 2 * (Cs * Tbound + 1) / cmin ≤ Real.log (cstar s₀) - Real.log (x s₀) := by
    have hlog_le : Real.log (x s₀) ≤ Real.log δ := Real.log_le_log (hx s₀).1 hs₀
    have hlog_c : Real.log cmin ≤ Real.log (cstar s₀) := Real.log_le_log hcmin hc₀
    have hlog_δ : Real.log δ =
        Real.log (cmin / 2) - 2 * (Cs * Tbound + 1) / cmin := by
      dsimp [δ]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hhalf_lt : Real.log (cmin / 2) ≤ Real.log cmin :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlower : Cs * Tbound + 1 ≤ (x s₀ - cstar s₀) * (Real.log (x s₀) - Real.log (cstar s₀)) := by
    have hprod : (cmin / 2) * (2 * (Cs * Tbound + 1) / cmin) ≤
        (cstar s₀ - x s₀) * (Real.log (cstar s₀) - Real.log (x s₀)) :=
      mul_le_mul hdiff_ge hlog_ge (by positivity) (by linarith)
    have hcancel : (cmin / 2) * (2 * (Cs * Tbound + 1) / cmin) = Cs * Tbound + 1 := by
      field_simp [hcmin.ne']
    have hsymm : (cstar s₀ - x s₀) * (Real.log (cstar s₀) - Real.log (x s₀)) =
        (x s₀ - cstar s₀) * (Real.log (x s₀) - Real.log (cstar s₀)) := by ring
    linarith
  linarith

/-! ### Section 5: Capped barrier and nested-scale boundary repulsion -/

/-- The `C¹` capped barrier function `ψ_ε(u) = u log(u / ε) - u + ε` on `(0, ε]` and `0` on
`[ε, ∞)`. -/
private noncomputable def psi (ε u : ℝ) : ℝ :=
  if u ≤ ε then u * Real.log (u / ε) - u + ε else 0

private noncomputable def psiDeriv (ε u : ℝ) : ℝ :=
  if u ≤ ε then Real.log (u / ε) else 0

private theorem psi_eq_zero_of_ge {ε u : ℝ} (hε : 0 < ε) (hu : ε ≤ u) : psi ε u = 0 := by
  dsimp [psi]
  split_ifs with h
  · have hEq : u = ε := le_antisymm h hu
    subst hEq
    rw [div_self hε.ne', Real.log_one, mul_zero, zero_sub, neg_add_cancel]
  · rfl

private theorem hasDerivAt_psi_branch {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    HasDerivAt (fun t => t * Real.log (t / ε) - t + ε) (Real.log (u / ε)) u := by
  have h1 : HasDerivAt (fun t => t / ε) (1 / ε) u := (hasDerivAt_id u).div_const ε
  have h2 : HasDerivAt (fun t => Real.log (t / ε)) ((1 / ε) / (u / ε)) u :=
    h1.log (div_pos hu hε).ne'
  have h3 : HasDerivAt (fun t => t * Real.log (t / ε) - t + ε)
      (1 * Real.log (u / ε) + u * ((1 / ε) / (u / ε)) - 1) u :=
    (((hasDerivAt_id u).fun_mul h2).fun_sub (hasDerivAt_id u)).add_const ε
  convert h3 using 1
  field_simp [hu.ne', hε.ne']
  ring

private theorem hasDerivAt_psi {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    HasDerivAt (psi ε) (psiDeriv ε u) u := by
  rcases lt_trichotomy u ε with hlt | rfl | hgt
  · have heq : psi ε =ᶠ[𝓝 u] fun t => t * Real.log (t / ε) - t + ε := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [psi, ht.le]
    have hd : psiDeriv ε u = Real.log (u / ε) := by simp [psiDeriv, hlt.le]
    rw [hd]
    exact (hasDerivAt_psi_branch hε hu).congr_of_eventuallyEq heq
  · have hL : HasDerivWithinAt (psi u) 0 (Iic u) u := by
      have hb := (hasDerivAt_psi_branch hε hu).hasDerivWithinAt (s := Iic u)
      rw [div_self hu.ne', Real.log_one] at hb
      exact hb.congr (fun t ht => by simp [psi, Set.mem_Iic.mp ht]) (by simp [psi])
    have hR : HasDerivWithinAt (psi u) 0 (Ici u) u := by
      have hc := (hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt (s := Ici u)
      exact hc.congr (fun t ht => psi_eq_zero_of_ge hε ht) (psi_eq_zero_of_ge hε le_rfl)
    have hunion := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    have hd : psiDeriv u u = 0 := by
      simp [psiDeriv, div_self hu.ne']
    rwa [hd]
  · have heq : psi ε =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [psi, not_le.mpr ht]
    have hd : psiDeriv ε u = 0 := by simp [psiDeriv, not_le.mpr hgt]
    rw [hd]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

private theorem strictAntiOn_psi {ε : ℝ} (hε : 0 < ε) : StrictAntiOn (psi ε) (Ioc 0 ε) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 ε)
    (fun u hu => (hasDerivAt_psi hε hu.1).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioc] at hu
  have hd : psiDeriv ε u = Real.log (u / ε) := by simp [psiDeriv, hu.2.le]
  rw [(hasDerivAt_psi hε hu.1).deriv, hd]
  exact Real.log_neg (div_pos hu.1 hε) ((div_lt_one hε).mpr hu.2)

private theorem antitoneOn_psi {ε : ℝ} (hε : 0 < ε) : AntitoneOn (psi ε) (Ioi 0) := by
  intro a ha b hb hab
  rcases le_or_gt b ε with hbε | hbε
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_psi hε ⟨ha, hab.trans hbε⟩ ⟨hb, hbε⟩ hlt).le
  · rw [psi_eq_zero_of_ge hε hbε.le]
    rcases le_or_gt a ε with haε | haε
    · rcases eq_or_lt_of_le haε with rfl | hlt
      · rw [psi_eq_zero_of_ge hε le_rfl]
      · rw [← psi_eq_zero_of_ge hε le_rfl]
        exact (strictAntiOn_psi hε ⟨ha, haε⟩ ⟨hε, le_rfl⟩ hlt).le
    · rw [psi_eq_zero_of_ge hε haε.le]

private theorem psi_nonneg {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) : 0 ≤ psi ε u := by
  rcases le_or_gt u ε with h | h
  · rw [← psi_eq_zero_of_ge hε le_rfl]
    exact antitoneOn_psi hε hu hε h
  · rw [psi_eq_zero_of_ge hε h.le]

/-- The total capped barrier `F_ε(x) = ∑_s ψ_ε(x_s)`. -/
private noncomputable def barrier {S : Type*} [Fintype S] (ε : ℝ) (x : S → ℝ) : ℝ :=
  ∑ s, psi ε (x s)

/-- Along any positive solution, the derivative of `barrier ε (x t)` is
`∑_s ψ'_ε(x_s(t)) f_s(x(t))`. -/
private theorem hasDerivAt_barrier {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ → S → ℝ} {t : ℝ} (hx : HasDerivAt x (N.massActionField k (x t)) t)
    (hpos : ∀ s, 0 < x t s) :
    HasDerivAt (fun τ => barrier ε (x τ))
      (∑ s, psiDeriv ε (x t s) * N.massActionField k (x t) s) t := by
  unfold barrier
  refine HasDerivAt.fun_sum fun s _ => ?_
  have hs := hasDerivAt_pi.mp hx s
  exact (hasDerivAt_psi hε (hpos s)).comp t hs

/-- For every `ε > 0`, there is `δ ∈ (0, ε)` such that `barrier ε` is nonincreasing whenever
`x ∈ (0, M]^S ∩ (c* + 𝒮)` has at least one coordinate `≤ δ`. -/
private theorem exists_barrier_decay_threshold {S ρ : Type*} [Fintype S] [Fintype ρ] [Nonempty S]
    (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ ∀ x : S → ℝ, (∀ s, 0 < x s ∧ x s ≤ M) →
      x - cstar ∈ N.stoichiometricSubspace → (∃ s, x s ≤ δ) →
      ∑ s, psiDeriv ε (x s) * N.massActionField k x s ≤ 0 := by
  let L : ℝ := (∑ s, |Real.log (cstar s)|) + |Real.log ε| + |Real.log M|
  have hL : 0 ≤ L := by
    have h1 : 0 ≤ ∑ s, |Real.log (cstar s)| := Finset.sum_nonneg fun s _ => abs_nonneg _
    dsimp [L]; linarith [abs_nonneg (Real.log ε), abs_nonneg (Real.log M)]
  obtain ⟨δ₀, hδ₀, hdom⟩ :=
    exists_boundary_dissipation_domination N hslc hk hcstar hcb hM L hL
  let δ : ℝ := min δ₀ (ε / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨δ, hδ, hδε, fun x hx hclass ⟨s₀, hs₀⟩ => ?_⟩
  have hdiff : ∀ s, |psiDeriv ε (x s) - (Real.log (x s) - Real.log (cstar s))| ≤ L := by
    intro s
    have hcs : |Real.log (cstar s)| ≤ ∑ s', |Real.log (cstar s')| :=
      Finset.single_le_sum (f := fun s' => |Real.log (cstar s')|)
        (fun s' _ => abs_nonneg _) (Finset.mem_univ s)
    dsimp [psiDeriv]
    split_ifs with hle
    · rw [Real.log_div (hx s).1.ne' hε.ne']
      have heq : Real.log (x s) - Real.log ε - (Real.log (x s) - Real.log (cstar s)) =
          Real.log (cstar s) - Real.log ε := by ring
      rw [heq]
      calc
        |Real.log (cstar s) - Real.log ε| ≤ |Real.log (cstar s)| + |Real.log ε| :=
          abs_sub _ _
        _ ≤ L := by dsimp [L]; linarith [abs_nonneg (Real.log M)]
    · push Not at hle
      have heq : 0 - (Real.log (x s) - Real.log (cstar s)) =
          Real.log (cstar s) - Real.log (x s) := by ring
      rw [heq]
      have hlogx : |Real.log (x s)| ≤ |Real.log ε| + |Real.log M| := by
        have h1 : Real.log ε ≤ Real.log (x s) := Real.log_le_log hε hle.le
        have h2 : Real.log (x s) ≤ Real.log M := Real.log_le_log (hx s).1 (hx s).2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log ε), le_abs_self (Real.log M),
          abs_nonneg (Real.log ε), abs_nonneg (Real.log M)]
      calc
        |Real.log (cstar s) - Real.log (x s)| ≤ |Real.log (cstar s)| + |Real.log (x s)| :=
          abs_sub _ _
        _ ≤ L := by dsimp [L]; linarith
  have hsplit : ∑ s, psiDeriv ε (x s) * N.massActionField k x s =
      N.helmholtzRate k cstar x +
        ∑ s, (psiDeriv ε (x s) - (Real.log (x s) - Real.log (cstar s))) *
          N.massActionField k x s := by
    rw [helmholtzRate, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  have herr : ∑ s, (psiDeriv ε (x s) - (Real.log (x s) - Real.log (cstar s))) *
      N.massActionField k x s ≤ L * ∑ s, |N.massActionField k x s| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    calc
      (psiDeriv ε (x s) - (Real.log (x s) - Real.log (cstar s))) * N.massActionField k x s
          ≤ |(psiDeriv ε (x s) - (Real.log (x s) - Real.log (cstar s))) *
              N.massActionField k x s| := le_abs_self _
      _ = |psiDeriv ε (x s) - (Real.log (x s) - Real.log (cstar s))| *
            |N.massActionField k x s| := abs_mul _ _
      _ ≤ L * |N.massActionField k x s| :=
        mul_le_mul_of_nonneg_right (hdiff s) (abs_nonneg _)
  have hdom' := hdom x hx hclass ⟨s₀, hs₀.trans (min_le_left _ _)⟩
  linarith

/-- **Persistence / boundary repulsion for single-linkage-class complex-balanced systems**
(Anderson 2011). Every forward trajectory starting in the positive orthant stays uniformly
bounded away from the boundary of the nonnegative orthant: there exists `δ > 0` such that
`δ ≤ x t s` for all `t ≥ 0` and all species `s`. -/
theorem persistent_of_hasSingleLinkageClass {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  classical
  by_cases hS : IsEmpty S
  · exact ⟨1, one_pos, fun _ _ s => isEmptyElim s⟩
  have : Nonempty S := not_isEmpty_iff.mp hS
  obtain ⟨ceq, ⟨hceq, hceqClass, hceqEq⟩, -⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx0
  have hcbEq : N.IsComplexBalanced k ceq :=
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq hceqEq
  obtain ⟨M, hM, hbdd⟩ := bounded_of_isComplexBalanced N hk hceq hcbEq hx hx0
  have hclass : ∀ t, 0 ≤ t → x t - ceq ∈ N.stoichiometricSubspace := fun t ht => by
    have h1 := solution_sub_mem N k hx ht
    have h2 : x t - ceq = (x t - x 0) - (ceq - x 0) := by abel
    rw [h2]
    exact N.stoichiometricSubspace.sub_mem h1 hceqClass
  let d : ℕ := Fintype.card S
  have hind : ∀ j ≤ d, ∃ ε > 0, (∀ s, ε < x 0 s) ∧
      ∀ t, 0 ≤ t → (univ.filter fun s => x t s ≤ ε).card ≤ d - j := by
    intro j hj
    induction j with
    | zero =>
      let ε₀ : ℝ := (univ.inf' univ_nonempty (x 0)) / 2
      have hε₀ : 0 < ε₀ := half_pos ((Finset.lt_inf'_iff univ_nonempty).mpr fun s _ => hx0 s)
      refine ⟨ε₀, hε₀, fun s => ?_, fun t _ => ?_⟩
      · have hle : univ.inf' univ_nonempty (x 0) ≤ x 0 s :=
          Finset.inf'_le (x 0) (Finset.mem_univ s)
        dsimp [ε₀] at hε₀ ⊢; linarith
      · simpa [d] using Finset.card_filter_le (univ : Finset S) (fun s => x t s ≤ ε₀)
    | succ j ih =>
      obtain ⟨ε, hε, hε0, hcard⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨δ, hδ, hδε, hdecay⟩ :=
        exists_barrier_decay_threshold N hslc hk hceq hcbEq hM hε
      let ε' : ℝ := δ / 2
      have hε' : 0 < ε' := half_pos hδ
      have hε'δ : ε' < δ := half_lt_self hδ
      refine ⟨ε', hε', fun s => (hε'δ.trans hδε).trans (hε0 s), fun T hT => ?_⟩
      let m : ℕ := d - j
      have hm : 1 ≤ m := by omega
      suffices (univ.filter fun s => x T s ≤ ε').card < m by omega
      by_contra hbad
      push Not at hbad
      have hT_nonempty : (univ.filter fun s => x T s ≤ ε').Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by omega) hbad)
      obtain ⟨sT, hsT⟩ := hT_nonempty
      have hsT_le : x T sT ≤ ε' := (Finset.mem_filter.mp hsT).2
      let g : ℝ → ℝ := fun t => univ.inf' univ_nonempty fun s => x t s
      have hg_cont : ContinuousOn g (Icc 0 T) :=
        continuousOn_finset_inf' univ_nonempty fun s _ t ht =>
          (hasDerivAt_pi.mp (hx t ht.1) s).continuousAt.continuousWithinAt
      have hg0 : δ < g 0 :=
        (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ => hδε.trans (hε0 s)
      have hgT : g T < δ :=
        ((Finset.inf'_le (fun s => x T s) (Finset.mem_univ sT)).trans hsT_le).trans_lt hε'δ
      obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc' hT hg_cont ⟨hgT.le, hg0.le⟩
      let K := Icc 0 T ∩ g ⁻¹' {δ}
      have hK : IsCompact K :=
        isCompact_Icc.of_isClosed_subset
          (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
          inter_subset_left
      obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn ⟨u, hu, hueq⟩ continuousOn_id
      have ht₀0 : 0 ≤ t₀ := ht₀.1.1
      have ht₀T : t₀ ≤ T := ht₀.1.2
      have hgt₀ : g t₀ = δ := ht₀.2
      have hleδ : ∀ t ∈ Icc t₀ T, g t ≤ δ := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact hgt₀.le
        · by_contra hgt
          push Not at hgt
          obtain ⟨v, hv, hveq⟩ := intermediate_value_Icc' ht.2
            (hg_cont.mono (Icc_subset_Icc (ht₀0.trans ht.1) le_rfl)) ⟨hgT.le, hgt.le⟩
          have hvle : v ≤ t₀ := hmax ⟨⟨(ht₀0.trans ht.1).trans hv.1, hv.2⟩, hveq⟩
          linarith [hv.1]
      have hderB : ∀ t ∈ Icc t₀ T,
          HasDerivAt (fun τ => barrier ε (x τ))
            (∑ s, psiDeriv ε (x t s) * N.massActionField k (x t) s) t :=
        fun t ht => hasDerivAt_barrier N k hε (hx t (ht₀0.trans ht.1))
          (fun s => (hbdd t (ht₀0.trans ht.1) s).1)
      have hmonoB : AntitoneOn (fun t => barrier ε (x t)) (Icc t₀ T) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
          (fun t ht => (hderB t ht).continuousAt.continuousWithinAt)
        · exact fun t ht => (hderB t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem : t ∈ Icc t₀ T := interior_subset ht
          have ht0 : 0 ≤ t := ht₀0.trans hmem.1
          rw [(hderB t hmem).deriv]
          obtain ⟨s_min, _, hs_min⟩ :=
            Finset.exists_mem_eq_inf' univ_nonempty (fun s => x t s)
          refine hdecay (x t) (hbdd t ht0) (hclass t ht0) ⟨s_min, ?_⟩
          rw [← hs_min]
          exact hleδ t hmem
      have hB_le : barrier ε (x T) ≤ barrier ε (x t₀) :=
        hmonoB ⟨le_rfl, ht₀T⟩ ⟨ht₀T, le_rfl⟩ ht₀T
      -- Lower bound on `barrier ε (x T)`: at least `m` coordinates are `≤ ε'`.
      let A := univ.filter fun s => x T s ≤ ε'
      have hB_lower : (m : ℝ) * psi ε ε' ≤ barrier ε (x T) := by
        calc
          (m : ℝ) * psi ε ε' ≤ (A.card : ℝ) * psi ε ε' :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) (psi_nonneg hε hε')
          _ = ∑ _s ∈ A, psi ε ε' := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ A, psi ε (x T s) := by
            refine Finset.sum_le_sum fun s hs => ?_
            exact antitoneOn_psi hε (hbdd T hT s).1 hε' (Finset.mem_filter.mp hs).2
          _ ≤ barrier ε (x T) :=
            Finset.sum_le_univ_sum_of_nonneg fun s => psi_nonneg hε (hbdd T hT s).1
      -- Upper bound on `barrier ε (x t₀)`: at most `m` coordinates are `≤ ε`, and all are `≥ δ`.
      let B := univ.filter fun s => x t₀ s ≤ ε
      have hB_upper : barrier ε (x t₀) ≤ (m : ℝ) * psi ε δ := by
        have hsplitB : barrier ε (x t₀) = ∑ s ∈ B, psi ε (x t₀ s) := by
          unfold barrier
          symm
          refine Finset.sum_subset (Finset.subset_univ B) fun s _ hs => ?_
          have hgt : ε < x t₀ s := not_le.mp (by simpa [B] using hs)
          exact psi_eq_zero_of_ge hε hgt.le
        rw [hsplitB]
        calc
          ∑ s ∈ B, psi ε (x t₀ s) ≤ ∑ _s ∈ B, psi ε δ := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hge : δ ≤ x t₀ s := by
              rw [← hgt₀]
              exact Finset.inf'_le (fun s' => x t₀ s') (Finset.mem_univ s)
            exact antitoneOn_psi hε hδ (hbdd t₀ ht₀0 s).1 hge
          _ = (B.card : ℝ) * psi ε δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * psi ε δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard t₀ ht₀0) (psi_nonneg hε hδ)
      have hstrict : psi ε δ < psi ε ε' :=
        strictAntiOn_psi hε ⟨hε', (hε'δ.trans hδε).le⟩ ⟨hδ, hδε.le⟩ hε'δ
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      nlinarith
  obtain ⟨δ, hδ, -, hzero⟩ := hind d le_rfl
  refine ⟨δ, hδ, fun t ht s => ?_⟩
  have hcard0 : (univ.filter fun s' => x t s' ≤ δ).card = 0 := by
    have := hzero t ht
    omega
  have hempty := Finset.card_eq_zero.mp hcard0
  have hnotmem : s ∉ univ.filter fun s' => x t s' ≤ δ := by
    rw [hempty]; exact Finset.notMem_empty s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotmem
  exact hnotmem.le

/-- **No boundary `ω`-limit points (single linkage class).** Every `ω`-limit point (`MapClusterPt`)
of a forward trajectory of a single-linkage-class complex-balanced system starting in the positive
orthant lies in the strictly positive orthant. -/
theorem no_boundary_clusterPt_of_hasSingleLinkageClass {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  obtain ⟨δ, hδ, hpers⟩ := persistent_of_hasSingleLinkageClass N hslc hk hcstar hcb hx hx0
  intro s
  have hclosed : IsClosed {z : S → ℝ | δ ≤ z s} :=
    isClosed_le continuous_const (continuous_apply s)
  have hmem : y ∈ {z : S → ℝ | δ ≤ z s} :=
    hclosed.mem_of_mapClusterPt hy ((eventually_ge_atTop 0).mono fun t ht => hpers t ht s)
  exact hδ.trans_le hmem

/-! ### Section 6: Global Attractor Conjecture (Single Linkage Class) -/

private theorem helmholtzRate_continuousAt {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (a : S → ℝ) {z : S → ℝ}
    (hz : ∀ s, 0 < z s) : ContinuousAt (N.helmholtzRate k a) z := by
  have hc (s : S) : ContinuousAt (fun w : S → ℝ => w s) z := (continuous_apply s).continuousAt
  have hf (s : S) : ContinuousAt (fun w : S → ℝ => N.massActionField k w s) z :=
    (continuous_apply s).continuousAt.comp (N.massActionField_contDiff k).continuous.continuousAt
  exact tendsto_finsetSum univ fun s _ =>
    (((hc s).log (hz s).ne').sub continuousAt_const).mul (hf s)

/-- Uniform strict negative upper bound on `helmholtzRate` on a compact positive box minus an
open ball around the unique positive equilibrium in the compatibility class. -/
private theorem uniform_dissipation_box {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {a : S → ℝ} (ha : ∀ s, 0 < a s) (hcb : N.IsComplexBalanced k a)
    (heq : N.massActionField k a = 0) {δ M η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ d > 0, ∀ z : S → ℝ, (∀ s, δ ≤ z s ∧ z s ≤ M) →
      z - a ∈ N.stoichiometricSubspace → η ≤ ‖z - a‖ →
      N.helmholtzRate k a z ≤ -d := by
  classical
  let K := Icc (fun _ : S => δ) (fun _ : S => M) ∩
    (fun z : S → ℝ => z - a) ⁻¹' (N.stoichiometricSubspace : Set (S → ℝ)) ∩
    (fun z : S → ℝ => ‖z - a‖) ⁻¹' Ici η
  have hclosedW : IsClosed (N.stoichiometricSubspace : Set (S → ℝ)) :=
    N.stoichiometricSubspace.isClosed_of_finiteDimensional
  have hK : IsCompact K :=
    (isCompact_Icc.inter_right (hclosedW.preimage (continuous_id.sub continuous_const))).inter_right
      (isClosed_Ici.preimage (continuous_id.sub continuous_const).norm)
  have hpos : ∀ z ∈ K, ∀ s, 0 < z s := fun z hz s => hδ.trans_le (hz.1.1.1 s)
  have hlt : ∀ z ∈ K, N.helmholtzRate k a z < 0 := by
    intro z hz
    have hzp := hpos z hz
    have hne : z ≠ a := by
      intro h; subst z
      have h1 : η ≤ ‖a - a‖ := hz.2
      simp only [sub_self, norm_zero] at h1
      linarith
    have hnot : N.helmholtzRate k a z ≠ 0 := by
      intro h0
      have hzeq := (N.helmholtzRate_eq_zero_iff hk ha hcb hzp).mp h0
      have huniq := N.existsUnique_equilibrium_of_isComplexBalanced hk ha hcb ha
      exact hne (huniq.unique ⟨hzp, hz.1.2, hzeq⟩ ⟨ha, by simp, heq⟩)
    exact lt_of_le_of_ne (N.helmholtzRate_nonpos hk ha hcb hzp) hnot
  by_cases hn : K.Nonempty
  · obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn hn
      (fun z hz => (helmholtzRate_continuousAt N k a (hpos z hz)).neg.continuousWithinAt)
    refine ⟨-N.helmholtzRate k a z, by linarith [hlt z hz], fun w hwbox hwW hwn => ?_⟩
    have hw : w ∈ K := ⟨⟨⟨fun s => (hwbox s).1, fun s => (hwbox s).2⟩, hwW⟩, hwn⟩
    have hm' : -N.helmholtzRate k a z ≤ -N.helmholtzRate k a w := hm hw
    linarith
  · exact ⟨1, one_pos, fun z hzbox hzW hzn => False.elim
      (hn ⟨z, ⟨⟨⟨fun s => (hzbox s).1, fun s => (hzbox s).2⟩, hzW⟩, hzn⟩⟩)⟩

/-- **Global Attractor Conjecture for single-linkage-class systems (Anderson 2011).**
Let `N` be a finite chemical reaction network with a single linkage class, positive rate constants
`k`, and a positive complex-balanced state `c*`. Every forward trajectory `x` on `[0, ∞)` starting
in the positive orthant converges as `t → ∞` to the positive equilibrium `ceq` in its
stoichiometric compatibility class. -/
theorem tendsto_equilibrium_of_hasSingleLinkageClass {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s)
    {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) := by
  have hcbEq : N.IsComplexBalanced k ceq :=
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq
  obtain ⟨M, -, hbdd⟩ := bounded_of_isComplexBalanced N hk hceq hcbEq hx hx0
  obtain ⟨δ, hδ, hpers⟩ := persistent_of_hasSingleLinkageClass N hslc hk hceq hcbEq hx hx0
  have hbox : ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s ∧ x t s ≤ M :=
    fun t ht s => ⟨hpers t ht s, (hbdd t ht s).2⟩
  have hclasses : ∀ t, 0 ≤ t → x t - ceq ∈ N.stoichiometricSubspace := fun t ht => by
    have h1 := solution_sub_mem N k hx ht
    have h2 : x t - ceq = (x t - x 0) - (ceq - x 0) := by abel
    rw [h2]
    exact N.stoichiometricSubspace.sub_mem h1 hclass
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨η, hη, hstable⟩ :=
    Domains.Biology.Dynamics.ComplexBalancedStability.stable_all_classes N hk hceq hcbEq hε
  obtain ⟨d, hd, hbound⟩ := uniform_dissipation_box N hk hceq hcbEq heq hδ hη
  have hentry : ∃ u, 0 ≤ u ∧ ‖x u - ceq‖ < η := by
    by_contra hbad
    have hfar : ∀ t, 0 ≤ t → η ≤ ‖x t - ceq‖ := by
      simpa only [not_exists, not_and, not_lt] using hbad
    let T : ℝ := (energy ceq (x 0) + 1) / d
    have hT : 0 ≤ T := by
      have hE0 := energy_nonneg hceq hx0
      dsimp [T]; positivity
    have hder : ∀ t, 0 ≤ t →
        HasDerivAt (fun v => energy ceq (x v) + d * v) (N.helmholtzRate k ceq (x t) + d) t :=
      fun t ht => ((N.hasDerivAt_pseudoHelmholtz ceq (hx t ht)
        (fun s => (hbdd t ht s).1)).sub_const _).add (hasDerivAt_const_mul d)
    have hmono : AntitoneOn (fun t => energy ceq (x t) + d * t) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht => (hder t ht.1).continuousAt.continuousWithinAt)
      · exact fun t ht => (hder t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        rw [(hder t ht0).deriv]
        have := hbound (x t) (hbox t ht0) (hclasses t ht0) (hfar t ht0)
        linarith
    have hle := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hnn := energy_nonneg hceq (fun s => (hbdd T hT s).1)
    have hmul : d * T = energy ceq (x 0) + 1 := by dsimp [T]; field_simp [hd.ne']
    change energy ceq (x T) + d * T ≤ energy ceq (x 0) + d * 0 at hle
    rw [hmul, mul_zero, add_zero] at hle
    linarith
  obtain ⟨u, hu, hu_near⟩ := hentry
  let y : ℝ → S → ℝ := fun t => x (t + u)
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (N.massActionField k (y t)) t := fun t ht => by
    have h := (hx (t + u) (by linarith)).scomp t ((hasDerivAt_id t).add_const u)
    simpa [y, Function.comp_def] using h
  have hy0 : ‖y 0 - ceq‖ < η := by simpa [y] using hu_near
  refine ⟨u, fun t ht => ?_⟩
  have hnorm := hstable y hy hy0 (t - u) (by linarith)
  simpa [y, sub_add_cancel, dist_eq_norm] using hnorm

/-- **Global Attractor Conjecture (existence, uniqueness, and global attraction).** For a
single-linkage-class complex-balanced mass-action system with positive rate constants `k`, every
positive stoichiometric compatibility class `(x₀ + 𝒮) ∩ ℝ_{> 0}^S` contains a unique positive
equilibrium `ceq` (which is complex balanced), and every global forward trajectory starting at
`x₀` converges to `ceq` as `t → ∞`. -/
theorem globalAttractor_of_hasSingleLinkageClass {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hslc : HasSingleLinkageClass N)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k ceq = 0 ∧ N.IsComplexBalanced k ceq ∧
      ∀ x : ℝ → S → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq⟩, huniq⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq,
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq,
    fun x hx0 hx => tendsto_equilibrium_of_hasSingleLinkageClass N hslc hk hcstar hcb hx
      (hx0 ▸ hx₀) hceq (hx0 ▸ hclass) heq⟩,
    fun y ⟨hy, hyClass, hyEq, _, _⟩ => huniq y ⟨hy, hyClass, hyEq⟩⟩

end Domains.Biology.Dynamics.AndersonSingleLinkageGAC
