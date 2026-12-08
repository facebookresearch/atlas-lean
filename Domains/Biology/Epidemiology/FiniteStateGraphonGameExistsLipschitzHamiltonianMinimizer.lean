/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FiniteStateGraphonGame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Finite-state graphon games: the Hamiltonian minimizer is locally Lipschitz

For control-affine rates `Q^x(a, z) = Q₁(z) + a Q₂(z)` with locally Lipschitz `Q₂`, and
running costs that are `C¹` and uniformly strongly convex in the control on a compact
interval `A = [a₀, a₁]`, with `∂ₐ f` locally Lipschitz in `(t, z)` uniformly in `a`, the
Hamiltonian minimizer is Lipschitz on every bounded set of `(t, z, h)`
(`exists_lipschitz_hamiltonianMinimizer`, source Lemma A.1). The proof combines quadratic
growth of each strongly convex objective away from its minimizer (via the midpoint
inequality) with a mean-value bound on the difference of the running costs and uniform
Lipschitz and sup bounds for `Q₂` on the compact aggregate box. All auxiliary facts are
private helpers; the only public declaration is the main theorem.

## References

* A. Aurell, R. Carmona, G. Dayanıklı, M. Laurière, *Finite State Graphon Games with Applications
  to Epidemics*, arXiv:2106.07859 (2021), Lemma A.1, §2.3 and Theorems 2.6 and 2.8,
  <https://doi.org/10.48550/arXiv.2106.07859>; Dyn. Games Appl. 12 (2022), 49–81.
-/

open MeasureTheory Set Matrix ProbabilityTheory
open Domains.Biology.Epidemiology.FiniteStateGraphonGame

@[expose] public section

namespace Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer

/-- Quadratic growth of a strongly-convex-plus-linear objective away from its minimizer:
if `φ = K + c * · + f` on `Icc a₀ a₁` with `f` `μ`-strongly convex, and `p` minimizes `φ`,
then `φ q - φ p ≥ μ / 4 * |p - q| ^ 2`. This follows from the midpoint inequality for `f`
and minimality of `p` applied at the midpoint `(p + q) / 2`. -/
private theorem quadGrowth_of_strongConvexOn {f : ℝ → ℝ} {a₀ a₁ μ : ℝ} {p q : ℝ}
    (hconv : StrongConvexOn (Icc a₀ a₁) μ f)
    (hp : p ∈ Icc a₀ a₁) (hq : q ∈ Icc a₀ a₁)
    (φ : ℝ → ℝ) (K c : ℝ)
    (hφ : ∀ u ∈ Icc a₀ a₁, φ u = K + u * c + f u)
    (hmin : ∀ u ∈ Icc a₀ a₁, φ p ≤ φ u) :
    μ / 4 * |p - q| ^ 2 ≤ φ q - φ p := by
  obtain ⟨-, hsc⟩ := hconv
  have hmid := hsc hp hq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [Real.norm_eq_abs] at hmid
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have hmid_mem : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * q ∈ Icc a₀ a₁ := by
    constructor <;> simp only [mem_Icc] at * <;> linarith
  have hmin_mid := hmin _ hmid_mem
  have hφp := hφ p ⟨hp0, hp1⟩
  have hφq := hφ q ⟨hq0, hq1⟩
  have hφm := hφ _ hmid_mem
  have hmid_c : ((1 / 2 : ℝ) * p + (1 / 2 : ℝ) * q) * c = (p * c + q * c) / 2 := by ring
  linarith [hmid, hmin_mid, hφp, hφq, hφm, hmid_c]

/-- Mean-value bound: if `|deriv g| ≤ D` on `Icc a₀ a₁`, then `g` is `D`-Lipschitz there.
The ordered cases follow from Lagrange's mean value theorem; the diagonal case is trivial. -/
private theorem lipschitz_of_deriv_le {g : ℝ → ℝ} {a₀ a₁ : ℝ} {p q D : ℝ}
    (hg : Differentiable ℝ g)
    (hp : p ∈ Icc a₀ a₁) (hq : q ∈ Icc a₀ a₁)
    (hderiv : ∀ ξ ∈ Icc a₀ a₁, |deriv g ξ| ≤ D) :
    |g q - g p| ≤ D * |p - q| := by
  rcases eq_or_ne p q with rfl | hne
  · rw [sub_self, sub_self, abs_zero, mul_zero]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hderiv_eq⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn
        hg.differentiableOn
      have hξmem : ξ ∈ Icc a₀ a₁ :=
        Icc_subset_Icc hp.1 hq.2 (Ioo_subset_Icc_self hξ)
      have hne' : (q : ℝ) - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hmul : deriv g ξ * (q - p) = g q - g p := by
        rw [hderiv_eq, div_mul_cancel₀ _ hne']
      calc |g q - g p| = |deriv g ξ * (q - p)| := by rw [hmul]
        _ = |deriv g ξ| * |q - p| := abs_mul _ _
        _ ≤ D * |p - q| := by
          rw [abs_sub_comm q p]
          exact mul_le_mul_of_nonneg_right (hderiv ξ hξmem) (abs_nonneg _)
    · obtain ⟨ξ, hξ, hderiv_eq⟩ := exists_deriv_eq_slope g hgt hg.continuous.continuousOn
        hg.differentiableOn
      have hξmem : ξ ∈ Icc a₀ a₁ :=
        Icc_subset_Icc hq.1 hp.2 (Ioo_subset_Icc_self hξ)
      have hne' : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hmul : deriv g ξ * (p - q) = g p - g q := by
        rw [hderiv_eq, div_mul_cancel₀ _ hne']
      calc |g q - g p| = |g p - g q| := abs_sub_comm _ _
        _ = |deriv g ξ * (p - q)| := by rw [hmul]
        _ = |deriv g ξ| * |p - q| := abs_mul _ _
        _ ≤ D * |p - q| :=
          mul_le_mul_of_nonneg_right (hderiv ξ hξmem) (abs_nonneg _)

/-- Lipschitz bound for minimizers of strongly convex objectives with linear perturbations:
if `φᵢ = Kᵢ + cᵢ * · + fᵢ` on `Icc a₀ a₁` with `fᵢ` `μ`-strongly convex and differentiable,
`p` minimizes `φ₁`, `q` minimizes `φ₂`, and `|deriv f₁ - deriv f₂| ≤ D` on the interval,
then `|p - q| ≤ (2 / μ) * (D + |c₁ - c₂|)`. The two quadratic-growth inequalities add up
to a bound in terms of the cost difference, which the mean-value theorem controls. -/
private theorem argmin_lipschitz {f₁ f₂ : ℝ → ℝ} {a₀ a₁ μ : ℝ} {p q : ℝ}
    (hμ : 0 < μ)
    (hdiff₁ : Differentiable ℝ f₁) (hdiff₂ : Differentiable ℝ f₂)
    (hconv₁ : StrongConvexOn (Icc a₀ a₁) μ f₁)
    (hconv₂ : StrongConvexOn (Icc a₀ a₁) μ f₂)
    (hp : p ∈ Icc a₀ a₁) (hq : q ∈ Icc a₀ a₁)
    (φ₁ φ₂ : ℝ → ℝ) (K₁ K₂ c₁ c₂ : ℝ)
    (hφ₁ : ∀ u ∈ Icc a₀ a₁, φ₁ u = K₁ + u * c₁ + f₁ u)
    (hφ₂ : ∀ u ∈ Icc a₀ a₁, φ₂ u = K₂ + u * c₂ + f₂ u)
    (hmin₁ : ∀ u ∈ Icc a₀ a₁, φ₁ p ≤ φ₁ u)
    (hmin₂ : ∀ u ∈ Icc a₀ a₁, φ₂ q ≤ φ₂ u)
    {D : ℝ} (hD : 0 ≤ D)
    (hderiv : ∀ ξ ∈ Icc a₀ a₁, |deriv f₁ ξ - deriv f₂ ξ| ≤ D) :
    |p - q| ≤ (2 / μ) * (D + |c₁ - c₂|) := by
  have hg : Differentiable ℝ (f₁ - f₂) := hdiff₁.sub hdiff₂
  have hderiv_g : ∀ ξ ∈ Icc a₀ a₁, |deriv (f₁ - f₂) ξ| ≤ D := by
    intro ξ hξ
    rw [deriv_sub hdiff₁.differentiableAt hdiff₂.differentiableAt]
    exact hderiv ξ hξ
  have hmvt : |(f₁ q - f₂ q) - (f₁ p - f₂ p)| ≤ D * |p - q| := by
    have h := lipschitz_of_deriv_le hg hp hq hderiv_g
    simpa [Pi.sub_apply] using h
  have h1 := quadGrowth_of_strongConvexOn hconv₁ hp hq φ₁ K₁ c₁ hφ₁ hmin₁
  have h2 := quadGrowth_of_strongConvexOn hconv₂ hq hp φ₂ K₂ c₂ hφ₂ hmin₂
  rw [abs_sub_comm q p] at h2
  have hdecomp : (φ₁ q - φ₂ q) - (φ₁ p - φ₂ p)
      = ((f₁ q - f₂ q) - (f₁ p - f₂ p)) + (q - p) * (c₁ - c₂) := by
    rw [hφ₁ q hq, hφ₁ p hp, hφ₂ q hq, hφ₂ p hp]
    ring
  have hG : (f₁ q - f₂ q) - (f₁ p - f₂ p) ≤ D * |p - q| :=
    le_trans (le_abs_self _) hmvt
  have hlin : (q - p) * (c₁ - c₂) ≤ |c₁ - c₂| * |p - q| := by
    calc (q - p) * (c₁ - c₂) ≤ |(q - p) * (c₁ - c₂)| := le_abs_self _
      _ = |q - p| * |c₁ - c₂| := abs_mul _ _
      _ = |c₁ - c₂| * |p - q| := by rw [abs_sub_comm q p, mul_comm]
  have hK : μ / 2 * |p - q| ^ 2 ≤ (D + |c₁ - c₂|) * |p - q| := by
    have h12 : μ / 4 * |p - q| ^ 2 + μ / 4 * |p - q| ^ 2
        ≤ (φ₁ q - φ₁ p) + (φ₂ p - φ₂ q) := add_le_add h1 h2
    have hsum : (φ₁ q - φ₁ p) + (φ₂ p - φ₂ q) = (φ₁ q - φ₂ q) - (φ₁ p - φ₂ p) := by ring
    rw [hsum, hdecomp] at h12
    have hsplit : μ / 2 * |p - q| ^ 2 = μ / 4 * |p - q| ^ 2 + μ / 4 * |p - q| ^ 2 := by ring
    rw [hsplit]
    calc μ / 4 * |p - q| ^ 2 + μ / 4 * |p - q| ^ 2
        ≤ ((f₁ q - f₂ q) - (f₁ p - f₂ p)) + (q - p) * (c₁ - c₂) := h12
      _ ≤ D * |p - q| + |c₁ - c₂| * |p - q| := add_le_add hG hlin
      _ = (D + |c₁ - c₂|) * |p - q| := by ring
  have hμ2 : (0 : ℝ) < μ / 2 := by linarith
  have hμne : μ ≠ 0 := ne_of_gt hμ
  by_cases hr : |p - q| = 0
  · rw [hr]
    positivity
  · have hpos : (0 : ℝ) < |p - q| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hr)
    have hcan : μ / 2 * |p - q| ≤ D + |c₁ - c₂| := by
      have h1' : (μ / 2 * |p - q|) * |p - q| ≤ (D + |c₁ - c₂|) * |p - q| := by
        have hK' := hK
        rw [pow_two] at hK'
        linarith
      exact le_of_mul_le_mul_right h1' hpos
    calc |p - q| = (μ / 2 * |p - q|) / (μ / 2) := by field_simp
      _ ≤ (D + |c₁ - c₂|) / (μ / 2) := by gcongr
      _ = (2 / μ) * (D + |c₁ - c₂|) := by field_simp

/-- Uniform Lipschitz and sup bounds for the entries of `Q₂` on the box `Icc (-Cz) Cz`:
local Lipschitzness gives a Lipschitz constant on the compact box, and continuity gives a
uniform sup bound; both are summed over the finitely many entries. -/
private theorem boxBounds_of_locallyLipschitz {E : Type*} [Finite E]
    (Q₂ : ℝ → Matrix E E ℝ) (hQ₂ : ∀ e e', LocallyLipschitz fun z => Q₂ z e e')
    (Cz : ℝ) :
    ∃ LQ BQ : ℝ, 0 ≤ LQ ∧ 0 ≤ BQ ∧
      (∀ e e' z z', z ∈ Icc (-Cz) Cz → z' ∈ Icc (-Cz) Cz →
        |Q₂ z e e' - Q₂ z' e e'| ≤ LQ * |z - z'|) ∧
      (∀ e e' z, z ∈ Icc (-Cz) Cz → |Q₂ z e e'| ≤ BQ) := by
  let _ := Fintype.ofFinite E
  have hlip : ∀ e e', ∃ K, LipschitzOnWith K (fun z => Q₂ z e e') (Icc (-Cz) Cz) :=
    fun e e' => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      (hQ₂ e e').locallyLipschitzOn
  have hbdd : ∀ e e', ∃ B, ∀ z ∈ Icc (-Cz) Cz, ‖Q₂ z e e'‖ ≤ B := fun e e' =>
    isCompact_Icc.exists_bound_of_continuousOn (hQ₂ e e').continuous.continuousOn
  choose K hK using hlip
  choose B hB using hbdd
  refine ⟨∑ p : E × E, (K p.1 p.2 : ℝ), ∑ p : E × E, |B p.1 p.2|, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · intro e e' z z' hz hz'
    have h := (hK e e').dist_le_mul _ hz _ hz'
    rw [Real.dist_eq, Real.dist_eq] at h
    calc |Q₂ z e e' - Q₂ z' e e'| ≤ (K e e' : ℝ) * |z - z'| := h
      _ ≤ (∑ p : E × E, (K p.1 p.2 : ℝ)) * |z - z'| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun p : E × E => (K p.1 p.2 : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
          (Finset.mem_univ (e, e'))
  · intro e e' z hz
    have h := hB e e' z hz
    rw [Real.norm_eq_abs] at h
    calc |Q₂ z e e'| ≤ B e e' := h
      _ ≤ |B e e'| := le_abs_self _
      _ ≤ ∑ p : E × E, |B p.1 p.2| :=
        Finset.single_le_sum (s := Finset.univ) (f := fun p : E × E => |B p.1 p.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (e, e'))

/-- The Hamiltonian splits into an `a`-independent part, `a` times the `Q₂` contribution,
and the running cost, using the control-affine form of the rates. -/
private theorem hamiltonian_affine_split {E : Type*} [Fintype E] (M : Model E) (x : ℝ)
    {Q₁ Q₂ : ℝ → Matrix E E ℝ}
    (hQ : ∀ a ∈ M.A, ∀ z, M.rateMatrix x a z = Q₁ z + a • Q₂ z)
    (t : ℝ) (e : E) (z : ℝ) (h : E → ℝ) (a : ℝ) (ha : a ∈ M.A) :
    M.hamiltonian x t e z h a
      = ((Q₁ z) *ᵥ h) e + a * (((Q₂ z) *ᵥ h) e) + M.f x t e z a := by
  simp only [Model.hamiltonian, hQ a ha z, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The Hamiltonian minimizer is locally Lipschitz** (Aurell et al., Lemma A.1). Let player `x`
have control set `A = [a₀, a₁]`, rates `Q^x(a, z) = Q₁(z) + a Q₂(z)` for `a ∈ A` with locally
Lipschitz entries of `Q₂`, and a running cost `a ↦ f^x(t, e, z, a)` that is `C¹` and strongly
convex on `A` with a modulus `μ > 0` independent of `(t, e, z)`, whose derivative `∂ₐ f` is
Lipschitz in `(t, z)` on bounded sets uniformly in `a ∈ A` and `e`. Then a Hamiltonian minimizer
`â` is Lipschitz on `[0, T] × [-C_z, C_z] × [-C_h, C_h]^E`, with a constant depending on
`T, C_z, C_h`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Condition 2.7 and
Lemma A.1. -/
public theorem exists_lipschitz_hamiltonianMinimizer {E : Type*} [Fintype E] (M : Model E)
    {a₀ a₁ : ℝ} (hA : M.A = Icc a₀ a₁) (x : ℝ) {Q₁ Q₂ : ℝ → Matrix E E ℝ}
    (hQ : ∀ a ∈ M.A, ∀ z, M.rateMatrix x a z = Q₁ z + a • Q₂ z)
    (hQ₂ : ∀ e e', LocallyLipschitz fun z => Q₂ z e e')
    (hdiff : ∀ t e z, ContDiff ℝ 1 (M.f x t e z)) {μ : ℝ} (hμ : 0 < μ)
    (hconv : ∀ t e z, StrongConvexOn M.A μ (M.f x t e z))
    (hdf : ∀ R : ℝ, ∃ C : ℝ, ∀ e, ∀ a ∈ M.A, ∀ t t' z z', |t| ≤ R → |t'| ≤ R → |z| ≤ R →
      |z'| ≤ R → |deriv (M.f x t e z) a - deriv (M.f x t' e z') a| ≤ C * (|t - t'| + |z - z'|))
    {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ} (hâ : M.IsHamiltonianMinimizer â) (Cz Ch : ℝ) :
    ∃ L : ℝ, ∀ e, ∀ t ∈ Icc 0 M.T, ∀ t' ∈ Icc 0 M.T, ∀ z ∈ Icc (-Cz) Cz, ∀ z' ∈ Icc (-Cz) Cz,
      ∀ h h' : E → ℝ, (∀ e', |h e'| ≤ Ch) → (∀ e', |h' e'| ≤ Ch) →
        |â x t e z h - â x t' e z' h'| ≤ L * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) := by
  obtain ⟨Cdf0, hCdf0⟩ := hdf (max |M.T| |Cz|)
  obtain ⟨LQ, BQ, hLQnn, hBQnn, hQlip, hQbdd⟩ := boxBounds_of_locallyLipschitz Q₂ hQ₂ Cz
  have hCdfnn : (0 : ℝ) ≤ |Cdf0| := abs_nonneg _
  have hMnn : (0 : ℝ) ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0) :=
    le_trans hCdfnn (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨(2 / μ) * (3 * max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)), ?_⟩
  intro e t ht t' ht' z hz z' hz' h h' _hh hh'
  have htabs : ∀ s ∈ Icc (0 : ℝ) M.T, |s| ≤ |M.T| := by
    intro s hs
    rw [abs_le]
    refine ⟨?_, le_trans hs.2 (le_abs_self _)⟩
    linarith [hs.1, abs_nonneg M.T]
  have htR : |t| ≤ max |M.T| |Cz| := le_trans (htabs t ht) (le_max_left _ _)
  have ht'R : |t'| ≤ max |M.T| |Cz| := le_trans (htabs t' ht') (le_max_left _ _)
  have hzR : |z| ≤ max |M.T| |Cz| :=
    le_trans (le_trans (abs_le.mpr ⟨hz.1, hz.2⟩) (le_abs_self Cz)) (le_max_right _ _)
  have hz'R : |z'| ≤ max |M.T| |Cz| :=
    le_trans (le_trans (abs_le.mpr ⟨hz'.1, hz'.2⟩) (le_abs_self Cz)) (le_max_right _ _)
  have ha₁ : â x t e z h ∈ Icc a₀ a₁ := by
    rw [← hA]
    exact (hâ x t e z h).1
  have ha₂ : â x t' e z' h' ∈ Icc a₀ a₁ := by
    rw [← hA]
    exact (hâ x t' e z' h').1
  have hdiff₁ : Differentiable ℝ (M.f x t e z) := (hdiff t e z).differentiable_one
  have hdiff₂ : Differentiable ℝ (M.f x t' e z') := (hdiff t' e z').differentiable_one
  have hconv₁ : StrongConvexOn (Icc a₀ a₁) μ (M.f x t e z) := by
    rw [← hA]
    exact hconv t e z
  have hconv₂ : StrongConvexOn (Icc a₀ a₁) μ (M.f x t' e z') := by
    rw [← hA]
    exact hconv t' e z'
  have hφ₁ : ∀ u ∈ Icc a₀ a₁, M.hamiltonian x t e z h u
      = ((Q₁ z) *ᵥ h) e + u * (((Q₂ z) *ᵥ h) e) + M.f x t e z u := by
    intro u hu
    have huM : u ∈ M.A := by
      rw [hA]
      exact hu
    exact hamiltonian_affine_split M x hQ t e z h u huM
  have hφ₂ : ∀ u ∈ Icc a₀ a₁, M.hamiltonian x t' e z' h' u
      = ((Q₁ z') *ᵥ h') e + u * (((Q₂ z') *ᵥ h') e) + M.f x t' e z' u := by
    intro u hu
    have huM : u ∈ M.A := by
      rw [hA]
      exact hu
    exact hamiltonian_affine_split M x hQ t' e z' h' u huM
  have hmin₁ : ∀ u ∈ Icc a₀ a₁,
      M.hamiltonian x t e z h (â x t e z h) ≤ M.hamiltonian x t e z h u := by
    intro u hu
    have huM : u ∈ M.A := by
      rw [hA]
      exact hu
    exact (hâ x t e z h).2 u huM
  have hmin₂ : ∀ u ∈ Icc a₀ a₁,
      M.hamiltonian x t' e z' h' (â x t' e z' h') ≤ M.hamiltonian x t' e z' h' u := by
    intro u hu
    have huM : u ∈ M.A := by
      rw [hA]
      exact hu
    exact (hâ x t' e z' h').2 u huM
  have hDnn : (0 : ℝ) ≤ |Cdf0| * (|t - t'| + |z - z'|) := by positivity
  have hderiv : ∀ ξ ∈ Icc a₀ a₁,
      |deriv (M.f x t e z) ξ - deriv (M.f x t' e z') ξ|
        ≤ |Cdf0| * (|t - t'| + |z - z'|) := by
    intro ξ hξ
    have hξM : ξ ∈ M.A := by
      rw [hA]
      exact hξ
    have hbd := hCdf0 e ξ hξM t t' z z' htR ht'R hzR hz'R
    calc |deriv (M.f x t e z) ξ - deriv (M.f x t' e z') ξ|
        ≤ Cdf0 * (|t - t'| + |z - z'|) := hbd
      _ ≤ |Cdf0| * (|t - t'| + |z - z'|) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hmain := argmin_lipschitz hμ hdiff₁ hdiff₂ hconv₁ hconv₂ ha₁ ha₂
    (M.hamiltonian x t e z h) (M.hamiltonian x t' e z' h')
    (((Q₁ z) *ᵥ h) e) (((Q₁ z') *ᵥ h') e) (((Q₂ z) *ᵥ h) e) (((Q₂ z') *ᵥ h') e)
    hφ₁ hφ₂ hmin₁ hmin₂ hDnn hderiv
  have hcsplit : ((Q₂ z) *ᵥ h) e - ((Q₂ z') *ᵥ h') e
      = ∑ e', (Q₂ z e e' * h e' - Q₂ z' e e' * h' e') := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  have hcsum : |((Q₂ z) *ᵥ h) e - ((Q₂ z') *ᵥ h') e|
      ≤ ∑ e', (|Q₂ z e e'| * |h e' - h' e'| + |Q₂ z e e' - Q₂ z' e e'| * |h' e'|) := by
    rw [hcsplit]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e' _ => ?_)
    have hterm : Q₂ z e e' * h e' - Q₂ z' e e' * h' e'
        = Q₂ z e e' * (h e' - h' e') + (Q₂ z e e' - Q₂ z' e e') * h' e' := by ring
    calc |Q₂ z e e' * h e' - Q₂ z' e e' * h' e'|
        = |Q₂ z e e' * (h e' - h' e') + (Q₂ z e e' - Q₂ z' e e') * h' e'| := by rw [hterm]
      _ ≤ |Q₂ z e e' * (h e' - h' e')| + |(Q₂ z e e' - Q₂ z' e e') * h' e'| :=
        abs_add_le _ _
      _ = |Q₂ z e e'| * |h e' - h' e'| + |Q₂ z e e' - Q₂ z' e e'| * |h' e'| := by
        rw [abs_mul, abs_mul]
  have hb1 : ∑ e', |Q₂ z e e'| * |h e' - h' e'| ≤ BQ * ∑ e', |h e' - h' e'| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum
      (fun e' _ => mul_le_mul_of_nonneg_right (hQbdd e e' z hz) (abs_nonneg _))
  have hb2 : ∑ e', |Q₂ z e e' - Q₂ z' e e'| * |h' e'|
      ≤ ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'| := by
    have hterm : ∀ e', |Q₂ z e e' - Q₂ z' e e'| * |h' e'|
        ≤ (LQ * |z - z'|) * max Ch 0 := by
      intro e'
      have hh'' : |h' e'| ≤ max Ch 0 := le_trans (hh' e') (le_max_left _ _)
      have hnn : (0 : ℝ) ≤ LQ * |z - z'| := by positivity
      exact mul_le_mul (hQlip e e' z z' hz hz') hh'' (abs_nonneg _) hnn
    calc ∑ e', |Q₂ z e e' - Q₂ z' e e'| * |h' e'|
        ≤ ∑ e', (LQ * |z - z'|) * max Ch 0 := Finset.sum_le_sum (fun e' _ => hterm e')
      _ = ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'| := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hcline : |((Q₂ z) *ᵥ h) e - ((Q₂ z') *ᵥ h') e|
      ≤ BQ * ∑ e', |h e' - h' e'|
        + ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'| := by
    calc |((Q₂ z) *ᵥ h) e - ((Q₂ z') *ᵥ h') e|
        ≤ ∑ e', (|Q₂ z e e'| * |h e' - h' e'|
          + |Q₂ z e e' - Q₂ z' e e'| * |h' e'|) := hcsum
      _ = ∑ e', |Q₂ z e e'| * |h e' - h' e'|
          + ∑ e', |Q₂ z e e' - Q₂ z' e e'| * |h' e'| := Finset.sum_add_distrib
      _ ≤ BQ * ∑ e', |h e' - h' e'|
          + ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'| := add_le_add hb1 hb2
  have hXnn : (0 : ℝ) ≤ |t - t'| + |z - z'| := by positivity
  have hSnn : (0 : ℝ) ≤ ∑ e', |h e' - h' e'| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hZnn : (0 : ℝ) ≤ |z - z'| := abs_nonneg _
  have hCdfM : |Cdf0|
      ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hBQM : BQ ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hMQM : (Fintype.card E : ℝ) * LQ * max Ch 0
      ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0) := le_max_right _ _
  have e1 : |Cdf0| * (|t - t'| + |z - z'|)
      ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) :=
    mul_le_mul hCdfM (le_add_of_nonneg_right hSnn) hXnn hMnn
  have e2 : BQ * ∑ e', |h e' - h' e'|
      ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) :=
    mul_le_mul hBQM (le_add_of_nonneg_left hXnn) hSnn hMnn
  have hZXS : |z - z'| ≤ |t - t'| + |z - z'| + ∑ e', |h e' - h' e'| :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right hSnn)
  have e3 : ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'|
      ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) :=
    mul_le_mul hMQM hZXS hZnn hMnn
  have hM1 : |Cdf0| * (|t - t'| + |z - z'|)
      + (BQ * ∑ e', |h e' - h' e'|
        + ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'|)
      ≤ (3 * max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0))
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) := by
    calc |Cdf0| * (|t - t'| + |z - z'|)
          + (BQ * ∑ e', |h e' - h' e'|
            + ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'|)
        = |Cdf0| * (|t - t'| + |z - z'|) + BQ * ∑ e', |h e' - h' e'|
          + ((Fintype.card E : ℝ) * LQ * max Ch 0) * |z - z'| := by ring
      _ ≤ max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)
            * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|)
          + max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)
            * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|)
          + max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)
            * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) :=
        add_le_add (add_le_add e1 e2) e3
      _ = (3 * max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0))
          * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) := by ring
  have hle : |Cdf0| * (|t - t'| + |z - z'|) + |((Q₂ z) *ᵥ h) e - ((Q₂ z') *ᵥ h') e|
      ≤ (3 * max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0))
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) :=
    le_trans (add_le_add (le_refl _) hcline) hM1
  calc |â x t e z h - â x t' e z' h'|
      ≤ (2 / μ) * (|Cdf0| * (|t - t'| + |z - z'|)
        + |((Q₂ z) *ᵥ h) e - ((Q₂ z') *ᵥ h') e|) := hmain
    _ ≤ (2 / μ) * ((3 * max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0))
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((2 / μ) * (3 * max (max |Cdf0| BQ) ((Fintype.card E : ℝ) * LQ * max Ch 0)))
        * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) := by ring

end Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer
