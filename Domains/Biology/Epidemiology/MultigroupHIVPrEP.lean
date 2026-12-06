/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.InvariantRegions
public import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
public import MathlibExt.LinearAlgebra.Matrix.MetzlerDecayCertificate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A multigroup HIV model with PrEP: invariance, threshold and global stability

Piazzola, Safdar, Viguerie and Gumel model sexual HIV transmission among risk groups `j` (MSM,
high- and low-risk heterosexual females, heterosexual males) with susceptible and infected numbers
`S_j`, `I_j`, recruitment rates `Π_j`, natural death rate `μ`, disease-induced death rates `δ_j`
and a fraction `ε_j` of susceptibles on fully effective PrEP (their system (2)). This file works
with any finite type `G` of groups and any transmission matrix `B`: with group sizes
`N_m = S_m + I_m` and force of infection `λ_j = ∑_m B j m * I_m / N_m`,

  `S_j' = Π_j - (1 - ε_j) λ_j S_j - μ S_j`,   `I_j' = (1 - ε_j) λ_j S_j - (μ + δ_j) I_j`.

States are `x : G ⊕ G → ℝ` with `I_j = x (Sum.inl j)` and `S_j = x (Sum.inr j)`, and
`sourceContact` is the transmission matrix of the source's four-group network.

## Main results

* `nonneg_of_hasDerivAt`, `totalPop_le`, `omega_of_hasDerivAt`, `eventually_totalPop_le`
  (Theorem 2.1): let `Π_j ≥ 0`, `B ≥ 0` and `ε_j ≤ 1`. A solution along which every group is
  nonempty and whose initial entries are nonnegative keeps nonnegative entries. If also `μ > 0`
  and `δ_j ≥ 0`, it satisfies `N(t) ≤ Π/μ + (N(t₀) - Π/μ) e^{-μ (t - t₀)}` with `Π = ∑_j Π_j`, it
  stays in `Ω = {x ≥ 0 : N ≤ Π/μ}` once there, and on `[t₀, ∞)` it eventually has
  `N ≤ Π/μ + η` for every `η > 0`.
* `controlReproductionNumber`, `dfe_stable`, `exists_re_pos_jacobianDFE`, `dfe_unstable`
  (Theorem 2.2): let `μ > 0`, `Π_j > 0`, `δ_j ≥ 0`, `B ≥ 0` and `ε_j ≤ 1`, and let `𝓔₀` be the
  state with `S_j = Π_j/μ` and `I_j = 0`. If `ℝ_c = ρ(F V⁻¹) < 1`, every state near `𝓔₀` starts a
  solution on `[0, ∞)`, and every such solution converges to `𝓔₀` exponentially. If `ℝ_c > 1`,
  the Jacobian at `𝓔₀` has an eigenvalue with positive real part; if moreover the off-diagonal
  support of `F` is strongly connected, then solutions starting at suitable nonnegative states
  arbitrarily close to `𝓔₀` all leave a fixed ball around `𝓔₀`.
* `groupSize_eq_of_fieldOf`, `limit_globalExpStable` (Theorem B.1): if `μ > 0` and `δ_j = 0`,
  every group size satisfies `N_j(t) = Π_j/μ + (N_j(0) - Π_j/μ) e^{-μ t}`. For the limiting system
  with `N_j` fixed at `Π_j/μ`, if moreover `Π_j > 0`, `B ≥ 0`, `ε_j ≤ 1` and `ℝ_c < 1`, every
  solution starting in `Ω* = {x ∈ Ω : S_j ≤ Π_j/μ}` stays in `Ω*` and converges to `𝓔₀`
  exponentially.

## Implementation notes

Nonnegativity applies the base orthant invariance theorem to a smooth field that agrees with the
standard-incidence field wherever every `N_m` is at least a positive bound, so no estimate of
`I_m / N_m` near `N_m = 0` is needed. Local stability reuses the base next-generation matrix
results. Instability uses a positive left Perron vector `u` of `F - V` and the linear function
`∑_j u_j I_j`, which grows exponentially near `𝓔₀`. The global result uses
`w = 1ᵀ (V - F)⁻¹`, whose entries are at least `1 / μ` because `V - F` is a nonsingular M-matrix.

## References

* C. Piazzola, S. Safdar, A. Viguerie and A. B. Gumel, *Analytical and numerical methods for
  spillover effects in prioritized PrEP for HIV prevention*, arXiv:2508.08035v3 (2026),
  system (2), Theorems 2.1 and 2.2, Appendix B.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Matrix Filter Topology Set

namespace Domains.Biology.Epidemiology.MultigroupHIVPrEP

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

variable {G : Type*} [Fintype G]

/-- **Parameters of the multigroup HIV model with PrEP.** For a type `G` of risk groups, a
parameter set `P : Params G` gives the recruitment rate `Π_j = P.recruit j` of each group `j`, the
natural death rate `μ = P.mu`, the disease-induced death rate `δ_j = P.delta j`, the fraction
`ε_j = P.prep j` of susceptibles of group `j` on PrEP (taken fully effective) and the transmission
matrix `B = P.contact`, whose entry `B j m` is the rate at which a susceptible of group `j` meets
and is infected by an infected member of group `m` per unit prevalence of group `m`. -/
structure Params (G : Type*) where
  /-- Recruitment rate `Π_j` of group `j`. -/
  recruit : G → ℝ
  /-- Natural death rate `μ`. -/
  mu : ℝ
  /-- Disease-induced death rate `δ_j` of group `j`. -/
  delta : G → ℝ
  /-- Fraction `ε_j` of group `j` on PrEP. -/
  prep : G → ℝ
  /-- Transmission matrix `B`. -/
  contact : Matrix G G ℝ

/-- **Group size.** For a state `x : G ⊕ G → ℝ`, whose entry `x (Sum.inl j)` is the number
`I_j` of infected and `x (Sum.inr j)` the number `S_j` of susceptibles of group `j`, the size of
group `j` is `N_j = S_j + I_j`. -/
def groupSize (x : G ⊕ G → ℝ) (j : G) : ℝ := x (Sum.inr j) + x (Sum.inl j)

/-- **Total population.** For a state `x : G ⊕ G → ℝ` (infected `I_j = x (Sum.inl j)`,
susceptible `S_j = x (Sum.inr j)`), the total population is `N = ∑_j (S_j + I_j)`. -/
def totalPop (x : G ⊕ G → ℝ) : ℝ := ∑ j, groupSize x j

/-- **Prevalence.** For a state `x : G ⊕ G → ℝ` (infected `I_m = x (Sum.inl m)`, susceptible
`S_m = x (Sum.inr m)`), the prevalence of group `m` is `I_m / N_m` with `N_m = S_m + I_m`, with
Lean's convention `I_m / 0 = 0`. -/
noncomputable def prevalence (x : G ⊕ G → ℝ) (m : G) : ℝ := x (Sum.inl m) / groupSize x m

/-- **The multigroup field with a prevalence map.** For parameters `P` (recruitment
`Π_j = P.recruit j`, death rates `μ = P.mu` and `δ_j = P.delta j`, PrEP fractions
`ε_j = P.prep j`, transmission matrix `B = P.contact`), a prevalence map `r` and a state `x`
(infected `I_j = x (Sum.inl j)`, susceptible `S_j = x (Sum.inr j)`), with the force of infection
`λ_j = ∑_m B j m * r x m`, the field is
`I_j' = (1 - ε_j) λ_j S_j - (μ + δ_j) I_j` and `S_j' = Π_j - (1 - ε_j) λ_j S_j - μ S_j`. -/
noncomputable def fieldOf (P : Params G) (r : (G ⊕ G → ℝ) → G → ℝ) (x : G ⊕ G → ℝ) :
    G ⊕ G → ℝ :=
  Sum.elim
    (fun j => (1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) -
      (P.mu + P.delta j) * x (Sum.inl j))
    (fun j => P.recruit j - (1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) -
      P.mu * x (Sum.inr j))

/-- **The field of the source's system (2).** For parameters `P`, `field P` is `fieldOf P`
with the standard-incidence prevalence `I_m / N_m` (`prevalence`): with `Π_j = P.recruit j`,
`μ = P.mu`, `δ_j = P.delta j`, `ε_j = P.prep j`, `B = P.contact` and
`λ_j = ∑_m B j m * I_m / N_m`, it is `I_j' = (1 - ε_j) λ_j S_j - (μ + δ_j) I_j` and
`S_j' = Π_j - (1 - ε_j) λ_j S_j - μ S_j`. -/
noncomputable def field (P : Params G) : (G ⊕ G → ℝ) → G ⊕ G → ℝ := fieldOf P prevalence

/-- **Infected entries of the field.** For parameters `P`, a prevalence map `r`, a state `x` and
a group `j`, the entry of `fieldOf P r x` at `Sum.inl j` is
`(1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) - (P.mu + P.delta j) * x (Sum.inl
j)`.
-/
theorem fieldOf_inl (P : Params G) (r : (G ⊕ G → ℝ) → G → ℝ) (x : G ⊕ G → ℝ) (j : G) :
    fieldOf P r x (Sum.inl j) = (1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) -
      (P.mu + P.delta j) * x (Sum.inl j) := rfl

/-- **Susceptible entries of the field.** For parameters `P`, a prevalence map `r`, a state `x`
and a group `j`, the entry of `fieldOf P r x` at `Sum.inr j` is
`P.recruit j - (1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) - P.mu * x (Sum.inr
j)`.
-/
theorem fieldOf_inr (P : Params G) (r : (G ⊕ G → ℝ) → G → ℝ) (x : G ⊕ G → ℝ) (j : G) :
    fieldOf P r x (Sum.inr j) = P.recruit j -
      (1 - P.prep j) * (∑ m, P.contact j m * r x m) * x (Sum.inr j) - P.mu * x (Sum.inr j) :=
  rfl

private theorem fieldOf_congr (P : Params G) {r₁ r₂ : (G ⊕ G → ℝ) → G → ℝ} {x : G ⊕ G → ℝ}
    (h : ∀ m, r₁ x m = r₂ x m) : fieldOf P r₁ x = fieldOf P r₂ x := by
  have : r₁ x = r₂ x := funext h
  simp only [fieldOf, this]

/-- **Rate of change of a group size.** For parameters `P`, a prevalence map `r`, a state `x`
and a group `j`, the susceptible and infected entries of `fieldOf P r x` add up to
`P.recruit j - P.mu * groupSize x j - P.delta j * x (Sum.inl j)`, that is
`N_j' = Π_j - μ N_j - δ_j I_j` with `Π_j = P.recruit j`, `μ = P.mu`, `δ_j = P.delta j`,
`N_j = groupSize x j` and `I_j = x (Sum.inl j)`. -/
theorem fieldOf_inr_add_inl (P : Params G) (r : (G ⊕ G → ℝ) → G → ℝ) (x : G ⊕ G → ℝ) (j : G) :
    fieldOf P r x (Sum.inr j) + fieldOf P r x (Sum.inl j) =
      P.recruit j - P.mu * groupSize x j - P.delta j * x (Sum.inl j) := by
  rw [fieldOf_inl, fieldOf_inr, groupSize]
  ring

/-! ### Smooth regularization of the standard incidence -/

/-- A smooth denominator: for `0 < κ` it is positive, and it equals `y` for `y ≥ κ`. -/
private noncomputable def smoothDenom (κ y : ℝ) : ℝ :=
  κ / 2 + (y - κ / 2) * Real.smoothTransition (2 * y / κ - 1)

private theorem smoothDenom_eq {κ y : ℝ} (hκ : 0 < κ) (hy : κ ≤ y) : smoothDenom κ y = y := by
  have h1 : 1 ≤ 2 * y / κ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hκ]
    linarith
  rw [smoothDenom, Real.smoothTransition.one_of_one_le h1]
  ring

private theorem smoothDenom_pos {κ : ℝ} (hκ : 0 < κ) (y : ℝ) : 0 < smoothDenom κ y := by
  unfold smoothDenom
  rcases le_or_gt (κ / 2) y with h | h
  · have := Real.smoothTransition.nonneg (2 * y / κ - 1)
    nlinarith
  · have h1 : 2 * y / κ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hκ]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h1]
    linarith

private theorem contDiff_smoothDenom (κ : ℝ) : ContDiff ℝ 1 (smoothDenom κ) := by
  unfold smoothDenom
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const κ |>.sub
      contDiff_const)))

private theorem cdApply (i : G ⊕ G) : ContDiff ℝ 1 fun x : G ⊕ G → ℝ => x i :=
  contDiff_pi.1 contDiff_id i

private theorem contDiff_fieldOf (P : Params G) {r : (G ⊕ G → ℝ) → G → ℝ}
    (hr : ∀ m, ContDiff ℝ 1 fun x => r x m) : ContDiff ℝ 1 (fieldOf P r) := by
  rw [contDiff_pi]
  rintro (j | j)
  · simp only [fieldOf_inl]
    exact ((contDiff_const.mul (ContDiff.sum fun m _ => contDiff_const.mul (hr m))).mul
      (cdApply (Sum.inr j))).sub (contDiff_const.mul (cdApply (Sum.inl j)))
  · simp only [fieldOf_inr]
    exact (contDiff_const.sub ((contDiff_const.mul (ContDiff.sum fun m _ =>
      contDiff_const.mul (hr m))).mul (cdApply (Sum.inr j)))).sub
      (contDiff_const.mul (cdApply (Sum.inr j)))

/-- Boundary sign of `fieldOf` on the nonnegative orthant. -/
private theorem fieldOf_nonneg_of_eq_zero (P : Params G) {r : (G ⊕ G → ℝ) → G → ℝ}
    (hPi : ∀ j, 0 ≤ P.recruit j) (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1)
    (hr : ∀ y : G ⊕ G → ℝ, (∀ s, 0 ≤ y s) → ∀ m, 0 ≤ r y m) (y : G ⊕ G → ℝ)
    (hy : ∀ s, 0 ≤ y s) (i : G ⊕ G) (hi : y i = 0) : 0 ≤ fieldOf P r y i := by
  rcases i with j | j
  · rw [fieldOf_inl, hi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hε j))
      (Finset.sum_nonneg fun m _ => mul_nonneg (hB j m) (hr y hy m))) (hy _)
  · rw [fieldOf_inr, hi]
    simpa using hPi j

/-! ### Theorem 2.1: positivity, boundedness and attraction -/

/-- **Nonnegativity of solutions (Theorem 2.1, positivity part).** Let `P` have nonnegative
recruitment rates (`0 ≤ P.recruit j`), a nonnegative transmission matrix (`0 ≤ P.contact j m`)
and PrEP fractions at most `1` (`P.prep j ≤ 1`). Let `I` be a convex set of times and `x` a
solution of system (2) on `I` (`HasDerivAt x (field P (x t)) t` for `t ∈ I`) along which every
group is nonempty (`0 < groupSize (x t) m` for `t ∈ I`). If every entry of `x t₀` is
nonnegative for some `t₀ ∈ I`, then every entry of `x t` is nonnegative for every `t ∈ I` with
`t₀ ≤ t`. -/
theorem nonneg_of_hasDerivAt {P : Params G} (hPi : ∀ j, 0 ≤ P.recruit j)
    (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1) {I : Set ℝ} (hI : Convex ℝ I)
    {x : ℝ → G ⊕ G → ℝ} (hx : ∀ t ∈ I, HasDerivAt x (field P (x t)) t)
    (hN : ∀ t ∈ I, ∀ m, 0 < groupSize (x t) m) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : ∀ i, 0 ≤ x t₀ i) : ∀ t ∈ I, t₀ ≤ t → ∀ i, 0 ≤ x t i := by
  intro t ht htt
  have hD : Icc t₀ t ⊆ I := hI.ordConnected.out ht₀ ht
  have hcont : ∀ m, ContinuousOn (fun s => groupSize (x s) m) (Icc t₀ t) := fun m s hs =>
    ((hasDerivAt_pi.1 (hx s (hD hs)) (Sum.inr m)).continuousAt.add
      (hasDerivAt_pi.1 (hx s (hD hs)) (Sum.inl m)).continuousAt).continuousWithinAt
  have hκ : ∀ m, ∃ κ, 0 < κ ∧ ∀ s ∈ Icc t₀ t, κ ≤ groupSize (x s) m := fun m => by
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 htt) (hcont m)
    exact ⟨_, hN s₀ (hD hs₀) m, fun s hs => hmin hs⟩
  choose κ hκpos hκle using hκ
  set r : (G ⊕ G → ℝ) → G → ℝ := fun y m => y (Sum.inl m) / smoothDenom (κ m) (groupSize y m)
    with hrdef
  have hrC : ∀ m, ContDiff ℝ 1 fun y => r y m := fun m =>
    (cdApply (Sum.inl m)).div ((contDiff_smoothDenom (κ m)).comp
      ((cdApply (Sum.inr m)).add (cdApply (Sum.inl m))))
      fun y => (smoothDenom_pos (hκpos m) _).ne'
  have hsol : ∀ s ∈ Icc t₀ t, HasDerivAt x (fieldOf P r (x s)) s := by
    intro s hs
    have : fieldOf P r (x s) = field P (x s) := fieldOf_congr P fun m => by
      simp only [hrdef, prevalence, smoothDenom_eq (hκpos m) (hκle m s hs)]
    rw [this]
    exact hx s (hD hs)
  exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    (contDiff_fieldOf P hrC).locallyLipschitz
    (fieldOf_nonneg_of_eq_zero P hPi hB hε fun y hy m =>
      div_nonneg (hy _) (smoothDenom_pos (hκpos m) _).le)
    (convex_Icc t₀ t) hsol (left_mem_Icc.2 htt) h₀ t (right_mem_Icc.2 htt) htt

/-- Comparison with an affine scalar equation. -/
private theorem le_of_hasDerivAt_le_affine {f f' : ℝ → ℝ} {a c t₀ t : ℝ} (hc : c ≠ 0)
    (hf : ∀ s ∈ Icc t₀ t, HasDerivAt f (f' s) s) (hle : ∀ s ∈ Icc t₀ t, f' s ≤ a - c * f s)
    (ht : t₀ ≤ t) : f t ≤ a / c + (f t₀ - a / c) * Real.exp (-(c * (t - t₀))) := by
  have hu : ∀ s ∈ Icc t₀ t, HasDerivAt (fun s => (f s - a / c) * Real.exp (c * (s - t₀)))
      (f' s * Real.exp (c * (s - t₀)) + (f s - a / c) * (Real.exp (c * (s - t₀)) * c)) s := by
    intro s hs
    have h2 : HasDerivAt (fun s => Real.exp (c * (s - t₀))) (Real.exp (c * (s - t₀)) * c) s := by
      have h3 : HasDerivAt (fun s => c * (s - t₀)) c s := by
        simpa using ((hasDerivAt_id' s).sub_const t₀).const_mul c
      exact h3.exp
    exact ((hf s hs).sub_const (a / c)).mul h2
  have hanti : AntitoneOn (fun s => (f s - a / c) * Real.exp (c * (s - t₀))) (Icc t₀ t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    · exact fun s hs => (hu s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hu s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hE := Real.exp_pos (c * (s - t₀))
      have h4 := hle s hs'
      have e : f' s * Real.exp (c * (s - t₀)) + (f s - a / c) * (Real.exp (c * (s - t₀)) * c) =
          Real.exp (c * (s - t₀)) * (f' s - (a - c * f s)) := by
        field_simp
        ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
  have h5 := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h5
  have hE := Real.exp_pos (c * (t - t₀))
  have key : f t - a / c ≤ (f t₀ - a / c) * Real.exp (-(c * (t - t₀))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hE]
    exact h5
  linarith

private theorem hasDerivAt_totalPop {x : ℝ → G ⊕ G → ℝ} {x' : G ⊕ G → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => totalPop (x s)) (∑ j, (x' (Sum.inr j) + x' (Sum.inl j))) t := by
  unfold totalPop groupSize
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hx (Sum.inr j)).add (hasDerivAt_pi.1 hx _)

/-- **Bound on the total population (Theorem 2.1, boundedness part).** Let `0 < P.mu`, and let
`P` have nonnegative recruitment rates, nonnegative disease-induced death rates
(`0 ≤ P.delta j`), a nonnegative transmission matrix and PrEP fractions at most `1`. Let `x` be a
solution of system (2) on a convex set `I` of times along which every group is nonempty, and let
`t₀ ∈ I` with every entry of `x t₀` nonnegative. Then for every `t ∈ I` with `t₀ ≤ t`, writing
`Π = ∑_j P.recruit j`, `totalPop (x t) ≤ Π / P.mu + (totalPop (x t₀) - Π / P.mu) * exp (-(P.mu *
(t - t₀)))`.
-/
theorem totalPop_le {P : Params G} (hμ : 0 < P.mu) (hPi : ∀ j, 0 ≤ P.recruit j)
    (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1)
    {I : Set ℝ} (hI : Convex ℝ I) {x : ℝ → G ⊕ G → ℝ}
    (hx : ∀ t ∈ I, HasDerivAt x (field P (x t)) t) (hN : ∀ t ∈ I, ∀ m, 0 < groupSize (x t) m)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : ∀ i, 0 ≤ x t₀ i) {t : ℝ} (ht : t ∈ I) (htt : t₀ ≤ t) :
    totalPop (x t) ≤ (∑ j, P.recruit j) / P.mu +
      (totalPop (x t₀) - (∑ j, P.recruit j) / P.mu) * Real.exp (-(P.mu * (t - t₀))) := by
  have hD : Icc t₀ t ⊆ I := hI.ordConnected.out ht₀ ht
  have hnn := nonneg_of_hasDerivAt hPi hB hε hI hx hN ht₀ h₀
  refine le_of_hasDerivAt_le_affine hμ.ne' (fun s hs => hasDerivAt_totalPop (hx s (hD hs)))
    (fun s hs => ?_) htt
  have hs0 := hnn s (hD hs) hs.1
  simp only [field, fieldOf_inr_add_inl, Finset.sum_sub_distrib, totalPop, Finset.mul_sum]
  have : 0 ≤ ∑ j, P.delta j * x s (Sum.inl j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hδ j) (hs0 _)
  linarith

/-! ### The four-group network of the source -/

/-- **The source's four-group network.** Groups `0, 1, 2, 3` are MSM, high-risk heterosexual
females, low-risk heterosexual females and heterosexual males. With contact rates `a i`, mixing
proportions `ηM` (MSM with MSM), `ηH` (MSM with high-risk females), `αH` and `αL` (high- and
low-risk females with MSM) and `ξ` (males with high-risk females), and per-contact transmission
probabilities `βMM` (male to male), `βFM` (female to male) and `βMF` (male to female), the
transmission matrix has rows `(a 0 ηM βMM, a 0 ηH βFM, a 0 (1 - ηM - ηH) βFM, 0)`,
`(a 1 αH βMF, 0, 0, a 1 (1 - αH) βMF)`, `(a 2 αL βMF, 0, 0, a 2 (1 - αL) βMF)` and
`(0, a 3 ξ βFM, a 3 (1 - ξ) βFM, 0)`: the network of the source's system (2). -/
def sourceContact (a : Fin 4 → ℝ) (ηM ηH αH αL ξ βMM βFM βMF : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a 0 * ηM * βMM, a 0 * ηH * βFM, a 0 * (1 - ηM - ηH) * βFM, 0;
    a 1 * αH * βMF, 0, 0, a 1 * (1 - αH) * βMF;
    a 2 * αL * βMF, 0, 0, a 2 * (1 - αL) * βMF;
    0, a 3 * ξ * βFM, a 3 * (1 - ξ) * βFM, 0]

/-- **The four-group transmission matrix is nonnegative.** If every contact rate `a i` and the
proportions `ηM`, `ηH`, `αH`, `αL`, `ξ` and the probabilities `βMM`, `βFM`, `βMF` are
nonnegative, `ηM + ηH ≤ 1`, `αH ≤ 1`, `αL ≤ 1` and `ξ ≤ 1`, then every entry
`sourceContact a ηM ηH αH αL ξ βMM βFM βMF j m` is nonnegative. -/
theorem sourceContact_nonneg {a : Fin 4 → ℝ} {ηM ηH αH αL ξ βMM βFM βMF : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hηM : 0 ≤ ηM) (hηH : 0 ≤ ηH) (hη : ηM + ηH ≤ 1) (hαH : 0 ≤ αH)
    (hαH1 : αH ≤ 1) (hαL : 0 ≤ αL) (hαL1 : αL ≤ 1) (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hMM : 0 ≤ βMM) (hFM : 0 ≤ βFM) (hMF : 0 ≤ βMF) (j m : Fin 4) :
    0 ≤ sourceContact a ηM ηH αH αL ξ βMM βFM βMF j m := by
  have h1 : 0 ≤ 1 - ηM - ηH := by linarith
  have h2 : 0 ≤ 1 - αH := by linarith
  have h3 : 0 ≤ 1 - αL := by linarith
  have h4 : 0 ≤ 1 - ξ := by linarith
  fin_cases j <;> fin_cases m <;>
    first
    | exact le_refl 0
    | exact mul_nonneg (mul_nonneg (ha _) (by assumption)) (by assumption)

/-- **The region `Ω`.** For parameters `P`, `Omega P x` says that every entry of the state `x`
is nonnegative and `totalPop x ≤ (∑_j P.recruit j) / P.mu`. -/
def Omega (P : Params G) (x : G ⊕ G → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ totalPop x ≤ (∑ j, P.recruit j) / P.mu

/-- **Positive invariance of `Ω` (Theorem 2.1).** Let `0 < P.mu`, and let `P` have
nonnegative recruitment and disease-induced death rates, a nonnegative transmission matrix and
PrEP fractions at most `1`. Let `x` be a solution of system (2) on a convex set `I` of times along
which every group is nonempty. If `Omega P (x t₀)` for some `t₀ ∈ I`, then `Omega P (x t)` for
every `t ∈ I` with `t₀ ≤ t`. -/
theorem omega_of_hasDerivAt {P : Params G} (hμ : 0 < P.mu) (hPi : ∀ j, 0 ≤ P.recruit j)
    (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1)
    {I : Set ℝ} (hI : Convex ℝ I) {x : ℝ → G ⊕ G → ℝ}
    (hx : ∀ t ∈ I, HasDerivAt x (field P (x t)) t) (hN : ∀ t ∈ I, ∀ m, 0 < groupSize (x t) m)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : Omega P (x t₀)) : ∀ t ∈ I, t₀ ≤ t → Omega P (x t) := by
  intro t ht htt
  refine ⟨nonneg_of_hasDerivAt hPi hB hε hI hx hN ht₀ h₀.1 t ht htt, ?_⟩
  have h1 := totalPop_le hμ hPi hδ hB hε hI hx hN ht₀ h₀.1 ht htt
  have h2 : (totalPop (x t₀) - (∑ j, P.recruit j) / P.mu) *
      Real.exp (-(P.mu * (t - t₀))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [h₀.2]) (Real.exp_pos _).le
  linarith

/-- **Attraction to `Ω` (Theorem 2.1).** Let `0 < P.mu`, and let `P` have nonnegative
recruitment and disease-induced death rates, a nonnegative transmission matrix and PrEP fractions
at most `1`. Let `x` be a solution of system (2) on `[t₀, ∞)` along which every group is nonempty,
with every entry of `x t₀` nonnegative. Then for every `η > 0`, eventually (as `t → ∞`)
`totalPop (x t) ≤ (∑_j P.recruit j) / P.mu + η`. The attraction is asymptotic: no entry time
into `Omega P` is claimed. -/
theorem eventually_totalPop_le {P : Params G} (hμ : 0 < P.mu) (hPi : ∀ j, 0 ≤ P.recruit j)
    (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1)
    {x : ℝ → G ⊕ G → ℝ} {t₀ : ℝ} (hx : ∀ t ∈ Ici t₀, HasDerivAt x (field P (x t)) t)
    (hN : ∀ t ∈ Ici t₀, ∀ m, 0 < groupSize (x t) m) (h₀ : ∀ i, 0 ≤ x t₀ i) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ t in atTop, totalPop (x t) ≤ (∑ j, P.recruit j) / P.mu + η := by
  have hlim : Tendsto (fun t => (totalPop (x t₀) - (∑ j, P.recruit j) / P.mu) *
      Real.exp (-(P.mu * (t - t₀)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    have h1 : Tendsto (fun t => -(P.mu * (t - t₀))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (h0.const_mul_atTop hμ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul
      (totalPop (x t₀) - (∑ j, P.recruit j) / P.mu)
  filter_upwards [hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop t₀] with t h1 h2
  have := totalPop_le hμ hPi hδ hB hε (convex_Ici t₀) hx hN self_mem_Ici h₀ (mem_Ici.2 h2) h2
  linarith

/-! ### Theorem 2.2: the control reproduction number and local stability -/

omit [Fintype G] in
/-- **The disease-free state `𝓔₀`.** For parameters `P`, the state with no infected
(`I_j = 0`) and `S_j = P.recruit j / P.mu` for every group `j`. By `field_dfe` it is an
equilibrium of system (2) when `P.mu ≠ 0`. -/
noncomputable def dfe (P : Params G) : G ⊕ G → ℝ := Sum.elim 0 fun j => P.recruit j / P.mu

omit [Fintype G] in
/-- **The new-infection matrix `F`.** For parameters `P`,
`F j m = (1 - P.prep j) * P.contact j m * (P.recruit j / P.recruit m)`. -/
noncomputable def ngmF (P : Params G) : Matrix G G ℝ :=
  fun j m => (1 - P.prep j) * P.contact j m * (P.recruit j / P.recruit m)

/-- **The transition matrix `V`.** For parameters `P`, the diagonal matrix with entries
`P.mu + P.delta j`. -/
noncomputable def ngmV [DecidableEq G] (P : Params G) : Matrix G G ℝ :=
  diagonal fun j => P.mu + P.delta j

/-- **The control reproduction number.** For parameters `P`, `ℝ_c = ρ(F V⁻¹)`, the base `R0`
of `F = ngmF P` and `V = ngmV P`. -/
noncomputable def controlReproductionNumber [DecidableEq G] (P : Params G) : ℝ :=
  R0 (ngmF P) (ngmV P)

/-- **The block matrix `[[F - V, 0], [-F, -μ 1]]`.** For parameters `P`, the matrix on
`G ⊕ G` (infected compartments first) with blocks `F - V`, `0`, `-F` and `-μ 1`, where
`F = ngmF P`, `V = ngmV P` and `μ = P.mu`. By `hasFDerivAt_field_dfe` it is the Jacobian of
`field P` at `dfe P` when `P.mu ≠ 0` and every `P.recruit j ≠ 0`. -/
noncomputable def jacobianDFE [DecidableEq G] (P : Params G) : Matrix (G ⊕ G) (G ⊕ G) ℝ :=
  fromBlocks (ngmF P - ngmV P) 0 (-ngmF P) ((-P.mu) • 1)

/-- **`𝓔₀` is an equilibrium.** If `P.mu ≠ 0`, then `field P (dfe P) = 0`. -/
theorem field_dfe (P : Params G) (hμ : P.mu ≠ 0) : field P (dfe P) = 0 := by
  funext i
  rcases i with j | j
  · simp [field, fieldOf_inl, dfe, prevalence]
  · simp [field, fieldOf_inr, dfe, prevalence]
    field_simp
    ring

omit [Fintype G] in
/-- **`F` is nonnegative.** If every `P.recruit j` and every `P.contact j m` is nonnegative and
every `P.prep j ≤ 1`, then every entry `ngmF P j m` is nonnegative. -/
theorem ngmF_nonneg {P : Params G} (hPi : ∀ j, 0 ≤ P.recruit j) (hB : ∀ j m, 0 ≤ P.contact j m)
    (hε : ∀ j, P.prep j ≤ 1) (j m : G) : 0 ≤ ngmF P j m :=
  mul_nonneg (mul_nonneg (sub_nonneg.2 (hε j)) (hB j m)) (div_nonneg (hPi j) (hPi m))

/-- **`V` is a nonsingular M-matrix.** If `0 < P.mu` and every `P.delta j` is nonnegative, then
`ngmV P` is a nonsingular M-matrix. -/
theorem ngmV_isNonsingularMMatrix [DecidableEq G] {P : Params G} (hμ : 0 < P.mu)
    (hδ : ∀ j, 0 ≤ P.delta j) :
    (ngmV P).IsNonsingularMMatrix :=
  isNonsingularMMatrix_diagonal fun j => by linarith [hδ j]

/-- **The Jacobian at `𝓔₀`.** If `P.mu ≠ 0` and every `P.recruit j ≠ 0`, then `field P` has
derivative `jacobianDFE P` (as a linear map) at `dfe P`. -/
theorem hasFDerivAt_field_dfe [DecidableEq G] {P : Params G} (hμ : P.mu ≠ 0)
    (hPi : ∀ j, P.recruit j ≠ 0) :
    HasFDerivAt (field P) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobianDFE P)))
      (dfe P) := by
  have hprev : ∀ m, HasFDerivAt (fun y : G ⊕ G → ℝ => prevalence y m)
      ((P.recruit m / P.mu)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G ⊕ G => ℝ)
        (Sum.inl m)) (dfe P) := by
    intro m
    have hN : groupSize (dfe P) m ≠ 0 := by
      simp only [groupSize, dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
      exact div_ne_zero (hPi m) hμ
    have hI := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl m) (dfe P)
    have hS := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr m) (dfe P)
    have hinv := (hasFDerivAt_inv hN).comp (dfe P) (hS.add hI)
    have hmul := hI.mul hinv
    convert hmul using 1
    · funext y
      simp [prevalence, div_eq_mul_inv, groupSize]
    · ext v
      simp [dfe, groupSize]
  rw [hasFDerivAt_pi']
  have hsum : ∀ j, HasFDerivAt (fun y : G ⊕ G → ℝ => ∑ m, P.contact j m * prevalence y m)
      (∑ m, P.contact j m • ((P.recruit m / P.mu)⁻¹ • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : G ⊕ G => ℝ) (Sum.inl m))) (dfe P) := fun j =>
    HasFDerivAt.fun_sum fun m _ => (hprev m).const_mul _
  have hF : ∀ j (w : G → ℝ), ∑ m, ngmF P j m * w m = P.recruit j / P.mu *
      ((1 - P.prep j) * ∑ m, P.contact j m * (P.mu / P.recruit m * w m)) := by
    intro j w
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := hPi m
    simp only [ngmF]
    field_simp
  have hV : ∀ j (w : G → ℝ), ∑ m, ngmV P j m * w m = (P.mu + P.delta j) * w j := by
    intro j w
    simp [ngmV, diagonal_apply]
  have hD : ∀ j (w : G → ℝ), ∑ m, P.mu * (1 : Matrix G G ℝ) j m * w m = P.mu * w j := by
    intro j w
    simp [Matrix.one_apply]
  rintro (j | j)
  · have h := (((hsum j).const_mul (1 - P.prep j)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j) (dfe P))).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl j) (dfe P)).const_mul (P.mu + P.delta j))
    convert h using 1
    · funext y
      simp [field, fieldOf_inl]
    · ext v
      simp [jacobianDFE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dfe, prevalence]
      simp only [sub_mul, Finset.sum_sub_distrib, hF, hV]
  · have h := ((((hsum j).const_mul (1 - P.prep j)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j) (dfe P))).const_sub (P.recruit j)).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j) (dfe P)).const_mul P.mu)
    convert h using 1
    · funext y
      simp [field, fieldOf_inr]
    · ext v
      simp [jacobianDFE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dfe, prevalence]
      simp only [hF, hD]
      ring


private theorem contDiffAt_fieldOf (P : Params G) {r : (G ⊕ G → ℝ) → G → ℝ} {x₀ : G ⊕ G → ℝ}
    (hr : ∀ m, ContDiffAt ℝ 1 (fun x => r x m) x₀) : ContDiffAt ℝ 1 (fieldOf P r) x₀ := by
  rw [contDiffAt_pi]
  rintro (j | j)
  · simp only [fieldOf_inl]
    exact ((contDiffAt_const.mul (ContDiffAt.sum fun m _ => contDiffAt_const.mul (hr m))).mul
      (cdApply (Sum.inr j)).contDiffAt).sub (contDiffAt_const.mul (cdApply (Sum.inl j)).contDiffAt)
  · simp only [fieldOf_inr]
    exact (contDiffAt_const.sub ((contDiffAt_const.mul (ContDiffAt.sum fun m _ =>
      contDiffAt_const.mul (hr m))).mul (cdApply (Sum.inr j)).contDiffAt)).sub
      (contDiffAt_const.mul (cdApply (Sum.inr j)).contDiffAt)

/-- **Smoothness of the field.** If every group size `groupSize x₀ m` is nonzero, then
`field P` is `C¹` at `x₀`. -/
theorem contDiffAt_field {P : Params G} {x₀ : G ⊕ G → ℝ} (hN : ∀ m, groupSize x₀ m ≠ 0) :
    ContDiffAt ℝ 1 (field P) x₀ :=
  contDiffAt_fieldOf P fun m => (cdApply (Sum.inl m)).contDiffAt.div
    ((cdApply (Sum.inr m)).add (cdApply (Sum.inl m))).contDiffAt (hN m)

/-- **The Jacobian at `𝓔₀` is Hurwitz below the threshold.** Let `0 < P.mu`, and let `P` have
nonnegative recruitment and disease-induced death rates, a nonnegative transmission matrix and
PrEP fractions at most `1`. If `controlReproductionNumber P < 1`, then every complex eigenvalue of
`jacobianDFE P` has negative real part. -/
theorem isHurwitz_jacobianDFE [DecidableEq G] {P : Params G} (hμ : 0 < P.mu)
    (hPi : ∀ j, 0 ≤ P.recruit j) (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m)
    (hε : ∀ j, P.prep j ≤ 1) (hR : controlReproductionNumber P < 1) :
    (jacobianDFE P).IsHurwitz :=
  isHurwitz_fromBlocks_zero₁₂_iff.2
    ⟨(isHurwitz_sub_iff_R0_lt_one (ngmF_nonneg hPi hB hε) (ngmV_isNonsingularMMatrix hμ hδ)).2 hR,
      isHurwitz_smul_one (by linarith)⟩

/-- **Local exponential stability of `𝓔₀` (Theorem 2.2, first part).** Let `0 < P.mu`,
`0 < P.recruit j` and `0 ≤ P.delta j` for every group `j`, `0 ≤ P.contact j m` for all `j, m`,
and `P.prep j ≤ 1` for every `j`. If `controlReproductionNumber P < 1`, then there are
`δ, C, α > 0` such that every state `x₀` with `‖x₀ - dfe P‖ < δ` (sup norm) is the initial state
of a solution `x` of system (2) on `[0, ∞)`, and every such solution with `x 0 = x₀` satisfies
`‖x t - dfe P‖ ≤ C * exp (-(α * t)) * ‖x₀ - dfe P‖` for every `t ≥ 0`. -/
theorem dfe_stable [DecidableEq G] {P : Params G} (hμ : 0 < P.mu) (hPi : ∀ j, 0 < P.recruit j)
    (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1)
    (hR : controlReproductionNumber P < 1) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : G ⊕ G → ℝ, ‖x₀ - dfe P‖ < δ →
      (∃ x : ℝ → G ⊕ G → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) ∧
      ∀ x : ℝ → G ⊕ G → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) → x 0 = x₀ →
        ∀ t, 0 ≤ t → ‖x t - dfe P‖ ≤ C * Real.exp (-(α * t)) * ‖x₀ - dfe P‖ :=
  MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
    (field_dfe P hμ.ne') (hasFDerivAt_field_dfe hμ.ne' fun j => (hPi j).ne')
    (isHurwitz_jacobianDFE hμ (fun j => (hPi j).le) hδ hB hε hR)
    (contDiffAt_field fun m => by
      simp only [groupSize, dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
      exact (div_pos (hPi m) hμ).ne')

/-- **An unstable linear mode above the threshold.** Let `0 < P.mu`, and let `P` have
nonnegative recruitment and disease-induced death rates, a nonnegative transmission matrix and
PrEP fractions at most `1`. If `1 < controlReproductionNumber P`, then `jacobianDFE P` has a
complex eigenvalue with positive real part. -/
theorem exists_re_pos_jacobianDFE [DecidableEq G] {P : Params G} (hμ : 0 < P.mu)
    (hPi : ∀ j, 0 ≤ P.recruit j) (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m)
    (hε : ∀ j, P.prep j ≤ 1) (hR : 1 < controlReproductionNumber P) :
    ∃ μ ∈ spectrum ℂ ((jacobianDFE P).map (algebraMap ℝ ℂ)), 0 < μ.re :=
  exists_re_pos_jacobian_of_one_lt_R0 _ _ (ngmF_nonneg hPi hB hε)
    (ngmV_isNonsingularMMatrix hμ hδ) hR

/-- **Instability of `𝓔₀` (Theorem 2.2, second part).** Let `G` be nonempty, `0 < P.mu`,
`0 < P.recruit j` and `0 ≤ P.delta j` for every group `j`, `0 ≤ P.contact j m` for all `j, m`,
and `P.prep j ≤ 1` for every `j`, and let the off-diagonal support of `ngmF P` be strongly
connected (`IsSupportIrreducible`). If `1 < controlReproductionNumber P`, then there is `ρ > 0`
such that for every `δ > 0` some state `x₀` with nonnegative entries and `‖x₀ - dfe P‖ < δ` has
the following property: every solution `x` of system (2) on `[0, ∞)` with `x 0 = x₀` satisfies
`ρ ≤ ‖x t - dfe P‖` at some `t ≥ 0`. The strong-connectivity hypothesis is an addition to the
source's statement. -/
theorem dfe_unstable [DecidableEq G] [Nonempty G] {P : Params G} (hμ : 0 < P.mu)
    (hPi : ∀ j, 0 < P.recruit j) (hδ : ∀ j, 0 ≤ P.delta j) (hB : ∀ j m, 0 ≤ P.contact j m)
    (hε : ∀ j, P.prep j ≤ 1) (hirr : MetaMathlibExt.Matrix.IsSupportIrreducible (ngmF P))
    (hR : 1 < controlReproductionNumber P) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → ∃ x₀ : G ⊕ G → ℝ, (∀ i, 0 ≤ x₀ i) ∧ ‖x₀ - dfe P‖ < δ ∧
      ∀ x : ℝ → G ⊕ G → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) → x 0 = x₀ →
        ∃ t, 0 ≤ t ∧ ρ ≤ ‖x t - dfe P‖ := by
  have hPi0 : ∀ j, 0 ≤ P.recruit j := fun j => (hPi j).le
  have hF := ngmF_nonneg hPi0 hB hε
  set A : Matrix G G ℝ := ngmF P - ngmV P with hA
  have hAoff : ∀ i j, i ≠ j → A i j = ngmF P i j := fun i j h => by
    simp [hA, ngmV, diagonal_apply_ne _ h]
  have hirrA : MetaMathlibExt.Matrix.IsSupportIrreducible A :=
    MetaMathlibExt.Matrix.IsSupportIrreducible.of_reachable hirr fun k l h =>
      ⟨h.1, by rw [hAoff k l h.1]; exact h.2⟩
  have hW : ∀ i j, i ≠ j → 0 ≤ A i j := fun i j h => by rw [hAoff i j h]; exact hF i j
  obtain ⟨r, u, v, hu, -, -, huA⟩ := hirrA.exists_perron hW
  have hr : 0 < r := by
    by_contra hr
    push Not at hr
    obtain ⟨μ', hμ', hre⟩ :=
      (exists_re_pos_iff_one_lt_R0 hF (ngmV_isNonsingularMMatrix hμ hδ)).2 hR
    have := ((MetaMathlibExt.Matrix.IsSupportIrreducible.forall_re_le_iff hirrA hW hu huA
      0).2 hr) μ' hμ'
    linarith
  -- the perturbation budget `κ`
  set c : G → ℝ := fun m => ∑ j, u j * (1 - P.prep j) * P.contact j m with hcdef
  have hc0 : ∀ m, 0 ≤ c m := fun m => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hu j).le (sub_nonneg.2 (hε j))) (hB j m)
  set K : ℝ := ∑ m, c m / u m with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun m _ => div_nonneg (hc0 m) (hu m).le
  have hcK : ∀ m, c m ≤ K * u m := fun m => by
    have h1 : c m / u m ≤ K := Finset.single_le_sum (f := fun m => c m / u m)
      (fun i _ => div_nonneg (hc0 i) (hu i).le) (Finset.mem_univ m)
    rwa [div_le_iff₀ (hu m)] at h1
  set κ : ℝ := r / (2 * (K + 1)) with hκdef
  have hκ : 0 < κ := div_pos hr (by linarith)
  have hκc : ∀ m, κ * c m ≤ r / 2 * u m := fun m => by
    have h1 : κ * c m ≤ κ * (K * u m) := mul_le_mul_of_nonneg_left (hcK m) hκ.le
    have h2 : κ * (K * u m) ≤ r / 2 * u m := by
      rw [hκdef, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hu m).le
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- a neighbourhood of `𝓔₀` where the ratios `S_j / N_m` are within `κ` of `Π_j / Π_m`
  have hNdfe : ∀ m, groupSize (dfe P) m = P.recruit m / P.mu := fun m => by
    simp [groupSize, dfe]
  have hev : ∀ᶠ y in 𝓝 (dfe P), (∀ j m, |y (Sum.inr j) / groupSize y m -
      P.recruit j / P.recruit m| ≤ κ) ∧ ∀ m, 0 < groupSize y m := by
    have hgc : ∀ m, ContinuousAt (fun y : G ⊕ G → ℝ => groupSize y m) (dfe P) := fun m =>
      ((continuous_apply (Sum.inr m)).add (continuous_apply (Sum.inl m))).continuousAt
    refine (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun m => ?_).and
      (Filter.eventually_all.2 fun m => (hgc m).eventually (lt_mem_nhds ?_))
    · have hne : groupSize (dfe P) m ≠ 0 := by rw [hNdfe]; exact (div_pos (hPi m) hμ).ne'
      have hcont := ((continuous_apply (Sum.inr j)).continuousAt).div (hgc m) hne
      have hval : dfe P (Sum.inr j) / groupSize (dfe P) m = P.recruit j / P.recruit m := by
        rw [hNdfe]
        simp only [dfe, Sum.elim_inr]
        field_simp
      have := hcont.eventually (Metric.closedBall_mem_nhds _ hκ)
      filter_upwards [this] with y hy
      simp only [Pi.div_apply] at hy
      rw [Real.dist_eq, hval] at hy
      exact hy
    · change 0 < groupSize (dfe P) m
      rw [hNdfe]
      exact div_pos (hPi m) hμ
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ, hρ, fun δ hδ0 => ?_⟩
  set η : ℝ := min δ ρ / 2 with hηdef
  have hη : 0 < η := by positivity
  have hηδ : η < δ := by
    have := min_le_left δ ρ
    linarith
  set x₀ : G ⊕ G → ℝ := Sum.elim (fun _ => η) fun j => P.recruit j / P.mu with hx₀
  have hx₀nn : ∀ i, 0 ≤ x₀ i := by
    rintro (j | j)
    · exact hη.le
    · exact div_nonneg (hPi0 j) hμ.le
  have hx₀d : ‖x₀ - dfe P‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη.le).2 fun i => ?_
    rcases i with j | j
    · simp [hx₀, dfe, abs_of_pos hη]
    · simp [hx₀, dfe, hη.le]
  refine ⟨x₀, hx₀nn, lt_of_le_of_lt hx₀d hηδ, fun x hx hx0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hin : ∀ t, 0 ≤ t → (∀ j m, |x t (Sum.inr j) / groupSize (x t) m -
      P.recruit j / P.recruit m| ≤ κ) ∧ ∀ m, 0 < groupSize (x t) m := fun t ht =>
    hball (by rw [dist_eq_norm]; exact hcon t ht)
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i := fun t ht =>
    nonneg_of_hasDerivAt hPi0 hB hε (convex_Ici 0) (fun s hs => hx s hs)
      (fun s hs => (hin s hs).2) self_mem_Ici (by rw [hx0]; exact hx₀nn) t ht ht
  set L : ℝ → ℝ := fun s => ∑ j, u j * x s (Sum.inl j) with hLdef
  have hLd : ∀ s, 0 ≤ s → HasDerivAt L (∑ j, u j * field P (x s) (Sum.inl j)) s :=
    fun s hs => HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 (hx s hs) (Sum.inl j)).const_mul _
  have hgrow : ∀ s, 0 ≤ s → r / 2 * L s ≤ ∑ j, u j * field P (x s) (Sum.inl j) := by
    intro s hs
    obtain ⟨hratio, hNpos⟩ := hin s hs
    have hs0 := hnn s hs
    set y := x s
    have hsplit : ∀ j, field P y (Sum.inl j) = (∑ m, ngmF P j m * y (Sum.inl m) -
        (P.mu + P.delta j) * y (Sum.inl j)) +
        ∑ m, (1 - P.prep j) * P.contact j m * y (Sum.inl m) *
          (y (Sum.inr j) / groupSize y m - P.recruit j / P.recruit m) := by
      intro j
      rw [field, fieldOf_inl]
      have h1 : ∀ m, (1 - P.prep j) * (P.contact j m * prevalence y m) *
          y (Sum.inr j) = ngmF P j m * y (Sum.inl m) + (1 - P.prep j) * P.contact j m *
            y (Sum.inl m) * (y (Sum.inr j) / groupSize y m - P.recruit j / P.recruit m) := by
        intro m
        have := (hNpos m).ne'
        have := (hPi m).ne'
        simp only [ngmF, prevalence]
        field_simp
        ring
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [h1, Finset.sum_add_distrib]
      ring
    have hmain : ∑ j, u j * (∑ m, ngmF P j m * y (Sum.inl m) -
        (P.mu + P.delta j) * y (Sum.inl j)) = r * L s := by
      have hcol : ∀ m, ∑ j, u j * ngmF P j m - u m * (P.mu + P.delta m) = r * u m := by
        intro m
        have h := congrFun huA m
        simp only [Matrix.vecMul, dotProduct, hA, Matrix.sub_apply, mul_sub,
          Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul] at h
        have hd : ∑ j, u j * ngmV P j m = u m * (P.mu + P.delta m) := by
          simp [ngmV, diagonal_apply]
        rw [hd] at h
        exact h
      have e : ∑ j, u j * (∑ m, ngmF P j m * y (Sum.inl m) -
          (P.mu + P.delta j) * y (Sum.inl j)) =
          ∑ m, (∑ j, u j * ngmF P j m - u m * (P.mu + P.delta m)) * y (Sum.inl m) := by
        simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      simp only [hcol, hLdef, Finset.mul_sum, y]
      exact Finset.sum_congr rfl fun m _ => by ring
    have herr : -(r / 2 * L s) ≤ ∑ j, u j * ∑ m, (1 - P.prep j) * P.contact j m *
        y (Sum.inl m) * (y (Sum.inr j) / groupSize y m - P.recruit j / P.recruit m) := by
      have h1 : ∀ j m, -(κ * (u j * (1 - P.prep j) * P.contact j m * y (Sum.inl m))) ≤
          u j * ((1 - P.prep j) * P.contact j m * y (Sum.inl m) *
            (y (Sum.inr j) / groupSize y m - P.recruit j / P.recruit m)) := by
        intro j m
        have hw : 0 ≤ u j * (1 - P.prep j) * P.contact j m * y (Sum.inl m) :=
          mul_nonneg (mul_nonneg (mul_nonneg (hu j).le (sub_nonneg.2 (hε j))) (hB j m)) (hs0 _)
        have := (abs_le.1 (hratio j m)).1
        nlinarith
      have h2 : -(r / 2 * L s) ≤ -∑ m, κ * c m * y (Sum.inl m) := by
        rw [neg_le_neg_iff]
        simp only [hLdef, Finset.mul_sum, y]
        refine Finset.sum_le_sum fun m _ => ?_
        have := hκc m
        nlinarith [hs0 (Sum.inl m)]
      have h3 : -∑ m, κ * c m * y (Sum.inl m) =
          ∑ j, ∑ m, -(κ * (u j * (1 - P.prep j) * P.contact j m * y (Sum.inl m))) := by
        simp only [hcdef, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [h3] at h2
      refine h2.trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => h1 j m
    have : ∑ j, u j * field P y (Sum.inl j) = ∑ j, u j * (∑ m, ngmF P j m * y (Sum.inl m) -
        (P.mu + P.delta j) * y (Sum.inl j)) +
        ∑ j, u j * ∑ m, (1 - P.prep j) * P.contact j m * y (Sum.inl m) *
          (y (Sum.inr j) / groupSize y m - P.recruit j / P.recruit m) := by
      simp only [hsplit, mul_add, Finset.sum_add_distrib]
    rw [this, hmain]
    linarith
  -- exponential growth of `L` inside the ball
  have hT : ∀ t, 0 ≤ t → L 0 * Real.exp (r / 2 * t) ≤ L t := by
    intro t ht
    have h := le_of_hasDerivAt_le_affine (f := fun s => -L s) (a := 0) (c := -(r / 2))
      (by linarith) (fun s hs => (hLd s hs.1).neg) (fun s hs => by
        have := hgrow s hs.1
        linarith) ht
    simp only [zero_div, zero_add, sub_zero, neg_mul, neg_neg] at h
    linarith
  have hL0 : L 0 = η * ∑ j, u j := by
    simp only [hLdef, hx0, hx₀, Sum.elim_inl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hU : 0 < ∑ j, u j := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  have hbound : ∀ t, 0 ≤ t → L t ≤ ρ * ∑ j, u j := by
    intro t ht
    simp only [hLdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := norm_le_pi_norm (x t - dfe P) (Sum.inl j)
    have h2 := hcon t ht
    simp only [Pi.sub_apply, dfe, Sum.elim_inl, Pi.zero_apply, sub_zero,
      Real.norm_eq_abs] at h1
    have := (abs_le.1 (h1.trans h2.le)).2
    nlinarith [hu j]
  set t₁ : ℝ := 2 * ρ / (η * r) with ht₁
  have ht₁0 : 0 ≤ t₁ := by positivity
  have h1 := (hT t₁ ht₁0).trans (hbound t₁ ht₁0)
  rw [hL0] at h1
  have h2 : 1 + r / 2 * t₁ ≤ Real.exp (r / 2 * t₁) := by
    have := Real.add_one_le_exp (r / 2 * t₁)
    linarith
  have h3 : r / 2 * t₁ = ρ / η := by
    rw [ht₁]
    field_simp
  rw [h3] at h1 h2
  have h5 : η * (1 + ρ / η) = η + ρ := by field_simp
  have h6 : (η * ∑ j, u j) * (1 + ρ / η) ≤ ρ * ∑ j, u j :=
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg hη.le hU.le)).trans h1
  have h7 : (η * ∑ j, u j) * (1 + ρ / η) = (η + ρ) * ∑ j, u j := by rw [← h5]; ring
  rw [h7] at h6
  nlinarith [mul_pos hη hU]

/-! ### Theorem B.1: global stability of the limiting system -/

/-- **Prevalence of the limiting system.** For parameters `P`, a state `x` and a group `m`,
`x (Sum.inl m) / (P.recruit m / P.mu)`, the prevalence with the group size fixed at its limit
`P.recruit m / P.mu`. -/
noncomputable def limitPrevalence (P : Params G) (x : G ⊕ G → ℝ) (m : G) : ℝ :=
  x (Sum.inl m) / (P.recruit m / P.mu)

/-- **The limiting autonomous system of Theorem B.1.** For parameters `P`, `fieldOf P` with
the prevalence `limitPrevalence P`: with `Π_j = P.recruit j`, `μ = P.mu`, `δ_j = P.delta j`,
`ε_j = P.prep j`, `B = P.contact` and `λ_j = ∑_m B j m * I_m / (Π_m / μ)`, it is
`I_j' = (1 - ε_j) λ_j S_j - (μ + δ_j) I_j` and `S_j' = Π_j - (1 - ε_j) λ_j S_j - μ S_j`. -/
noncomputable def limitField (P : Params G) : (G ⊕ G → ℝ) → G ⊕ G → ℝ :=
  fieldOf P (limitPrevalence P)

/-- **The region `Ω*`.** For parameters `P`, `OmegaStar P x` says that `Omega P x` holds and
`x (Sum.inr j) ≤ P.recruit j / P.mu` for every group `j`. -/
def OmegaStar (P : Params G) (x : G ⊕ G → ℝ) : Prop :=
  Omega P x ∧ ∀ j, x (Sum.inr j) ≤ P.recruit j / P.mu

omit [Fintype G] in
private theorem hasDerivAt_groupSize {x : ℝ → G ⊕ G → ℝ} {x' : G ⊕ G → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (j : G) :
    HasDerivAt (fun s => groupSize (x s) j) (x' (Sum.inr j) + x' (Sum.inl j)) t :=
  (hasDerivAt_pi.1 hx (Sum.inr j)).add (hasDerivAt_pi.1 hx (Sum.inl j))

/-- **Nonnegativity for the limiting system.** Let `P` have nonnegative recruitment rates,
`0 < P.mu`, a nonnegative transmission matrix and PrEP fractions at most `1`. Let `x` be a
solution of `limitField P` on a convex set `I` of times. If every entry of `x t₀` is
nonnegative for some `t₀ ∈ I`, then every entry of `x t` is nonnegative for every `t ∈ I` with
`t₀ ≤ t`. -/
theorem limit_nonneg {P : Params G} (hPi : ∀ j, 0 ≤ P.recruit j) (hμ : 0 < P.mu)
    (hB : ∀ j m, 0 ≤ P.contact j m) (hε : ∀ j, P.prep j ≤ 1) {I : Set ℝ} (hI : Convex ℝ I)
    {x : ℝ → G ⊕ G → ℝ} (hx : ∀ t ∈ I, HasDerivAt x (limitField P (x t)) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (h₀ : ∀ i, 0 ≤ x t₀ i) : ∀ t ∈ I, t₀ ≤ t → ∀ i, 0 ≤ x t i :=
  MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    (contDiff_fieldOf P fun m => (cdApply (Sum.inl m)).div_const _).locallyLipschitz
    (fieldOf_nonneg_of_eq_zero P hPi hB hε fun _ hy m =>
      div_nonneg (hy _) (div_nonneg (hPi m) hμ.le))
    hI hx ht₀ h₀

/-- **Group sizes without disease-induced death.** Let `0 < P.mu` and `P.delta j = 0` for every
group `j`, let `r` be any prevalence map, and let `x` be a solution of `fieldOf P r` on `[0, ∞)`.
Then for every group `j` and every `t ≥ 0`,
`groupSize (x t) j = P.recruit j / P.mu + (groupSize (x 0) j - P.recruit j / P.mu) * exp (-(P.mu *
t))`.
In particular the group sizes do not depend on the PrEP fractions or on `r`. -/
theorem groupSize_eq_of_fieldOf {P : Params G} (hμ : 0 < P.mu) (hδ : ∀ j, P.delta j = 0)
    {r : (G ⊕ G → ℝ) → G → ℝ} {x : ℝ → G ⊕ G → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (fieldOf P r (x t)) t) (j : G) {t : ℝ} (ht : 0 ≤ t) :
    groupSize (x t) j = P.recruit j / P.mu +
      (groupSize (x 0) j - P.recruit j / P.mu) * Real.exp (-(P.mu * t)) := by
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => groupSize (x s) j)
      (P.recruit j - P.mu * groupSize (x s) j) s := by
    intro s hs
    have h := hasDerivAt_groupSize (hx s hs.1) j
    rwa [fieldOf_inr_add_inl, hδ, zero_mul, sub_zero] at h
  have h1 := le_of_hasDerivAt_le_affine hμ.ne' hd (fun s _ => le_rfl) ht
  have h2 := le_of_hasDerivAt_le_affine (f := fun s => -groupSize (x s) j)
    (a := -P.recruit j) hμ.ne' (fun s hs => (hd s hs).neg) (fun s _ => by linarith) ht
  simp only [sub_zero] at h1 h2
  have e : -P.recruit j / P.mu = -(P.recruit j / P.mu) := by ring
  rw [e] at h2
  nlinarith [Real.exp_pos (-(P.mu * t))]

/-- **Global stability of `𝓔₀` for the limiting system (Theorem B.1).** Let `0 < P.mu`,
`0 < P.recruit j` and `P.delta j = 0` for every group `j`, `0 ≤ P.contact j m` for all `j, m`,
and `P.prep j ≤ 1` for every `j`. If `controlReproductionNumber P < 1`, then there are
`K, β > 0` such that every solution `x` of `limitField P` on `[0, ∞)` with `OmegaStar P (x 0)`
satisfies, for every `t ≥ 0`, `OmegaStar P (x t)` and
`‖x t - dfe P‖ ≤ K * exp (-(β * t)) * ‖x 0 - dfe P‖` (sup norm). This global exponential
stability in `Ω*` gives the source's global asymptotic stability. -/
theorem limit_globalExpStable [DecidableEq G] {P : Params G} (hμ : 0 < P.mu)
    (hPi : ∀ j, 0 < P.recruit j) (hδ : ∀ j, P.delta j = 0) (hB : ∀ j m, 0 ≤ P.contact j m)
    (hε : ∀ j, P.prep j ≤ 1) (hR : controlReproductionNumber P < 1) :
    ∃ K β : ℝ, 0 < K ∧ 0 < β ∧ ∀ x : ℝ → G ⊕ G → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (limitField P (x t)) t) → OmegaStar P (x 0) →
      ∀ t, 0 ≤ t → OmegaStar P (x t) ∧
        ‖x t - dfe P‖ ≤ K * Real.exp (-(β * t)) * ‖x 0 - dfe P‖ := by
  have hPi0 : ∀ j, 0 ≤ P.recruit j := fun j => (hPi j).le
  have hF := ngmF_nonneg hPi0 hB hε
  set M : Matrix G G ℝ := ngmV P - ngmF P with hMdef
  have hMM : M.IsNonsingularMMatrix := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp only [hMdef, Matrix.sub_apply, ngmV, diagonal_apply_ne _ hij, zero_sub,
        Left.neg_nonpos_iff]
      exact hF i j
    · rw [hMdef, neg_sub]
      exact (isHurwitz_sub_iff_R0_lt_one hF (ngmV_isNonsingularMMatrix hμ fun j => (hδ j).ge)).2 hR
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 hMM.isUnit
  set w : G → ℝ := (fun _ => (1 : ℝ)) ᵥ* M⁻¹ with hwdef
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    Finset.sum_nonneg fun i _ => mul_nonneg zero_le_one (hMM.inv_nonneg i j)
  have hwM : w ᵥ* M = fun _ => 1 := by
    rw [hwdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  have hwμ : ∀ j, 1 ≤ P.mu * w j := by
    intro j
    have h := congrFun hwM j
    simp only [Matrix.vecMul, dotProduct, hMdef, Matrix.sub_apply, mul_sub,
      Finset.sum_sub_distrib, ngmV, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hδ, add_zero] at h
    have : 0 ≤ ∑ i, w i * ngmF P i j := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hF i j)
    nlinarith
  set W : ℝ := 1 + ∑ j, w j with hWdef
  have hW : 0 < W := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hw0 j
    linarith
  have hwW : ∀ j, w j ≤ W := fun j => by
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hw0 i) (Finset.mem_univ j)
    linarith
  set c : ℝ := (Fintype.card G : ℝ) with hcdef
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨2 + P.mu * W * c + 1, min P.mu W⁻¹, by positivity, lt_min hμ (inv_pos.2 hW), ?_⟩
  intro x hx h0 t ht
  have hxI : ∀ s ∈ Ici (0 : ℝ), HasDerivAt x (limitField P (x s)) s := fun s hs => hx s hs
  have hnn : ∀ s, 0 ≤ s → ∀ i, 0 ≤ x s i := fun s hs =>
    limit_nonneg hPi0 hμ hB hε (convex_Ici 0) hxI self_mem_Ici h0.1.1 s hs hs
  -- susceptibles stay below `Π_j / μ`
  have hS : ∀ s, 0 ≤ s → ∀ j, x s (Sum.inr j) ≤ P.recruit j / P.mu := by
    intro s hs j
    have h1 := le_of_hasDerivAt_le_affine (f := fun s => x s (Sum.inr j)) (a := P.recruit j)
      hμ.ne' (fun r hr => hasDerivAt_pi.1 (hx r hr.1) (Sum.inr j)) (fun r hr => by
        have hr0 := hnn r hr.1
        rw [limitField, fieldOf_inr]
        have : 0 ≤ (1 - P.prep j) * (∑ m, P.contact j m * limitPrevalence P (x r) m) *
            x r (Sum.inr j) :=
          mul_nonneg (mul_nonneg (sub_nonneg.2 (hε j)) (Finset.sum_nonneg fun m _ =>
            mul_nonneg (hB j m) (div_nonneg (hr0 _) (div_nonneg (hPi0 m) hμ.le)))) (hr0 _)
        linarith) hs
    have h2 : (x 0 (Sum.inr j) - P.recruit j / P.mu) * Real.exp (-(P.mu * (s - 0))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [h0.2 j]) (Real.exp_pos _).le
    linarith
  -- total population
  have hNj := fun j => groupSize_eq_of_fieldOf hμ hδ hx j ht
  have htot : totalPop (x t) ≤ (∑ j, P.recruit j) / P.mu := by
    have e : totalPop (x t) = (∑ j, P.recruit j) / P.mu +
        (totalPop (x 0) - (∑ j, P.recruit j) / P.mu) * Real.exp (-(P.mu * t)) := by
      simp only [totalPop, hNj, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_div]
    rw [e]
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h0.1.2) (Real.exp_pos (-(P.mu * t))).le
    linarith
  refine ⟨⟨⟨hnn t ht, htot⟩, hS t ht⟩, ?_⟩
  -- the linear Lyapunov function `L = w ⬝ I`
  set L : ℝ → ℝ := fun s => ∑ j, w j * x s (Sum.inl j) with hLdef
  have hLd : ∀ s, 0 ≤ s → HasDerivAt L (∑ j, w j * limitField P (x s) (Sum.inl j)) s :=
    fun s hs => HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 (hx s hs) (Sum.inl j)).const_mul _
  have hLle : ∀ s, 0 ≤ s → ∑ j, w j * limitField P (x s) (Sum.inl j) ≤ 0 - W⁻¹ * L s := by
    intro s hs
    have hs0 := hnn s hs
    have hcomp : ∀ j, limitField P (x s) (Sum.inl j) ≤
        -∑ m, M j m * x s (Sum.inl m) := by
      intro j
      rw [limitField, fieldOf_inl, hδ, add_zero]
      have hsum : (1 - P.prep j) * (∑ m, P.contact j m * limitPrevalence P (x s) m) *
          x s (Sum.inr j) ≤ ∑ m, ngmF P j m * x s (Sum.inl m) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ => ?_
        have hm := hPi m
        have hjj := hPi j
        have hSj := hS s hs j
        have hk : 0 ≤ (1 - P.prep j) * (P.contact j m * limitPrevalence P (x s) m) :=
          mul_nonneg (sub_nonneg.2 (hε j)) (mul_nonneg (hB j m)
            (div_nonneg (hs0 _) (div_nonneg hm.le hμ.le)))
        calc (1 - P.prep j) * (P.contact j m * limitPrevalence P (x s) m) * x s (Sum.inr j)
            ≤ (1 - P.prep j) * (P.contact j m * limitPrevalence P (x s) m) *
              (P.recruit j / P.mu) := mul_le_mul_of_nonneg_left hSj hk
          _ = ngmF P j m * x s (Sum.inl m) := by
            simp only [ngmF, limitPrevalence]
            field_simp
      simp only [hMdef, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, ngmV, diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hδ, add_zero]
      linarith
    have h1 : ∑ j, w j * limitField P (x s) (Sum.inl j) ≤ -∑ j, x s (Sum.inl j) := by
      calc ∑ j, w j * limitField P (x s) (Sum.inl j)
          ≤ ∑ j, w j * -∑ m, M j m * x s (Sum.inl m) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcomp j) (hw0 j)
        _ = -∑ m, (w ᵥ* M) m * x s (Sum.inl m) := by
            simp only [Matrix.vecMul, dotProduct, mul_neg, Finset.sum_neg_distrib,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
            ring
        _ = -∑ j, x s (Sum.inl j) := by simp [hwM]
    have h2 : L s ≤ W * ∑ j, x s (Sum.inl j) := by
      simp only [hLdef, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwW j) (hs0 _)
    have h3 : W⁻¹ * L s ≤ ∑ j, x s (Sum.inl j) := by
      rw [inv_mul_le_iff₀ hW]
      exact h2
    linarith
  have hLt := le_of_hasDerivAt_le_affine (inv_pos.2 hW).ne' (fun s hs => hLd s hs.1)
    (fun s hs => hLle s hs.1) ht
  simp only [zero_div, sub_zero, zero_add] at hLt
  -- componentwise bounds
  set d₀ : ℝ := ‖x 0 - dfe P‖ with hd₀
  have hcomp0 : ∀ i, |x 0 i - dfe P i| ≤ d₀ := fun i => by
    have := norm_le_pi_norm (x 0 - dfe P) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hL0 : L 0 ≤ W * c * d₀ := by
    have h1 : ∀ j, w j * x 0 (Sum.inl j) ≤ W * d₀ := fun j => by
      have := hcomp0 (Sum.inl j)
      simp only [dfe, Sum.elim_inl, Pi.zero_apply, sub_zero] at this
      have hx0 := (abs_le.1 this).2
      have := h0.1.1 (Sum.inl j)
      have hd : 0 ≤ d₀ := norm_nonneg _
      nlinarith [hw0 j, hwW j]
    calc L 0 ≤ ∑ _j : G, W * d₀ := Finset.sum_le_sum fun j _ => h1 j
      _ = W * c * d₀ := by simp [hcdef]; ring
  have hβ1 : Real.exp (-(W⁻¹ * t)) ≤ Real.exp (-(min P.mu W⁻¹ * t)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right P.mu W⁻¹])
  have hβ2 : Real.exp (-(P.mu * t)) ≤ Real.exp (-(min P.mu W⁻¹ * t)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left P.mu W⁻¹])
  set E : ℝ := Real.exp (-(min P.mu W⁻¹ * t)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hd0 : 0 ≤ d₀ := norm_nonneg _
  have hI : ∀ j, x t (Sum.inl j) ≤ P.mu * W * c * d₀ * E := by
    intro j
    have h1 : w j * x t (Sum.inl j) ≤ L t :=
      Finset.single_le_sum (f := fun j => w j * x t (Sum.inl j))
        (fun i _ => mul_nonneg (hw0 i) (hnn t ht _)) (Finset.mem_univ j)
    have h2 : x t (Sum.inl j) ≤ P.mu * L t := by
      have := hnn t ht (Sum.inl j)
      nlinarith [hwμ j]
    have hL0' : 0 ≤ L 0 := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (h0.1.1 _)
    have h3 : L t ≤ W * c * d₀ * E := by
      calc L t ≤ L 0 * Real.exp (-(W⁻¹ * t)) := hLt
        _ ≤ (W * c * d₀) * E := mul_le_mul hL0 hβ1 (Real.exp_pos _).le (by positivity)
    nlinarith
  rw [hd₀] at hI ⊢
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  rcases i with j | j
  · have e0 : dfe P (Sum.inl j) = 0 := rfl
    rw [e0, sub_zero, abs_of_nonneg (hnn t ht _)]
    have := hI j
    have := mul_nonneg hEpos.le (norm_nonneg (x 0 - dfe P))
    nlinarith
  · have e0 : dfe P (Sum.inr j) = P.recruit j / P.mu := rfl
    rw [e0]
    have hN := hNj j
    simp only [groupSize] at hN
    have hNj0 : |x 0 (Sum.inr j) + x 0 (Sum.inl j) - P.recruit j / P.mu| ≤ 2 * ‖x 0 - dfe P‖ := by
      have h1 := hcomp0 (Sum.inr j)
      have h2 := hcomp0 (Sum.inl j)
      simp only [dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero] at h1 h2
      rw [hd₀] at h1 h2
      calc |x 0 (Sum.inr j) + x 0 (Sum.inl j) - P.recruit j / P.mu|
          = |(x 0 (Sum.inr j) - P.recruit j / P.mu) + x 0 (Sum.inl j)| := by ring_nf
        _ ≤ |x 0 (Sum.inr j) - P.recruit j / P.mu| + |x 0 (Sum.inl j)| := abs_add_le _ _
        _ ≤ 2 * ‖x 0 - dfe P‖ := by linarith
    have hexp : |(x 0 (Sum.inr j) + x 0 (Sum.inl j) - P.recruit j / P.mu) *
        Real.exp (-(P.mu * t))| ≤ 2 * ‖x 0 - dfe P‖ * E := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hNj0 hβ2 (Real.exp_pos _).le (by positivity)
    have hIj := hI j
    have hIj0 := hnn t ht (Sum.inl j)
    have e : x t (Sum.inr j) - P.recruit j / P.mu =
        (x 0 (Sum.inr j) + x 0 (Sum.inl j) - P.recruit j / P.mu) * Real.exp (-(P.mu * t)) -
          x t (Sum.inl j) := by linarith
    rw [e]
    calc |(x 0 (Sum.inr j) + x 0 (Sum.inl j) - P.recruit j / P.mu) * Real.exp (-(P.mu * t)) -
          x t (Sum.inl j)|
        ≤ |(x 0 (Sum.inr j) + x 0 (Sum.inl j) - P.recruit j / P.mu) *
            Real.exp (-(P.mu * t))| + |x t (Sum.inl j)| := abs_sub _ _
      _ ≤ 2 * ‖x 0 - dfe P‖ * E + P.mu * W * c * ‖x 0 - dfe P‖ * E := by
          rw [abs_of_nonneg hIj0]
          linarith
      _ ≤ (2 + P.mu * W * c + 1) * E * ‖x 0 - dfe P‖ := by
          nlinarith [mul_nonneg hEpos.le (norm_nonneg (x 0 - dfe P))]

end Domains.Biology.Epidemiology.MultigroupHIVPrEP
