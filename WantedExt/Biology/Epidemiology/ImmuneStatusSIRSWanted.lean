/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Well-posedness and disease-free threshold of the immune-status-structured SIRS model

Barbarossa and Röst (2015) study model (M1): susceptibles `S`, infectives `I` and immune hosts
with density `r(t, z)` over an immune status `z ∈ [z_m, z_M]` that wanes at speed `g(z)` and is
boosted by contacts with infectives, with total population `N = S + I + ∫ r dz`:

  `S' = b(N) - β S I / N - d S + g(z_m) r(t, z_m)`,
  `I' = β S I / N - (γ + d + d_I) I`,
  `∂_t r - ∂_z (g r) = -d r + β (I / N) (∫_{z_m}^{z} p(z, v) r(t, v) dv - r(t, z))`,
  `g(z_M) r(t, z_M) = γ I + β (I / N) ∫_{z_m}^{z_M} p(z_M, v) r(t, v) dv`.

The model, its weak solutions and the stability notions are those of
`Domains.Biology.Epidemiology.ImmuneStatusSIRS`, whose module docstring explains how the boosting
law `p` is read and why solutions are taken in the weak sense. The source states Theorem 1 (a
unique solution on `[0, ∞)`), Theorem 2 (positive invariance of the nonnegative cone),
Proposition 1 (the disease-free equilibrium `(N*, 0, 0)` is the only one with `I = 0`),
Theorem 3 (local stability when `R₀ = β / (γ + d + d_I) < 1`), Proposition 2 (instability when
`R₀ > 1`) and Theorem 4 (global asymptotic stability when `R̃₀ = β / (γ + d) < 1`); the preprint
numbers Theorems 1–4 as 3.1, 3.2, 4.1 and 4.2.

Points where the statement below makes the source precise:

* Theorem 1 states a classical solution of an abstract Cauchy problem on
  `ℝ × ℝ × L¹(z_m, z_M)` for every nonnegative initial state in that space, which excludes `0`.
  The result its proof relies on (Pazy 1983, Theorem 6.1.5) gives a classical solution for initial
  data in the domain of the generator, and the source notes that the Lipschitz continuity of the
  nonlinear part gives a unique mild solution; the statement takes weak solutions, which are the
  mild ones (Ball 1977), with the boundary condition of (M1) including the boosts to `z_M`. The
  initial state lies in the nonnegative cone and is not `0` (its total population is positive).
* The source's normalization `∫_v^{z_M} p(z, v) dz = 1` counts the atoms of `p(·, v)` at `z_M`
  and at `z = v` (no boost). The real function `p` of the displayed equations has no atom at
  `z = v`: every boosting contact moves the host (the loss term `-r(t, z)`), so the source's case
  without boosting is outside the model. For such a function the normalization reads
  `p(z_M, v) + ∫_v^{z_M} p(z, v) dz = 1` (`BoostingKernel`), the condition under which the source
  derives `R' = γ I - g(z_m) r(t, z_m) - d R`.
* Stability is Lyapunov stability for the solutions with initial state in the nonnegative cone,
  in the norm `|S| + |I| + ∫ |r|` of the source's state space, and global asymptotic stability
  adds that every such solution tends to `(N*, 0, 0)` in that norm.

The statement leaves out what `Domains.Biology.Epidemiology.ImmuneStatusSIRS` proves: that
`(N*, 0, 0)` is an equilibrium (`isEquilibrium_diseaseFree`, with `BirthRate.map_Nstar`) and that
`R₀ ≤ R̃₀`, with equality when `d_I = 0` (`R0_le_tildeR0`, `R0_eq_tildeR0_of_dI_eq_zero`).

Remarks for a proof. The abstract problem in the proof of Theorem 1 has no boosting flux at `z_M`
in its boundary condition, so a proof treats that flux as a Lipschitz perturbation of the
boundary condition. The proof of Theorem 4 picks `ξ < 1` with `b'(0) ξ > d`, which Assumption 2
does not give (it gives `b'(0) ≥ d`); a lower bound on `N` follows instead from
`N' ≥ -d_I I(0) e^{-q t}` while `N ≤ N*`, where `q = γ + d + d_I - β > d_I` exactly when
`R̃₀ < 1`.

Sources: M. V. Barbarossa and G. Röst, "Immuno-epidemiology of a population structured by immune
status: a mathematical study of waning immunity and immune system boosting", J. Math. Biol. 71
(2015) 1737–1770, Section 2 (model (M1), Assumptions 1–3, Eqs. (2)–(6)), Theorems 1–4 and
Propositions 1 and 2; preprint arXiv:1411.3195 (Theorems 3.1, 3.2, 4.1 and 4.2); A. Pazy,
"Semigroups of linear operators and applications to partial differential equations", Springer
(1983), Section 6.1; J. M. Ball,
"Strongly continuous semigroups, weak solutions, and the variation of constants formula", Proc.
Amer. Math. Soc. 63 (1977) 370–373.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImmuneStatusSIRS

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ImmuneStatusSIRSWanted

open MeasureTheory Set Domains.Biology.Epidemiology.ImmuneStatusSIRS

/-- **Well-posedness and disease-free threshold of the immune-status-structured SIRS model.**
Barbarossa and Röst (2015), Theorems 1–4 and Propositions 1, 2, for model (M1) with
parameters `P` and population size `Nstar` satisfying `P.Assumptions Nstar`: `zmin < zmax`,
`β ≥ 0`, `γ > 0`, `d > 0`, `dI ≥ 0`; the birth rate `b` is `C¹` on `[0, ∞)` with values in
`[0, b₊]` there for some `b₊ > 0`, `b(0) = 0`, `Nstar > 0`, `b(N) > d N` for `0 < N < Nstar`,
`b(N) < d N` for `N > Nstar` and `b'(Nstar) < d`; the waning speed `g` is `C¹` and positive on
`[zmin, zmax]`; and the boosting kernel `p` satisfies `0 ≤ p z v ≤ 1` for
`zmin ≤ v ≤ z ≤ zmax`, is continuous on `{zmin ≤ v ≤ z < zmax}`, has `p zmax` of class `C¹` on
`[zmin, zmax]`, and `p zmax v + ∫_v^{zmax} p z v dz = 1` for `v ∈ [zmin, zmax]`. Then:
1. (Well-posedness.) For `S⁰ ≥ 0`, `I⁰ ≥ 0` and `ψ` integrable and nonnegative on
   `[zmin, zmax]`, with positive total population `S⁰ + I⁰ + ∫ ψ`, there is a weak solution
   (`IsWeakSolution`) with initial state `(S⁰, I⁰, ψ)` that stays nonnegative, and every weak
   solution with that initial state (`r(0) = ψ` almost everywhere) agrees with it at all times
   `t ≥ 0` (`r(t)` almost everywhere on `[zmin, zmax]`).
2. (Positive invariance.) Every weak solution whose initial state lies in the nonnegative cone
   (`IsNonneg`) stays in it at all times `t ≥ 0`.
3. (Disease-free equilibrium.) Every equilibrium (`IsEquilibrium`) `(S*, 0, r̄)` has
   `S* = Nstar` and `r̄ = 0` almost everywhere on `[zmin, zmax]`. (That `(Nstar, 0, 0)` is an
   equilibrium is `isEquilibrium_diseaseFree`, with `BirthRate.map_Nstar`.)
4. If `R0 P = β / (γ + d + dI) < 1`, the disease-free state is stable
   (`IsStableDiseaseFree`); if `R0 P > 1`, it is not.
5. If `tildeR0 P = β / (γ + d) < 1`, the disease-free state is globally asymptotically stable
   (`IsGloballyAsymptoticallyStableDiseaseFree`).

Source: Barbarossa and Röst (2015), J. Math. Biol. 71, Sections 2–4. -/
theorem_wanted wellPosed_and_diseaseFree_threshold (P : Parameters) (Nstar : ℝ)
    (hP : P.Assumptions Nstar) :
    (∀ (S₀ I₀ : ℝ) (ψ : ℝ → ℝ), 0 ≤ S₀ → 0 ≤ I₀ → IntegrableOn ψ (Icc P.zmin P.zmax) →
      (∀ z ∈ Icc P.zmin P.zmax, 0 ≤ ψ z) → 0 < totalPopulation P S₀ I₀ ψ →
      ∃ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), IsWeakSolution P S I r ∧ S 0 = S₀ ∧ I 0 = I₀ ∧
        (∀ z ∈ Icc P.zmin P.zmax, r 0 z = ψ z) ∧
        (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ ∀ z ∈ Icc P.zmin P.zmax, 0 ≤ r t z) ∧
        ∀ (S' I' : ℝ → ℝ) (r' : ℝ → ℝ → ℝ), IsWeakSolution P S' I' r' → S' 0 = S₀ →
          I' 0 = I₀ → r' 0 =ᵐ[volume.restrict (Icc P.zmin P.zmax)] ψ →
          ∀ t, 0 ≤ t → S' t = S t ∧ I' t = I t ∧
            r' t =ᵐ[volume.restrict (Icc P.zmin P.zmax)] r t) ∧
    (∀ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), IsWeakSolution P S I r → IsNonneg P (S 0) (I 0) (r 0) →
      ∀ t, 0 ≤ t → IsNonneg P (S t) (I t) (r t)) ∧
    (∀ (Sstar : ℝ) (rbar : ℝ → ℝ), IsEquilibrium P Sstar 0 rbar →
      Sstar = Nstar ∧ rbar =ᵐ[volume.restrict (Icc P.zmin P.zmax)] 0) ∧
    (R0 P < 1 → IsStableDiseaseFree P Nstar) ∧
    (1 < R0 P → ¬ IsStableDiseaseFree P Nstar) ∧
    (tildeR0 P < 1 → IsGloballyAsymptoticallyStableDiseaseFree P Nstar)

/-- **Well-posedness and disease-free threshold of the general immune-status-structured SIRS
model.** Barbarossa and Röst (2015), Theorems 3.1–3.2, Proposition 1, Theorems 4.1–4.2 and
Proposition 2, for the full boost law
`c_max(v) δ_{z_M} + c₀(v) p₀(·, v) + c₁(v) δ_v`, with
`c₁(v) = 1 - c_max(v) - c₀(v)`. Let `P : GeneralBoostParameters` and `Nstar` satisfy
`P.Assumptions Nstar`. Then:
1. Every nonnegative integrable initial state with positive total population has a unique weak
   solution (`GeneralBoostParameters.IsWeakSolution`) on `[0, ∞)`, and that solution remains
   nonnegative.
2. The nonnegative cone is positively invariant.
3. The disease-free equilibrium is uniquely `(Nstar, 0, 0)`.
4. `R0 P.toParameters ≤ tildeR0 P.toParameters`, with equality when `P.dI = 0`.
5. The equilibrium is stable when `R0 P.toParameters < 1`, unstable when that quantity exceeds one,
   and globally asymptotically stable when `tildeR0 P.toParameters < 1`.

The weak formulation is derived here from the source's mild-solution argument. Continuity of
`p0(·, v)` is stated for each `v`; a.e. joint measurability of the uncurried density is imposed
separately as an explicit formalization condition for the source's iterated integrals. The endpoint
condition `c0 zmax = 0` is derived from the support `(v, zmax)` and total mass one.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §§2.2–2.3, (2)–(6), Theorems 3.1–3.2, Proposition 1,
Theorems 4.1–4.2 and Proposition 2)][barbarossa2014immuno]. -/
theorem_wanted generalBoost_wellPosed_and_diseaseFree_threshold
    (P : GeneralBoostParameters) (Nstar : ℝ) (hP : P.Assumptions Nstar) :
    (∀ (S₀ I₀ : ℝ) (ψ : ℝ → ℝ), 0 ≤ S₀ → 0 ≤ I₀ → IntegrableOn ψ (Icc P.zmin P.zmax) →
      (∀ z ∈ Icc P.zmin P.zmax, 0 ≤ ψ z) →
      0 < totalPopulation P.toParameters S₀ I₀ ψ →
      ∃ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), P.IsWeakSolution S I r ∧ S 0 = S₀ ∧ I 0 = I₀ ∧
        (∀ z ∈ Icc P.zmin P.zmax, r 0 z = ψ z) ∧
        (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ ∀ z ∈ Icc P.zmin P.zmax, 0 ≤ r t z) ∧
        ∀ (S' I' : ℝ → ℝ) (r' : ℝ → ℝ → ℝ), P.IsWeakSolution S' I' r' → S' 0 = S₀ →
          I' 0 = I₀ → r' 0 =ᵐ[volume.restrict (Icc P.zmin P.zmax)] ψ →
          ∀ t, 0 ≤ t → S' t = S t ∧ I' t = I t ∧
            r' t =ᵐ[volume.restrict (Icc P.zmin P.zmax)] r t) ∧
    (∀ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), P.IsWeakSolution S I r →
      IsNonneg P.toParameters (S 0) (I 0) (r 0) →
      ∀ t, 0 ≤ t → IsNonneg P.toParameters (S t) (I t) (r t)) ∧
    (P.IsEquilibrium Nstar 0 0 ∧
      ∀ (Sstar : ℝ) (rbar : ℝ → ℝ), P.IsEquilibrium Sstar 0 rbar →
        Sstar = Nstar ∧ rbar =ᵐ[volume.restrict (Icc P.zmin P.zmax)] 0) ∧
    (R0 P.toParameters ≤ tildeR0 P.toParameters) ∧
    (P.dI = 0 → R0 P.toParameters = tildeR0 P.toParameters) ∧
    (R0 P.toParameters < 1 → P.IsStableDiseaseFree Nstar) ∧
    (1 < R0 P.toParameters → ¬ P.IsStableDiseaseFree Nstar) ∧
    (tildeR0 P.toParameters < 1 → P.IsGloballyAsymptoticallyStableDiseaseFree Nstar)

end WantedExt.Biology.Epidemiology.ImmuneStatusSIRSWanted
