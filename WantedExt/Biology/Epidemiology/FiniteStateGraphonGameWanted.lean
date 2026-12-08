/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.FiniteStateGraphonGame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Finite-state graphon games: regularity of the minimizer and existence of equilibria

Two results of Aurell, Carmona, Dayanıklı and Laurière on the finite-state graphon game of
`Domains.Biology.Epidemiology.FiniteStateGraphonGame`:

* `exists_lipschitz_hamiltonianMinimizer`: for control-affine rates `Q^x(a, z) = Q₁(z) + a Q₂(z)`
  with locally Lipschitz `Q₂`, and running costs that are `C¹` and uniformly strongly convex in
  the control on a compact interval `A = [a₀, a₁]`, with `∂ₐ f` locally Lipschitz in `(t, z)`
  uniformly in `a`, the Hamiltonian minimizer is Lipschitz on every bounded set of
  `(t, z, h)` (source Lemma A.1).
* `exists_isForwardBackwardSolution`: if the graphon `w`, the bound and Lipschitz constant of the
  impact `K` and a Lipschitz constant `L` of the minimizer in the aggregate satisfy
  `‖w‖_{L²([0,1]²)} L_K L < 1`, the forward–backward system has a bounded measurable solution
  whose state distributions are probability vectors, and its feedback is a Nash equilibrium
  (source Theorem 2.8 with §2.3 and Theorem 2.6: Theorem 2.8 gives the bounded forward–backward
  solution `(u, p)`, and §2.3 with Theorem 2.6 yields the Nash equilibrium, as in
  `Model.isNashEquilibrium_of_isForwardBackwardSolution`).

The second statement assumes the regularity of the minimizer that the first one provides
(continuity in `(t, z, h)` and a Lipschitz constant in `z` on the bounded set reached by the
value functions), and it adds the regularity the formal statement needs: rates continuous in
`(a, z)` and Lipschitz in `z`, a running cost continuous in `(t, z, a)`, a terminal cost
continuous in `z`, and measurability of the data in the player index.

## References

* A. Aurell, R. Carmona, G. Dayanıklı, M. Laurière, *Finite State Graphon Games with Applications
  to Epidemics*, arXiv:2106.07859 (2021), Lemma A.1, §2.3 and Theorems 2.6 and 2.8,
  <https://doi.org/10.48550/arXiv.2106.07859>; Dyn. Games Appl. 12 (2022), 49–81.
-/

open MeasureTheory Set Matrix ProbabilityTheory
open Domains.Biology.Epidemiology.FiniteStateGraphonGame
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FiniteStateGraphonGameWanted

/-- **The Hamiltonian minimizer is locally Lipschitz** (Aurell et al., Lemma A.1). Let player `x`
have control set `A = [a₀, a₁]`, rates `Q^x(a, z) = Q₁(z) + a Q₂(z)` for `a ∈ A` with locally
Lipschitz entries of `Q₂`, and a running cost `a ↦ f^x(t, e, z, a)` that is `C¹` and strongly
convex on `A` with a modulus `μ > 0` independent of `(t, e, z)`, whose derivative `∂ₐ f` is
Lipschitz in `(t, z)` on bounded sets uniformly in `a ∈ A` and `e`. Then a Hamiltonian minimizer
`â` is Lipschitz on `[0, T] × [-C_z, C_z] × [-C_h, C_h]^E`, with a constant depending on
`T, C_z, C_h`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Condition 2.7 and
Lemma A.1. -/
theorem_wanted exists_lipschitz_hamiltonianMinimizer {E : Type*} [Fintype E] (M : Model E)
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
        |â x t e z h - â x t' e z' h'| ≤ L * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|)

/-- **Existence of a graphon-game equilibrium** (Aurell et al., Theorem 2.8 with §2.3 and
Theorem 2.6). Let `T > 0`, let `A = [a₀, a₁]`, let `w` be a graphon, and let every `Q^x(a, z)`,
`a ∈ A`, be a rate matrix with entries bounded by `q_max` (Condition 2.3 (i)), continuous in
`(a, z)` and `C_q`-Lipschitz in `z` (Condition 2.3 (ii) with `p = 1`). Let `K` be `L_K`-Lipschitz
in the control and bounded by `C_K` on `A` (Condition 2.4). Let `|f| ≤ F` and `|g| ≤ G`, with
`f^x` continuous in `(t, z, a)` and `g^x(e, ·)` continuous, and let the initial distributions be
probability vectors. Let `â` be a Hamiltonian minimizer that is continuous in `(t, z, h)` and
`L`-Lipschitz in `z` for `|z| ≤ C_K` and `|h| ≤ T F + G`, and let all data be measurable in the
player index. If `‖w‖_{L²([0,1]²)} L_K L < 1`, then the forward–backward system has a solution
`(u, p, Z)` with `u` and `p` bounded and measurable in `(x, t)`, every `p^x(t, ·)` a probability
vector, and the feedback `φ̂^x(t, e) = â^x_e(t, Z^x_t, u^x(t, ·))` a Nash equilibrium. Theorem 2.8
gives the bounded forward–backward solution `(u, p)`; the Nash conclusion is derived from it by
§2.3 with Theorem 2.6, as in `Model.isNashEquilibrium_of_isForwardBackwardSolution`.

Source: Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Conditions 2.3, 2.4, 2.7
and Theorem 2.8, with §2.3 and Theorem 2.6 for the Nash conclusion. -/
theorem_wanted exists_isForwardBackwardSolution {E : Type*} [Fintype E] (M : Model E)
    (hT : 0 < M.T) {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁) (hA : M.A = Icc a₀ a₁) (hw : IsGraphon M.w)
    (hrate : ∀ x a z, a ∈ M.A → IsRateMatrix (M.rateMatrix x a z)) {qmax Cq : ℝ}
    (hbdd : ∀ x e e' a z, a ∈ M.A → |M.q x e e' a z| ≤ qmax)
    (hqlip : ∀ x e e' a z z', a ∈ M.A → |M.q x e e' a z - M.q x e e' a z'| ≤ Cq * |z - z'|)
    (hqc : ∀ x e e', Continuous fun r : ℝ × ℝ => M.q x e e' r.1 r.2)
    (hqm : ∀ e e', Measurable fun r : ℝ × ℝ × ℝ => M.q r.1 e e' r.2.1 r.2.2) {LK CK : ℝ}
    (hKlip : ∀ a ∈ M.A, ∀ a' ∈ M.A, ∀ e, |M.K a e - M.K a' e| ≤ LK * |a - a'|)
    (hKb : ∀ a ∈ M.A, ∀ e, |M.K a e| ≤ CK) {F G : ℝ} (hfb : ∀ x t e z a, |M.f x t e z a| ≤ F)
    (hgb : ∀ x e z, |M.g x e z| ≤ G)
    (hfc : ∀ x e, Continuous fun r : ℝ × ℝ × ℝ => M.f x r.1 e r.2.1 r.2.2)
    (hgc : ∀ x e, Continuous (M.g x e))
    (hfm : ∀ e, Measurable fun r : ℝ × ℝ × ℝ × ℝ => M.f r.1 r.2.1 e r.2.2.1 r.2.2.2)
    (hgm : ∀ e, Measurable fun r : ℝ × ℝ => M.g r.1 e r.2)
    (hp₀ : ∀ x ∈ Icc (0 : ℝ) 1, (∀ e, 0 ≤ M.p₀ x e) ∧ ∑ e, M.p₀ x e = 1)
    (hp₀m : ∀ e, Measurable fun x => M.p₀ x e) {â : ℝ → ℝ → E → ℝ → (E → ℝ) → ℝ}
    (hâ : M.IsHamiltonianMinimizer â)
    (hâc : ∀ x e, Continuous fun r : ℝ × ℝ × (E → ℝ) => â x r.1 e r.2.1 r.2.2)
    (hâm : ∀ e, Measurable fun r : ℝ × ℝ × ℝ × (E → ℝ) => â r.1 r.2.1 e r.2.2.1 r.2.2.2)
    {L : ℝ} (hL : ∀ x t e z z' (h : E → ℝ), |z| ≤ CK → |z'| ≤ CK →
      (∀ e', |h e'| ≤ M.T * F + G) → |â x t e z h - â x t e z' h| ≤ L * |z - z'|)
    (hsmall : √(∫ r in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, M.w r.1 r.2 ^ 2) * LK * L < 1) :
    ∃ (u p : ℝ → ℝ → E → ℝ) (Z : ℝ → ℝ → ℝ), M.IsForwardBackwardSolution â u p Z ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 M.T, (∀ e, 0 ≤ p x t e) ∧ ∑ e, p x t e = 1) ∧
      (∃ C : ℝ, ∀ x t e, |u x t e| ≤ C ∧ |p x t e| ≤ C) ∧
      (∀ e, Measurable fun r : ℝ × ℝ => u r.1 r.2 e) ∧
      (∀ e, Measurable fun r : ℝ × ℝ => p r.1 r.2 e) ∧
      M.IsNashEquilibrium (fun y => feedback â y (Z y) (u y)) p

end WantedExt.Biology.Epidemiology.FiniteStateGraphonGameWanted
