/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIREradicationTime

/-!
# Value function of the SIR eradication-time problem

Hynd, Ikpe and Pendleton (2021) minimize the time at which the infected level of the SIR
system controlled by a vaccination rate reaches a threshold
(`Domains.Biology.Epidemiology.SIREradicationTime`). They prove that the controlled system is
well posed, that an optimal vaccination rate exists, that the value function satisfies the
dynamic programming principle and is the unique continuous viscosity solution of its
Hamilton–Jacobi–Bellman equation with three boundary conditions, and that it is locally
semiconcave.

Points where the statement below makes the source precise:

* Viscosity solutions are those of `MathlibExt.Analysis.ViscositySolution`, with globally `C¹`
  test functions. The source uses test functions that are `C¹` near the point; on the open set
  where the equation is posed, the two notions agree.
* "Twice differentiable almost everywhere" is read in the sense of Alexandrov's theorem: at
  almost every point of the open quarter-plane the value function has a second-order Taylor
  expansion, with an error that is `o(‖h‖²)`. The source asserts it as a consequence of
  Theorem 1.3 but proves only first-order differentiability almost everywhere, by Rademacher's
  theorem; the second-order expansion follows from Theorem 1.3 by Alexandrov's theorem, which
  the source does not cite.
* The source's claim that the trajectory meets the threshold with `β S < γ` is stated for every
  admissible control and every time `t > 0` at which `I = μ`, from initial data with `y ≥ μ`.
  Corollary 2.3 states it at the first hitting time for `x > 0` and `y > μ`; the source does not
  prove the cases `x = 0` and `y = μ`, which follow from the same argument: `S` never increases,
  and `I` increases only while `β S > γ`. The source states when the threshold is hit in
  Section 1.2 and in the proof of Corollary 3.2.

Source: R. Hynd, D. Ikpe and T. Pendleton, "An eradication time problem for the SIR model",
J. Differential Equations 303 (2021) 214–252, <https://doi.org/10.1016/j.jde.2021.09.001>;
arXiv:2008.12744v2, Theorem 1.2, Theorem 1.3, Lemma 2.1, Lemma 2.2, Corollary 2.3,
Theorem 2.5, Lemma 3.1, Corollary 3.2, Proposition 3.3, Proposition 3.4, Corollary 3.5 and
Lemma 3.6.
-/

open Set Filter Topology MeasureTheory Asymptotics MathlibExt.Analysis.ViscositySolution

namespace WantedExt.Biology.Epidemiology.SIREradicationTimeWanted

open Domains.Biology.Epidemiology.SIREradicationTime

/-- **Value function of the SIR eradication-time problem.** Let `β, γ, μ > 0`
(`Params.Positive`). Write `(S^r, I^r)` for the trajectory of the controlled system
`S' = -β S I - r S`, `I' = β S I - γ I` with an admissible vaccination rate `r`
(`IsAdmissible`: measurable, with values in `[0, 1]` on `[0, ∞)`), `u^r(x, y)` for its
eradication time `inf {t > 0 : I^r(t) = μ}` (`0` when the set is empty), and `u` for the value
function, the infimum of `u^r` over admissible `r`. Then:

1. (The controlled system.) For admissible `r` and `x, y ≥ 0`, a solution (`IsSolution`) with
   `S(0) = x`, `I(0) = y` exists, any two agree on `[0, ∞)`, its coordinates are Lipschitz on
   `[0, ∞)`, and if `y > 0` then `S^r(t)` converges to a limit in `[0, γ / β)` and `I^r(t) → 0`.
2. (Hitting the threshold.) For admissible `r` and `x ≥ 0`: if `y > μ`, or if `y = μ` and
   `β x > γ`, then `I^r(t) = μ` for some `t > 0`; if `y = μ` and `β x ≤ γ`, then `I^r(t) < μ`
   for all `t > 0`; and whenever `y ≥ μ`, `t > 0` and `I^r(t) = μ`, then `β S^r(t) < γ`.
   Corollary 2.3 states the last claim at the first hitting time for `x > 0` and `y > μ`; the
   source does not prove the cases `x = 0` and `y = μ`, which follow from the same monotonicity
   argument. The source states when the threshold is hit in Section 1.2 and in the proof of
   Corollary 3.2.
3. (Existence.) For `x ≥ 0`, `y ≥ μ` some admissible `r*` has `u^{r*}(x, y) ≤ u^r(x, y)` for
   every admissible `r`.
4. (Dynamic programming.) For `x ≥ 0`, `y ≥ μ` and `0 ≤ t ≤ u(x, y)`, `u(x, y)` is the minimum
   of `t + u(S^r(t), I^r(t))` over admissible `r`.
5. (Characterization.) `u` is continuous on `[0, ∞) × [μ, ∞)`, is a viscosity solution of
   `β x y ∂ₓu + x (∂ₓu)⁺ + (γ - β x) y ∂ᵧu = 1` (`hamiltonian`) on `(0, ∞) × (μ, ∞)`, and
   satisfies `u(x, μ) = 0` for `0 ≤ x ≤ γ / β`, `u(0, y) = log(y / μ) / γ` for `y ≥ μ` and
   `u(x, y) → ∞` as `x + y → ∞` (`SatisfiesBoundaryConditions`); every function continuous on
   `[0, ∞) × [μ, ∞)` with these properties equals `u` there.
6. (Semiconcavity.) For every convex compact `K ⊆ (0, ∞) × (μ, ∞)` there is `L` such that
   `u(x, y) - (L / 2) (x² + y²)` is concave on `K`; and at almost every point `p` of
   `(0, ∞) × (μ, ∞)` there are a linear map `g` and a bilinear map `A` with
   `u(p + h) = u(p) + g(h) + A(h, h) / 2 + o(‖h‖²)` as `h → 0`. The source does not prove
   this second claim; it follows from the first by Alexandrov's theorem, which the source does
   not cite.
7. (Bounds.) For `x ≥ 0` and `y ≥ μ`,
   `(log(x + y) - log(γ / β + μ)) / max(γ, 1) ≤ u(x, y) ≤ (x + y) / (μ γ)`.

Source: R. Hynd, D. Ikpe and T. Pendleton, J. Differential Equations 303 (2021) 214–252
(arXiv:2008.12744v2: Lemma 2.1, Lemma 2.2, Corollary 2.3, Corollary 3.2, Theorem 2.5,
Proposition 3.4, Proposition 3.3, Corollary 3.5, Theorem 1.2, Theorem 1.3, Lemma 3.1 and
Lemma 3.6). -/
public theorem_wanted valueFunction_eradicationTime (P : Params) (hP : P.Positive) :
    (∀ r, IsAdmissible r → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∃ z, IsSolution P r x y z) ∧
      (∀ z z', IsSolution P r x y z → IsSolution P r x y z' → EqOn z z' (Ici 0)) ∧
      (∃ K : NNReal, LipschitzOnWith K (fun t => (trajectory P r x y t).1) (Ici 0) ∧
        LipschitzOnWith K (fun t => (trajectory P r x y t).2) (Ici 0)) ∧
      (0 < y → ∃ L ∈ Ico 0 (P.γ / P.β),
        Tendsto (fun t => (trajectory P r x y t).1) atTop (𝓝 L) ∧
        Tendsto (fun t => (trajectory P r x y t).2) atTop (𝓝 0))) ∧
    (∀ r, IsAdmissible r → ∀ x : ℝ, 0 ≤ x →
      (∀ y, P.μ < y → ∃ t, 0 < t ∧ (trajectory P r x y t).2 = P.μ) ∧
      (P.γ < P.β * x → ∃ t, 0 < t ∧ (trajectory P r x P.μ t).2 = P.μ) ∧
      (P.β * x ≤ P.γ → ∀ t, 0 < t → (trajectory P r x P.μ t).2 < P.μ) ∧
      (∀ y, P.μ ≤ y → ∀ t, 0 < t → (trajectory P r x y t).2 = P.μ →
        P.β * (trajectory P r x y t).1 < P.γ)) ∧
    (∀ p ∈ domain P, ∃ r, IsAdmissible r ∧
      ∀ r', IsAdmissible r' → eradicationTime P r p ≤ eradicationTime P r' p) ∧
    (∀ p ∈ domain P, ∀ t ∈ Icc 0 (valueFunction P p),
      IsLeast {s | ∃ r, IsAdmissible r ∧ s = t + valueFunction P (trajectory P r p.1 p.2 t)}
        (valueFunction P p)) ∧
    (ContinuousOn (valueFunction P) (domain P) ∧
      IsViscositySolution (hamiltonian P) (openDomain P) (valueFunction P) ∧
      SatisfiesBoundaryConditions P (valueFunction P) ∧
      ∀ w : ℝ × ℝ → ℝ, ContinuousOn w (domain P) →
        IsViscositySolution (hamiltonian P) (openDomain P) w →
        SatisfiesBoundaryConditions P w → EqOn w (valueFunction P) (domain P)) ∧
    (∀ K ⊆ openDomain P, Convex ℝ K → IsCompact K → ∃ L : ℝ,
      ConcaveOn ℝ K (fun p => valueFunction P p - L / 2 * (p.1 ^ 2 + p.2 ^ 2))) ∧
    (∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ openDomain P →
      ∃ (g : ℝ × ℝ →L[ℝ] ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ),
        (fun h => valueFunction P (p + h) - valueFunction P p - g h - A h h / 2) =o[𝓝 0]
          fun h => ‖h‖ ^ 2) ∧
    (∀ p ∈ domain P,
      (Real.log (p.1 + p.2) - Real.log (P.γ / P.β + P.μ)) / max P.γ 1 ≤ valueFunction P p ∧
        valueFunction P p ≤ (p.1 + p.2) / (P.μ * P.γ))

end WantedExt.Biology.Epidemiology.SIREradicationTimeWanted
