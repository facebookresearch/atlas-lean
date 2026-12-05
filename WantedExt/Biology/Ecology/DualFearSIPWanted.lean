/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DualFearSIP
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card

/-!
# Fear-driven bifurcations of the dual-fear SIP model (wanted)

The fear levels `k₁` (reducing prey reproduction) and `k₂` (reducing transmission) of the
dual-fear SIP model (`Domains.Biology.Ecology.DualFearSIP`) act as bifurcation parameters at a
coexistence equilibrium `E₄`, where the characteristic polynomial of the Jacobian matrix is
`λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`.

* `saddleNode_bifurcation`: a zero eigenvalue (`det J(E₄) = 0`) that is simple, with Sotomayor's
  two nondegeneracy conditions, gives a saddle-node bifurcation as `k₁` or `k₂` crosses its
  critical value: on one side no equilibrium near `E₄`, on the other side exactly two, which tend
  to `E₄` as the fear level tends to the critical value.
* `hopf_bifurcation`: `Ψ₁ > 0`, `Ψ₃ > 0`, `Ψ₁ Ψ₂ = Ψ₃` and a nonzero derivative of `Ψ₁ Ψ₂ - Ψ₃`
  along the branch of equilibria give nonconstant periodic solutions near `E₄` for fear levels
  arbitrarily close to the critical value.

Both are applications of classical bifurcation theorems (Sotomayor 1973; Hopf 1942), whose proofs
need the implicit function theorem, a center manifold or Lyapunov–Schmidt reduction and, for the
Hopf bifurcation, the eigenvalue curves of `MathlibExt.CubicHopf`; neither theorem is in the
library. The source's other statements formalized here (nonnegativity, boundedness, the
existence and local stability of the susceptible-only equilibrium, the local stability of the
equilibria under the Routh–Hurwitz conditions, and the failure of `C¹` at the extinction state)
are proved in `Domains.Biology.Ecology.DualFearSIP`. Its Theorems 5.5 and 5.6 (transcritical
bifurcations at the infection-free equilibrium `E₃` in `k₁` and in `k₂`) and Theorem 7.2
(extinction of the infected prey for large `d₁`) are not formalized here.

The fear level varied is `k₁` when `κ k = (k, k₂)` and `k₂` when `κ k = (k₁, k)`.

## References

* K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, *Dual fear phenomenon in an
  eco-epidemiological model with prey aggregation*, Eur. Phys. J. Plus 139 (2024) 518,
  <https://doi.org/10.1140/epjp/s13360-024-05324-7>; numbering as in arXiv:2308.06772,
  Theorems 5.1–5.4.
* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer (2001), §4.2,
  Theorem 1 (Sotomayor's theorem), and §4.4 (the Hopf bifurcation theorem).
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.Ecology.DualFearSIPWanted

open Domains.Biology.Ecology.DualFearSIP Matrix

/-- **Saddle-node bifurcation driven by fear.** In the dual-fear SIP model, vary one fear level,
`k₁` (`κ k = (k, k₂)`) or `k₂` (`κ k = (k₁, k)`), the other parameters being fixed. Let `E` be an
equilibrium with positive densities at a critical fear level `k* > 0`, where the Jacobian matrix
`J = J(E)` has `det J = 0` and `tr J < 0`, the eigenvalue `0` is simple (the coefficient `Ψ₂` of
`λ` in the characteristic polynomial of `J` is nonzero), and, for nonzero vectors `v, w` with
`J v = 0` and `wᵀ J = 0`, Sotomayor's conditions `w · ∂ₖF(E, k*) ≠ 0` and `w · D²F(E)(v, v) ≠ 0`
hold, `F` being the vector field. Then there are a neighbourhood `U` of `E`, `ε > 0` and a side
`σ = ±1` such that for every fear level `k` with `0 < σ (k - k*) < ε` the field has no zero in
`U`, for every `k` with `0 < σ (k* - k) < ε` it has exactly two zeros in `U`, and these zeros tend
to `E` as `k` tends to `k*`: for every neighbourhood `V` of `E` there is `η > 0` such that for
every `k` with `0 < σ (k* - k) < η` every zero of the field in `U` lies in `V`. So two equilibria
collide at `E` and disappear as `k` crosses `k*`.

The source's version: a saddle-node bifurcation occurs near the coexistence equilibrium `E₄` as
`k₁` or `k₂` crosses a critical value at which `det J(E₄) = 0` and `tr J(E₄) < 0`. Its proof
invokes Sotomayor's theorem: for `k₁` it computes `w · ∂ₖF` and asserts that it is nonzero, it
asserts the second-derivative condition without computing it, and it does not require the zero
eigenvalue to be simple.

Source: K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, "Dual fear phenomenon in an
eco-epidemiological model with prey aggregation", Eur. Phys. J. Plus 139 (2024) 518,
arXiv:2308.06772, Theorems 5.1 and 5.2; the zero eigenvalue and the two nondegeneracy conditions
are those of the proof of Theorem 5.1, and the simplicity of the zero eigenvalue is a hypothesis
of Sotomayor's theorem (L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed.,
Springer (2001), §4.2, Theorem 1). -/
theorem_wanted saddleNode_bifurcation (p : Params) (κ : ℝ → ℝ × ℝ)
    (hκ : κ = (fun k => (k, p.k₂)) ∨ κ = (fun k => (p.k₁, k))) (kstar : ℝ) (hk : 0 < kstar)
    (E : Fin 3 → ℝ) (hE : ∀ i, 0 < E i) (heq : p.fieldAt (κ kstar).1 (κ kstar).2 E = 0)
    (hdet : (p.jacobianAt (κ kstar).1 (κ kstar).2 E).det = 0)
    (htr : (p.jacobianAt (κ kstar).1 (κ kstar).2 E).trace < 0)
    (hsimple : (p.jacobianAt (κ kstar).1 (κ kstar).2 E).charpoly.coeff 1 ≠ 0)
    (v w : Fin 3 → ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hJv : p.jacobianAt (κ kstar).1 (κ kstar).2 E *ᵥ v = 0)
    (hJw : w ᵥ* p.jacobianAt (κ kstar).1 (κ kstar).2 E = 0)
    (hμ : w ⬝ᵥ deriv (fun k => p.fieldAt (κ k).1 (κ k).2 E) kstar ≠ 0)
    (hD2 : w ⬝ᵥ fderiv ℝ (fderiv ℝ (p.fieldAt (κ kstar).1 (κ kstar).2)) E v v ≠ 0) :
    ∃ U ∈ 𝓝 E, ∃ ε > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ k, 0 < σ * (k - kstar) → σ * (k - kstar) < ε →
        ∀ x ∈ U, p.fieldAt (κ k).1 (κ k).2 x ≠ 0) ∧
      (∀ k, 0 < σ * (kstar - k) → σ * (kstar - k) < ε →
        {x | x ∈ U ∧ p.fieldAt (κ k).1 (κ k).2 x = 0}.ncard = 2) ∧
      ∀ V ∈ 𝓝 E, ∃ η > 0, ∀ k, 0 < σ * (kstar - k) → σ * (kstar - k) < η →
        ∀ x ∈ U, p.fieldAt (κ k).1 (κ k).2 x = 0 → x ∈ V

/-- **Hopf bifurcation driven by fear.** In the dual-fear SIP model, vary one fear level, `k₁`
(`κ k = (k, k₂)`) or `k₂` (`κ k = (k₁, k)`), the other parameters being fixed, and let `e(k)` be a
branch of equilibria for fear levels near a critical value `kᴴ > 0`, continuous at `kᴴ`, with
`e(kᴴ)` of positive densities. Write the characteristic polynomial of the Jacobian matrix
`J(e(k))` at fear level `k` as `λ³ + Ψ₁(k) λ² + Ψ₂(k) λ + Ψ₃(k)`. If `Ψ₁(kᴴ) > 0`, `Ψ₃(kᴴ) > 0`,
`Ψ₁(kᴴ) Ψ₂(kᴴ) = Ψ₃(kᴴ)`, and `Ψ₁ Ψ₂ - Ψ₃` has a nonzero derivative at `kᴴ`, then for every
`ε > 0` there are a fear level `k` with `|k - kᴴ| < ε` and a nonconstant periodic solution of the
model at fear level `k`, defined for all times, that stays within `ε` of `e(kᴴ)`.

The source's version: a Hopf bifurcation occurs near the coexistence equilibrium `E₄` as `k₂`
(Theorem 5.3) or `k₁` (Theorem 5.4) crosses a critical value `kᴴ` with `Ψ₁(kᴴ) > 0`,
`Ψ₃(kᴴ) > 0`, `Ψ₁(kᴴ) Ψ₂(kᴴ) = Ψ₃(kᴴ)` and `(Ψ₁ Ψ₂)'(kᴴ) ≠ Ψ₃'(kᴴ)`.

Source: K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, "Dual fear phenomenon in an
eco-epidemiological model with prey aggregation", Eur. Phys. J. Plus 139 (2024) 518,
arXiv:2308.06772, Theorems 5.3 and 5.4; the periodic solutions are those of the Hopf
bifurcation theorem (L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer
(2001), §4.4). -/
theorem_wanted hopf_bifurcation (p : Params) (κ : ℝ → ℝ × ℝ)
    (hκ : κ = (fun k => (k, p.k₂)) ∨ κ = (fun k => (p.k₁, k))) (kH : ℝ) (hk : 0 < kH)
    (e : ℝ → Fin 3 → ℝ) (he : ∀ᶠ k in 𝓝 kH, p.fieldAt (κ k).1 (κ k).2 (e k) = 0)
    (hec : ContinuousAt e kH) (hpos : ∀ i, 0 < e kH i)
    (hΨ₁ : 0 < (p.jacobianAt (κ kH).1 (κ kH).2 (e kH)).charpoly.coeff 2)
    (hΨ₃ : 0 < (p.jacobianAt (κ kH).1 (κ kH).2 (e kH)).charpoly.coeff 0)
    (hΨ : (p.jacobianAt (κ kH).1 (κ kH).2 (e kH)).charpoly.coeff 2 *
        (p.jacobianAt (κ kH).1 (κ kH).2 (e kH)).charpoly.coeff 1 =
      (p.jacobianAt (κ kH).1 (κ kH).2 (e kH)).charpoly.coeff 0)
    (c : ℝ) (hc : c ≠ 0)
    (htrans : HasDerivAt (fun k => (p.jacobianAt (κ k).1 (κ k).2 (e k)).charpoly.coeff 2 *
        (p.jacobianAt (κ k).1 (κ k).2 (e k)).charpoly.coeff 1 -
        (p.jacobianAt (κ k).1 (κ k).2 (e k)).charpoly.coeff 0) c kH) :
    ∀ ε > 0, ∃ k T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |k - kH| < ε ∧ 0 < T ∧
      (∀ t, HasDerivAt γ (p.fieldAt (κ k).1 (κ k).2 (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧
      (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (e kH) < ε

end WantedExt.Biology.Ecology.DualFearSIPWanted
