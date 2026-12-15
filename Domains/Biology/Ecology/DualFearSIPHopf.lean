/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DualFearSIP
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.ODE.HopfBifurcationFinThree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Hopf bifurcation of the dual-fear SIP model

In the dual-fear SIP model (`Domains.Biology.Ecology.DualFearSIP`), let one fear level vary and
let `e(k)` be a branch of equilibria with positive densities at a critical fear level `kᴴ > 0`.
If the characteristic polynomial `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃` of the Jacobian matrix along the branch
satisfies `Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₁ Ψ₂ = Ψ₃` at `kᴴ`, and `Ψ₁ Ψ₂ - Ψ₃` has a nonzero derivative
there, the model has nonconstant periodic solutions near `e(kᴴ)` at fear levels arbitrarily
close to `kᴴ` (`hopf_bifurcation`).

`hopf_bifurcation` keeps the full name it had as a wanted statement in the module
`WantedExt.Biology.Ecology.DualFearSIPWanted`.

## Main results

* `hopf_bifurcation`: **Hopf bifurcation driven by fear**.

## Implementation notes

On the open set of fear levels and states with `S > 0` and positive fear denominators
`1 + k₁ P` and `1 + k₂ P`, the vector field is `C¹` jointly in the fear level and the state, with
derivative the source's Jacobian matrix (`Params.hasFDerivAt_fieldAt`), whose entries are `C¹`
there. The Hopf bifurcation theorem on `ℝ³`,
`MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three`, then applies, with
`Ψ₂ > 0` from `Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₁ Ψ₂ = Ψ₃`.

## References

* K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, *Dual fear phenomenon in an
  eco-epidemiological model with prey aggregation*, Eur. Phys. J. Plus 139 (2024) 518,
  <https://doi.org/10.1140/epjp/s13360-024-05324-7>; numbering of arXiv:2308.06772v1 (the version
  read), Theorems 5.3 and 5.4 (pp. 14–16).
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.Ecology.DualFearSIPWanted

open Domains.Biology.Ecology.DualFearSIP Matrix

section Smooth

variable (p : Params) {κ : ℝ → ℝ × ℝ}

-- Near a state with `S > 0`, `max (S, 0)^s = S^s`, jointly in the fear level and the state.
private theorem contDiffAt_max_rpow (s : ℝ) {q : ℝ × (Fin 3 → ℝ)} (hq : 0 < q.2 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => max (q.2 0) 0 ^ s) q := by
  have c0 : ContDiffAt ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => q.2 0) q := by fun_prop
  refine (c0.rpow_const_of_ne (p := s) hq.ne').congr_of_eventuallyEq ?_
  have hc : Continuous fun q : ℝ × (Fin 3 → ℝ) => q.2 0 := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hq)] with y hy
  rw [max_eq_left hy.le]

private theorem contDiffAt_field (hκ : ContDiff ℝ 1 κ) {q : ℝ × (Fin 3 → ℝ)} (hq : 0 < q.2 0)
    (h₁ : 1 + (κ q.1).1 * q.2 2 ≠ 0) (h₂ : 1 + (κ q.1).2 * q.2 2 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => p.fieldAt (κ q.1).1 (κ q.1).2 q.2) q := by
  have cr := contDiffAt_max_rpow p.r hq
  have hK := p.K_pos.ne'
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [Params.fieldAt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cons_val_zero, cons_val_one, cons_val] <;>
    fun_prop (disch := assumption)

private theorem contDiffAt_jacobian (hκ : ContDiff ℝ 1 κ) {q : ℝ × (Fin 3 → ℝ)} (hq : 0 < q.2 0)
    (h₁ : 1 + (κ q.1).1 * q.2 2 ≠ 0) (h₂ : 1 + (κ q.1).2 * q.2 2 ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => p.jacobianAt (κ q.1).1 (κ q.1).2 q.2 i j) q := by
  have cr := contDiffAt_max_rpow p.r hq
  have cr' := contDiffAt_max_rpow (p.r - 1) hq
  have hK := p.K_pos.ne'
  have hK₁ : p.K * (1 + (κ q.1).1 * q.2 2) ≠ 0 := mul_ne_zero hK h₁
  have hs₁ : (1 + (κ q.1).1 * q.2 2) ^ 2 ≠ 0 := pow_ne_zero 2 h₁
  have hs₂ : (1 + (κ q.1).2 * q.2 2) ^ 2 ≠ 0 := pow_ne_zero 2 h₂
  have hK₂ : p.K * (1 + (κ q.1).1 * q.2 2) ^ 2 ≠ 0 := mul_ne_zero hK hs₁
  fin_cases i <;> fin_cases j <;>
    simp only [Params.jacobianAt, of_apply, cons_val', Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, cons_val_zero, cons_val_one, cons_val, cons_val_fin_one] <;>
    fun_prop (disch := assumption)

end Smooth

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

Proof: `MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three`, applied on
the open set of fear levels `k` and states `(S, I, P)` with `S > 0` and both fear denominators
`1 + k₁ P` and `1 + k₂ P` positive, at the fear levels `κ k`; there the field is `C¹` jointly in
`k` and the state, with derivative the Jacobian matrix `J`, whose entries are `C¹` too.
`Ψ₂(kᴴ) > 0` follows from `Ψ₁(kᴴ) > 0`, `Ψ₃(kᴴ) > 0` and `Ψ₁(kᴴ) Ψ₂(kᴴ) = Ψ₃(kᴴ)`.

Source: K. Antwi-Fordjour, S. P. Westmoreland and K. H. Bearden, "Dual fear phenomenon in an
eco-epidemiological model with prey aggregation", Eur. Phys. J. Plus 139 (2024) 518,
arXiv:2308.06772v1, <https://arxiv.org/abs/2308.06772v1>, Theorems 5.3 (conditions (13) and
(14), p. 14) and 5.4 (conditions (19) and (20), p. 16), with the transversality computation of
the proof of Theorem 5.3 (p. 15); the periodic solutions are those of the Hopf bifurcation
theorem, and the proof is derived here. -/
theorem hopf_bifurcation (p : Params) (κ : ℝ → ℝ × ℝ)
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
      (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (e kH) < ε := by
  have hκc : ContDiff ℝ 1 κ := by rcases hκ with rfl | rfl <;> fun_prop
  have hκ₀ : 0 < (κ kH).1 ∧ 0 < (κ kH).2 := by
    rcases hκ with rfl | rfl
    · exact ⟨hk, p.k₂_pos⟩
    · exact ⟨p.k₁_pos, hk⟩
  set U : Set (ℝ × (Fin 3 → ℝ)) :=
    {q | 0 < q.2 0 ∧ 0 < 1 + (κ q.1).1 * q.2 2 ∧ 0 < 1 + (κ q.1).2 * q.2 2} with hUdef
  have hU : IsOpen U := by
    have h0 : Continuous fun q : ℝ × (Fin 3 → ℝ) => q.2 0 := by fun_prop
    have h3 : Continuous fun q : ℝ × (Fin 3 → ℝ) => 1 + (κ q.1).1 * q.2 2 := by fun_prop
    have h4 : Continuous fun q : ℝ × (Fin 3 → ℝ) => 1 + (κ q.1).2 * q.2 2 := by fun_prop
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h3).inter (isOpen_lt continuous_const h4))
  have hU₀ : (kH, e kH) ∈ U := by
    have := hpos 2
    exact ⟨hpos 0, by have := hκ₀.1; positivity, by have := hκ₀.2; positivity⟩
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => p.fieldAt (κ q.1).1 (κ q.1).2 q.2) U :=
    fun q hq => (contDiffAt_field p hκc hq.1 hq.2.1.ne' hq.2.2.ne').contDiffWithinAt
  have hJ : ∀ q ∈ U, HasFDerivAt (p.fieldAt (κ q.1).1 (κ q.1).2)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (p.jacobianAt (κ q.1).1 (κ q.1).2 q.2)))
      q.2 := fun q hq => p.hasFDerivAt_fieldAt hq.1 hq.2.1.ne' hq.2.2.ne'
  have hJc : ∀ i j, ContDiffOn ℝ 1
      (fun q : ℝ × (Fin 3 → ℝ) => p.jacobianAt (κ q.1).1 (κ q.1).2 q.2 i j) U :=
    fun i j q hq => (contDiffAt_jacobian p hκc hq.1 hq.2.1.ne' hq.2.2.ne' i j).contDiffWithinAt
  have h₁ : 0 < (p.jacobianAt (κ kH).1 (κ kH).2 (e kH)).charpoly.coeff 1 :=
    (pos_iff_pos_of_mul_pos (hΨ ▸ hΨ₃)).1 hΨ₁
  intro ε hε
  obtain ⟨k, T, γ, hk', hT, -, hγ, hper, hnc, hdist⟩ :=
    MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three
      (F := fun k x => p.fieldAt (κ k).1 (κ k).2 x)
      (J := fun k x => p.jacobianAt (κ k).1 (κ k).2 x) hU hF hJ hJc hU₀ he hec hΨ₁.ne' h₁ hΨ
      hc htrans ε hε
  exact ⟨k, T, γ, hk', hT, hγ, hper, hnc, hdist⟩

end WantedExt.Biology.Ecology.DualFearSIPWanted
