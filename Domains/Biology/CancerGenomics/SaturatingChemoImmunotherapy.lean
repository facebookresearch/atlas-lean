/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import MathlibExt.Analysis.Calculus.SaturatingArgmin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-regime optimal dosing in chemo-immunotherapy with Michaelis–Menten saturation

Kidane, Motayed and Wang model a tumour treated by chemotherapy and immunotherapy through the
tumour burden `x`, the density `y` of immune effector cells and the tumour-associated antigen `z`,
the state `w = (x, y, z)` (`w 0 = x`, `w 1 = y`, `w 2 = z`). The chemotherapy dose rate
`u ∈ [0, u_max]` and the immunotherapy dose rate `v ∈ [0, v_max]` act through the saturating
(Michaelis–Menten, or `E_max`) maps `u / (1 + u)` and `v / (1 + v)`: the state follows
`ẇ = F(w, u, v)` with (`field`)

`ẋ = ξ x (1 - x / x_∞) - θ x y - α x u / (1 + u)`,
`ẏ = a (1 - b x) y z + γ - δ y - κ y u / (1 + u) + ν y v / (1 + v)`,
`ż = σ x + ψ x u / (1 + u) - μ z`.

The running cost is `L = ℓ(w) + A u + B v` (`runningCost`): a running state cost `ℓ` (in the
source's problem (OC), `ℓ₁ x + ℓ₂ y + ℓ₃ z + C`) plus linear exposure penalties. For a costate
`p = (λ_x, λ_y, λ_z)` the Hamiltonian is `H = L + p ⬝ F` (`hamiltonian`), and the switching
potentials are `Φ_u = -α x λ_x - κ y λ_y + ψ x λ_z` and `Φ_v = ν y λ_y` (`switchingPotentialU`,
`switchingPotentialV`). Then (`hamiltonian_eq`)

`H = ℓ + A u + B v + Φ_u u / (1 + u) + Φ_v v / (1 + v) + p ⬝ F(w, 0, 0)`,

so in each dose `H` is a constant plus a linear term plus a saturating term. For `A > 0` and
`u_max ≥ 0`, `Real.saturatingArgmin` describes its minimizers in `u` on `[0, u_max]`, and likewise
in `v` for `B > 0` and `v_max ≥ 0`.

## Main results

* `hamiltonian_pointwise_minimizers` (a variant of Proposition 1 of the source): let `A, B > 0`
  and `u_max, v_max ≥ 0`. At every state and costate, and whatever the immunotherapy dose, the
  Hamiltonian is minimized over `u ∈ [0, u_max]` exactly at `u* = 0` if `Φ_u ≥ -A`, at
  `u* = -1 + √(-Φ_u / A)` if `-A (1 + u_max)² < Φ_u < -A`, and at `u* = u_max` if
  `Φ_u ≤ -A (1 + u_max)²`, and `u*` is also its only local minimizer there; likewise in `v` with
  `(B, Φ_v, v_max)`, and `(u*, v*)` is the only minimizer over `[0, u_max] × [0, v_max]`. On the
  interior regime `∂H/∂u` vanishes at `u*` and `∂²H/∂u² > 0` on `[0, u_max]`: the strict
  Legendre condition.
* `deriv_hamiltonian_chemo`, `deriv_deriv_hamiltonian_chemo` (and `_immuno`):
  `∂H/∂u = A + Φ_u / (1 + u)²` and `∂²H/∂u² = -2 Φ_u / (1 + u)³` for `u ≠ -1`, and likewise in
  `v` for `v ≠ -1`.
* `continuous_saturatingArgmin_switchingPotentialU`,
  `continuous_saturatingArgmin_switchingPotentialV`: for `A, B > 0` and `u_max, v_max ≥ 0`, along
  continuous state and costate trajectories the minimizing doses depend continuously on time.
* `logKillHamiltonian_eq`, `isMinOn_logKillHamiltonian_iff`: in the control-affine (log-kill)
  model, with exposure terms linear in the doses and the same cost, the Hamiltonian is affine in
  each dose, with slopes the switching functions `A + Φ_u` and `B + Φ_v`, and a pair of doses
  minimizes it over `[0, u_max] × [0, v_max]` exactly when each dose is `0` where its switching
  function is positive and the maximal dose where it is negative. So the minimizing doses lie at
  the bounds (bang-bang) wherever the switching functions do not vanish, and a vanishing
  switching function, as on a singular arc, leaves its dose free.

## References

* B. S. Kidane, M. S. H. Motayed and S. Wang, "Optimal chemo–immunotherapy scheduling: A hybrid
  QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete Contin. Dyn. Syst. Ser. B
  38 (2026), 280–302, Section 2 (model (1)–(3), problem (OC)) and Section 3 (Hamiltonian (4),
  switching potentials, (5)–(8), Proposition 1), <https://doi.org/10.3934/dcdsb.2026072>.
-/

@[expose] public section

open Set

namespace Domains.Biology.CancerGenomics.SaturatingChemoImmunotherapy

-- The source's values of these parameters are positive (its Table 1); the results of this file
-- need no sign condition on them, so none is imposed.
/-- **Parameters of the chemo-immunotherapy model** of Kidane, Motayed and Wang (Section 2.1 and
Table 1): the tumour growth rate `ξ` and carrying capacity `x_∞`, the immune predation rate `θ`,
the maximal chemotherapy kill rate `α`, the antigen-stimulated proliferation rate `a` and inverse
suppression threshold `b`, the effector influx `γ` and death rate `δ`, the chemotherapy toxicity
rate `κ` on effectors, the immunotherapy efficacy rate `ν`, the antigen shedding rate `σ`, the
therapy-induced antigen release rate `ψ` and the antigen clearance rate `μ`. -/
structure Params where
  /-- The intrinsic tumour growth rate `ξ`. -/
  ξ : ℝ
  /-- The tumour carrying capacity `x_∞`. -/
  xInf : ℝ
  /-- The immune predation rate `θ`. -/
  θ : ℝ
  /-- The maximal chemotherapy kill rate `α`. -/
  α : ℝ
  /-- The antigen-stimulated proliferation rate `a`. -/
  a : ℝ
  /-- The inverse threshold `b` of tumour-induced immunosuppression. -/
  b : ℝ
  /-- The effector influx rate `γ`. -/
  γ : ℝ
  /-- The effector death rate `δ`. -/
  δ : ℝ
  /-- The chemotherapy toxicity rate `κ` on effectors. -/
  κ : ℝ
  /-- The immunotherapy efficacy rate `ν`. -/
  ν : ℝ
  /-- The intrinsic antigen shedding rate `σ`. -/
  σ : ℝ
  /-- The therapy-induced antigen release rate `ψ`. -/
  ψ : ℝ
  /-- The antigen clearance rate `μ`. -/
  μ : ℝ

/-- **Vector field of the model** (source, Section 2.1, (1)–(3)): at the state
`w = (x, y, z)` and dose rates `u`, `v`, the right-hand side of `ẇ = F(w, u, v)`,
`F(w, u, v) = (ξ x (1 - x / x_∞) - θ x y - α x u / (1 + u),
a (1 - b x) y z + γ - δ y - κ y u / (1 + u) + ν y v / (1 + v), σ x + ψ x u / (1 + u) - μ z)`,
where, as in Lean, a quotient by `0` is `0` (so for `x_∞ = 0` the logistic factor is `1`). -/
noncomputable def field (P : Params) (w : Fin 3 → ℝ) (u v : ℝ) : Fin 3 → ℝ :=
  ![P.ξ * w 0 * (1 - w 0 / P.xInf) - P.θ * w 0 * w 1 - P.α * w 0 * u / (1 + u),
    P.a * (1 - P.b * w 0) * w 1 * w 2 + P.γ - P.δ * w 1 - P.κ * w 1 * u / (1 + u) +
      P.ν * w 1 * v / (1 + v),
    P.σ * w 0 + P.ψ * w 0 * u / (1 + u) - P.μ * w 2]

/-- **Running cost** `L(w, u, v) = ℓ(w) + A u + B v`: a running state cost `ℓ` plus linear exposure
penalties with weights `A` and `B` (source, Section 2.2, problem (OC), where
`ℓ(w) = ℓ₁ x + ℓ₂ y + ℓ₃ z + C`). -/
def runningCost (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w : Fin 3 → ℝ) (u v : ℝ) : ℝ :=
  ℓ w + A * u + B * v

/-- **Hamiltonian** `H(w, p, u, v) = L(w, u, v) + p ⬝ F(w, u, v)` at the state `w`, the costate
`p = (λ_x, λ_y, λ_z)` and the dose rates `u`, `v`, for the running cost `L` with state cost `ℓ`
and exposure weights `A`, `B` (source, Section 3, (4)). -/
noncomputable def hamiltonian (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w p : Fin 3 → ℝ)
    (u v : ℝ) : ℝ :=
  runningCost ℓ A B w u v + p ⬝ᵥ field P w u v

/-- **Chemotherapy switching potential** `Φ_u = -α x λ_x - κ y λ_y + ψ x λ_z` at the state `w` and
the costate `p` (source, Section 3.1). -/
def switchingPotentialU (P : Params) (w p : Fin 3 → ℝ) : ℝ :=
  -P.α * w 0 * p 0 - P.κ * w 1 * p 1 + P.ψ * w 0 * p 2

/-- **Immunotherapy switching potential** `Φ_v = ν y λ_y` at the state `w` and the costate `p`
(source, Section 3.1). -/
def switchingPotentialV (P : Params) (w p : Fin 3 → ℝ) : ℝ :=
  P.ν * w 1 * p 1

-- The Hamiltonian in the form `ℓ + A u + B v + Φ_u u / (1 + u) + Φ_v v / (1 + v)` plus the
-- dose-free terms `p ⬝ F(w, 0, 0)`.
theorem hamiltonian_eq (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w p : Fin 3 → ℝ)
    (u v : ℝ) :
    hamiltonian P ℓ A B w p u v = ℓ w + A * u + B * v +
      switchingPotentialU P w p * (u / (1 + u)) + switchingPotentialV P w p * (v / (1 + v)) +
        p ⬝ᵥ field P w 0 0 := by
  simp only [hamiltonian, runningCost, field, switchingPotentialU, switchingPotentialV,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

-- In the chemotherapy channel, `H` is a constant plus `A u + Φ_u u / (1 + u)`.
theorem hamiltonian_chemo_eq (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w p : Fin 3 → ℝ)
    (v : ℝ) :
    (hamiltonian P ℓ A B w p · v) = fun u ↦ hamiltonian P ℓ A B w p 0 v +
      (A * u + switchingPotentialU P w p * (u / (1 + u))) := by
  funext u
  rw [hamiltonian_eq, hamiltonian_eq]
  ring

-- In the immunotherapy channel, `H` is a constant plus `B v + Φ_v v / (1 + v)`.
theorem hamiltonian_immuno_eq (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w p : Fin 3 → ℝ)
    (u : ℝ) :
    (hamiltonian P ℓ A B w p u ·) = fun v ↦ hamiltonian P ℓ A B w p u 0 +
      (B * v + switchingPotentialV P w p * (v / (1 + v))) := by
  funext v
  rw [hamiltonian_eq, hamiltonian_eq]
  ring

-- Adding a constant changes neither the minimizers nor the local minimizers.
private theorem isMinOn_const_add_iff {s : Set ℝ} {g : ℝ → ℝ} {c x : ℝ} :
    IsMinOn (fun u ↦ c + g u) s x ↔ IsMinOn g s x := by
  simp only [isMinOn_iff, add_le_add_iff_left]

private theorem isLocalMinOn_const_add_iff {s : Set ℝ} {g : ℝ → ℝ} {c x : ℝ} :
    IsLocalMinOn (fun u ↦ c + g u) s x ↔ IsLocalMinOn g s x := by
  simp only [IsLocalMinOn, IsMinFilter, add_le_add_iff_left]

-- `∂H/∂u = A + Φ_u / (1 + u)²` for `u ≠ -1`.
theorem deriv_hamiltonian_chemo (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (w p : Fin 3 → ℝ) {u : ℝ} (v : ℝ) (hu : 1 + u ≠ 0) :
    deriv (hamiltonian P ℓ A B w p · v) u = A + switchingPotentialU P w p / (1 + u) ^ 2 := by
  rw [hamiltonian_chemo_eq, deriv_const_add, Real.deriv_saturating _ _ hu]

-- `∂²H/∂u² = -2 Φ_u / (1 + u)³` for `u ≠ -1`.
theorem deriv_deriv_hamiltonian_chemo (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (w p : Fin 3 → ℝ) {u : ℝ} (v : ℝ) (hu : 1 + u ≠ 0) :
    deriv (deriv (hamiltonian P ℓ A B w p · v)) u =
      -2 * switchingPotentialU P w p / (1 + u) ^ 3 := by
  rw [hamiltonian_chemo_eq, deriv_const_add', Real.deriv_deriv_saturating _ _ hu]

-- `∂H/∂v = B + Φ_v / (1 + v)²` for `v ≠ -1`.
theorem deriv_hamiltonian_immuno (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (w p : Fin 3 → ℝ) (u : ℝ) {v : ℝ} (hv : 1 + v ≠ 0) :
    deriv (hamiltonian P ℓ A B w p u ·) v = B + switchingPotentialV P w p / (1 + v) ^ 2 := by
  rw [hamiltonian_immuno_eq, deriv_const_add, Real.deriv_saturating _ _ hv]

-- `∂²H/∂v² = -2 Φ_v / (1 + v)³` for `v ≠ -1`.
theorem deriv_deriv_hamiltonian_immuno (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    (w p : Fin 3 → ℝ) (u : ℝ) {v : ℝ} (hv : 1 + v ≠ 0) :
    deriv (deriv (hamiltonian P ℓ A B w p u ·)) v =
      -2 * switchingPotentialV P w p / (1 + v) ^ 3 := by
  rw [hamiltonian_immuno_eq, deriv_const_add', Real.deriv_deriv_saturating _ _ hv]

/-- **Pointwise minimizers of the model Hamiltonian, in iff form** (a variant of Proposition 1 of
the source). Let
`A, B > 0` and `u_max, v_max ≥ 0`, fix a state `w` and a costate `p`, and let `Φ_u`, `Φ_v` be the
switching potentials there. Let `u* = saturatingArgmin A Φ_u u_max`, that is `u* = 0` if
`Φ_u ≥ -A`, `u* = u_max` if `Φ_u ≤ -A (1 + u_max)²`, and `u* = -1 + √(-Φ_u / A)` if
`-A (1 + u_max)² < Φ_u < -A`; let `v* = saturatingArgmin B Φ_v v_max`. Then:
* for every `v`, a dose `u ∈ [0, u_max]` minimizes `H(w, p, ·, v)` on `[0, u_max]` exactly when
  `u = u*`, and is a local minimizer of it on `[0, u_max]` exactly when `u = u*`;
* for every `u`, the same holds for `v ∈ [0, v_max]`, `H(w, p, u, ·)` and `v*`;
* a pair `(u, v) ∈ [0, u_max] × [0, v_max]` minimizes `H(w, p, ·, ·)` on
  `[0, u_max] × [0, v_max]` exactly when `u = u*` and `v = v*`;
* if `-A (1 + u_max)² < Φ_u < -A`, then for every `v`: `0 < u* < u_max`, `∂H/∂u = 0` at `u*`,
  and `∂²H/∂u² > 0` at every `u ∈ [0, u_max]` (the strict Legendre condition);
* if `-B (1 + v_max)² < Φ_v < -B`, then likewise for every `u` in the immunotherapy channel.

Compare `three_regime_pointwise_minimizers`, which states Proposition 1 itself. -/
theorem hamiltonian_pointwise_minimizers (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) {A B uMax vMax : ℝ}
    (hA : 0 < A) (hB : 0 < B) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax) (w p : Fin 3 → ℝ) :
    (∀ v, ∀ u ∈ Icc 0 uMax,
      (IsMinOn (hamiltonian P ℓ A B w p · v) (Icc 0 uMax) u ↔
        u = Real.saturatingArgmin A (switchingPotentialU P w p) uMax) ∧
      (IsLocalMinOn (hamiltonian P ℓ A B w p · v) (Icc 0 uMax) u ↔
        u = Real.saturatingArgmin A (switchingPotentialU P w p) uMax)) ∧
    (∀ u, ∀ v ∈ Icc 0 vMax,
      (IsMinOn (hamiltonian P ℓ A B w p u ·) (Icc 0 vMax) v ↔
        v = Real.saturatingArgmin B (switchingPotentialV P w p) vMax) ∧
      (IsLocalMinOn (hamiltonian P ℓ A B w p u ·) (Icc 0 vMax) v ↔
        v = Real.saturatingArgmin B (switchingPotentialV P w p) vMax)) ∧
    (∀ u ∈ Icc 0 uMax, ∀ v ∈ Icc 0 vMax,
      IsMinOn (fun q : ℝ × ℝ ↦ hamiltonian P ℓ A B w p q.1 q.2) (Icc 0 uMax ×ˢ Icc 0 vMax)
          (u, v) ↔
        u = Real.saturatingArgmin A (switchingPotentialU P w p) uMax ∧
          v = Real.saturatingArgmin B (switchingPotentialV P w p) vMax) ∧
    (-A * (1 + uMax) ^ 2 < switchingPotentialU P w p → switchingPotentialU P w p < -A → ∀ v,
      Real.saturatingArgmin A (switchingPotentialU P w p) uMax ∈ Ioo 0 uMax ∧
      deriv (hamiltonian P ℓ A B w p · v)
        (Real.saturatingArgmin A (switchingPotentialU P w p) uMax) = 0 ∧
      ∀ u ∈ Icc 0 uMax, 0 < deriv (deriv (hamiltonian P ℓ A B w p · v)) u) ∧
    (-B * (1 + vMax) ^ 2 < switchingPotentialV P w p → switchingPotentialV P w p < -B → ∀ u,
      Real.saturatingArgmin B (switchingPotentialV P w p) vMax ∈ Ioo 0 vMax ∧
      deriv (hamiltonian P ℓ A B w p u ·)
        (Real.saturatingArgmin B (switchingPotentialV P w p) vMax) = 0 ∧
      ∀ v ∈ Icc 0 vMax, 0 < deriv (deriv (hamiltonian P ℓ A B w p u ·)) v) := by
  set Φu := switchingPotentialU P w p
  set Φv := switchingPotentialV P w p
  -- the two channels
  have hchemo : ∀ v, ∀ u ∈ Icc 0 uMax,
      (IsMinOn (hamiltonian P ℓ A B w p · v) (Icc 0 uMax) u ↔
        u = Real.saturatingArgmin A Φu uMax) ∧
      (IsLocalMinOn (hamiltonian P ℓ A B w p · v) (Icc 0 uMax) u ↔
        u = Real.saturatingArgmin A Φu uMax) := fun v u hu ↦ by
    rw [hamiltonian_chemo_eq, isMinOn_const_add_iff, isLocalMinOn_const_add_iff]
    exact ⟨Real.isMinOn_saturating_iff hA huMax hu, Real.isLocalMinOn_saturating_iff hA huMax hu⟩
  have himmuno : ∀ u, ∀ v ∈ Icc 0 vMax,
      (IsMinOn (hamiltonian P ℓ A B w p u ·) (Icc 0 vMax) v ↔
        v = Real.saturatingArgmin B Φv vMax) ∧
      (IsLocalMinOn (hamiltonian P ℓ A B w p u ·) (Icc 0 vMax) v ↔
        v = Real.saturatingArgmin B Φv vMax) := fun u v hv ↦ by
    rw [hamiltonian_immuno_eq, isMinOn_const_add_iff, isLocalMinOn_const_add_iff]
    exact ⟨Real.isMinOn_saturating_iff hB hvMax hv, Real.isLocalMinOn_saturating_iff hB hvMax hv⟩
  refine ⟨hchemo, himmuno, fun u hu v hv ↦ ?_, fun h₁ h₂ v ↦ ?_, fun h₁ h₂ u ↦ ?_⟩
  · -- the Hamiltonian separates, so a pair minimizes it iff each dose minimizes its channel
    rw [← (hchemo v u hu).1, ← (himmuno u v hv).1]
    simp only [isMinOn_iff, mem_prod, Prod.forall]
    refine ⟨fun h ↦ ⟨fun u' hu' ↦ h u' v ⟨hu', hv⟩, fun v' hv' ↦ h u v' ⟨hu, hv'⟩⟩,
      fun ⟨h₁, h₂⟩ u' v' huv' ↦ ?_⟩
    have e₁ := h₁ u' huv'.1
    have e₂ := h₂ v' huv'.2
    simp only [hamiltonian_eq] at e₁ e₂ ⊢
    linarith
  · obtain ⟨-, hmem, hderiv, -⟩ := Real.saturatingArgmin_interior hA huMax h₁ h₂
    refine ⟨hmem, ?_, fun u hu ↦ ?_⟩
    · rw [hamiltonian_chemo_eq, deriv_const_add]
      exact hderiv
    · rw [deriv_deriv_hamiltonian_chemo P ℓ A B w p v (by linarith [hu.1])]
      exact div_pos (by linarith) (pow_pos (by linarith [hu.1]) 3)
  · obtain ⟨-, hmem, hderiv, -⟩ := Real.saturatingArgmin_interior hB hvMax h₁ h₂
    refine ⟨hmem, ?_, fun v hv ↦ ?_⟩
    · rw [hamiltonian_immuno_eq, deriv_const_add]
      exact hderiv
    · rw [deriv_deriv_hamiltonian_immuno P ℓ A B w p u (by linarith [hv.1])]
      exact div_pos (by linarith) (pow_pos (by linarith [hv.1]) 3)

-- For `A > 0` and `u_max ≥ 0`, along continuous state and costate trajectories `w`, `p`, the
-- minimizing chemotherapy dose `t ↦ u*(t)` is continuous.
theorem continuous_saturatingArgmin_switchingPotentialU (P : Params) {A uMax : ℝ} (hA : 0 < A)
    (huMax : 0 ≤ uMax) {w p : ℝ → Fin 3 → ℝ} (hw : Continuous w) (hp : Continuous p) :
    Continuous fun t ↦ Real.saturatingArgmin A (switchingPotentialU P (w t) (p t)) uMax :=
  (Real.continuous_saturatingArgmin hA huMax).comp (by unfold switchingPotentialU; fun_prop)

-- For `B > 0` and `v_max ≥ 0`, along continuous state and costate trajectories `w`, `p`, the
-- minimizing immunotherapy dose `t ↦ v*(t)` is continuous.
theorem continuous_saturatingArgmin_switchingPotentialV (P : Params) {B vMax : ℝ} (hB : 0 < B)
    (hvMax : 0 ≤ vMax) {w p : ℝ → Fin 3 → ℝ} (hw : Continuous w) (hp : Continuous p) :
    Continuous fun t ↦ Real.saturatingArgmin B (switchingPotentialV P (w t) (p t)) vMax :=
  (Real.continuous_saturatingArgmin hB hvMax).comp (by unfold switchingPotentialV; fun_prop)

/-- **Vector field of the control-affine (log-kill) model**: the system of `field` with the
saturating maps `u / (1 + u)` and `v / (1 + v)` replaced by the doses `u` and `v`, so that the
exposure terms are linear in the doses (the log-kill hypothesis),
`F(w, u, v) = (ξ x (1 - x / x_∞) - θ x y - α x u, a (1 - b x) y z + γ - δ y - κ y u + ν y v,
σ x + ψ x u - μ z)`, with a quotient by `0` read as `0`. The source obtains its model from such a
control-affine one by replacing the linear exposure terms with the saturating maps
(Section 2.1). -/
noncomputable def logKillField (P : Params) (w : Fin 3 → ℝ) (u v : ℝ) : Fin 3 → ℝ :=
  ![P.ξ * w 0 * (1 - w 0 / P.xInf) - P.θ * w 0 * w 1 - P.α * w 0 * u,
    P.a * (1 - P.b * w 0) * w 1 * w 2 + P.γ - P.δ * w 1 - P.κ * w 1 * u + P.ν * w 1 * v,
    P.σ * w 0 + P.ψ * w 0 * u - P.μ * w 2]

/-- **Hamiltonian of the control-affine (log-kill) model** with the same running cost:
`H(w, p, u, v) = L(w, u, v) + p ⬝ F(w, u, v)` for the vector field `logKillField`. -/
noncomputable def logKillHamiltonian (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w p : Fin 3 → ℝ)
    (u v : ℝ) : ℝ :=
  runningCost ℓ A B w u v + p ⬝ᵥ logKillField P w u v

-- In the log-kill model the Hamiltonian is affine in each dose, with slopes the switching
-- functions `A + Φ_u` and `B + Φ_v`.
theorem logKillHamiltonian_eq (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ) (w p : Fin 3 → ℝ)
    (u v : ℝ) :
    logKillHamiltonian P ℓ A B w p u v = logKillHamiltonian P ℓ A B w p 0 0 +
      (A + switchingPotentialU P w p) * u + (B + switchingPotentialV P w p) * v := by
  simp only [logKillHamiltonian, runningCost, logKillField, switchingPotentialU,
    switchingPotentialV, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

-- The sign rule of the log-kill model: a pair of doses in `[0, u_max] × [0, v_max]` minimizes
-- its Hamiltonian exactly when each dose is `0` where its switching function is positive and the
-- maximal dose where it is negative; a vanishing switching function leaves that dose free.
theorem isMinOn_logKillHamiltonian_iff (P : Params) (ℓ : (Fin 3 → ℝ) → ℝ) (A B : ℝ)
    {uMax vMax : ℝ} (w p : Fin 3 → ℝ) {u v : ℝ} (hu : u ∈ Icc 0 uMax) (hv : v ∈ Icc 0 vMax) :
    IsMinOn (fun q : ℝ × ℝ ↦ logKillHamiltonian P ℓ A B w p q.1 q.2)
        (Icc 0 uMax ×ˢ Icc 0 vMax) (u, v) ↔
      ((0 < A + switchingPotentialU P w p → u = 0) ∧
        (A + switchingPotentialU P w p < 0 → u = uMax)) ∧
      ((0 < B + switchingPotentialV P w p → v = 0) ∧
        (B + switchingPotentialV P w p < 0 → v = vMax)) := by
  rw [← Real.isMinOn_const_mul_Icc_iff hu, ← Real.isMinOn_const_mul_Icc_iff hv]
  simp only [isMinOn_iff, mem_prod, Prod.forall]
  refine ⟨fun h ↦ ⟨fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩, fun ⟨h₁, h₂⟩ u' v' huv' ↦ ?_⟩
  · have e := h u' v ⟨hu', hv⟩
    rw [logKillHamiltonian_eq, logKillHamiltonian_eq P ℓ A B w p u' v] at e
    linarith
  · have e := h u v' ⟨hu, hv'⟩
    rw [logKillHamiltonian_eq, logKillHamiltonian_eq P ℓ A B w p u v'] at e
    linarith
  · have e₁ := h₁ u' huv'.1
    have e₂ := h₂ v' huv'.2
    rw [logKillHamiltonian_eq, logKillHamiltonian_eq P ℓ A B w p u' v']
    linarith

end Domains.Biology.CancerGenomics.SaturatingChemoImmunotherapy
