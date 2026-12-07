/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Conservation of the energy function of a time-independent Lagrangian -/

open Set Matrix

namespace WantedExt.Physics

/-- Take the configuration space `ℝⁿ`, written `Fin n → ℝ`, an open interval `I ⊆ ℝ`, an open set
`U ⊆ ℝⁿ`, and a Lagrangian `L : ℝ → ℝⁿ → ℝⁿ → ℝ` of arguments `(t, x, v)` that is `C²` on
`I × U × ℝⁿ`. Write `∂ᵥL t x v` for the derivative `fderiv ℝ (fun w => L t x w) v` in `v`,
`∂ₓL t x v` for the derivative `fderiv ℝ (fun y => L t y v) x` in `x`, and `∂ₜL t x v` for
`deriv (fun s => L s x v) t`, and let the energy function be `h t x v = ∂ᵥL t x v v - L t x v`.
A solution is a `C²` curve `q` on `I` with values in `U` that satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, as equalities of linear forms,
with `q' = deriv q`. Then:

1. along every solution, `t ↦ h t (q t) (q' t)` has derivative `-∂ₜL t (q t) (q' t)` at every
   `t ∈ I`;
2. if `∂ₜL = 0` on `I × U × ℝⁿ`, then `h t (q t) (q' t)` is the same for all `t ∈ I`;
3. for a natural Lagrangian `L t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) - V x`, with `G x` a
   symmetric matrix for every `x`, `h t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) + V x`, kinetic plus
   potential energy.

Source: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989,
Chapter 4; E. Noether, "Invariant variation problems", English translation by M. A. Tavel,
Transport Theory and Statistical Physics 1 (1971), 186–207. -/
public theorem_wanted energy_function_derivative {n : ℕ}
    (I : Set ℝ) (U : Set (Fin n → ℝ)) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (hU : IsOpen U) (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (I ×ˢ U ×ˢ univ)) (q : ℝ → Fin n → ℝ) (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ t ∈ I, q t ∈ U)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t)) :
    let h : (ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun L t x v => fderiv ℝ (fun w => L t x w) v v - L t x v
    (∀ t ∈ I, HasDerivAt (fun s => h L s (q s) (deriv q s))
      (-deriv (fun s => L s (q t) (deriv q t)) t) t) ∧
    ((∀ t ∈ I, ∀ x ∈ U, ∀ v, deriv (fun s => L s x v) t = 0) →
      ∀ s ∈ I, ∀ t ∈ I, h L s (q s) (deriv q s) = h L t (q t) (deriv q t)) ∧
    ∀ (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ),
      (∀ x, (G x).IsSymm) →
      ∀ (t : ℝ) (x v : Fin n → ℝ),
        h (fun _ x v => 1 / 2 * (v ⬝ᵥ G x *ᵥ v) - V x) t x v = 1 / 2 * (v ⬝ᵥ G x *ᵥ v) + V x

end WantedExt.Physics
