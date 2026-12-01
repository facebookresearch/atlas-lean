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

/-! # Noether's theorem for point symmetries of a mechanical Lagrangian -/

open Set

namespace WantedExt.Physics

/-- Take the configuration space `ℝⁿ`, written `Fin n → ℝ`, an open interval `I ⊆ ℝ`, an open set
`U ⊆ ℝⁿ`, and a Lagrangian `L : ℝ → ℝⁿ → ℝⁿ → ℝ` of arguments `(t, x, v)` that is `C²` on
`I × U × ℝⁿ`. Write `∂ᵥL t x v` for the derivative `fderiv ℝ (fun w => L t x w) v` in `v` and
`∂ₓL t x v` for the derivative `fderiv ℝ (fun y => L t y v) x` in `x`. A solution is a `C²` curve
`q` on `I` with values in `U` that satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, as equalities of linear forms,
with `q' = deriv q`. An infinitesimal symmetry with boundary term is a pair `(ξ, F)`, with
`ξ : ℝⁿ → ℝⁿ` of class `C¹` on `U` and `F : ℝ → ℝⁿ → ℝ` of class `C¹` on `I × U`, such that for all
`t ∈ I`, `x ∈ U` and `v`,
`∂ₓL t x v (ξ x) + ∂ᵥL t x v (fderiv ℝ ξ x v) =
  deriv (fun s => F s x) t + fderiv ℝ (fun y => F t y) x v`.
Then for every solution `q`, the function `Q t = ∂ᵥL t (q t) (q' t) (ξ (q t)) - F t (q t)` is
constant on `I`. When `F = 0`, a strict symmetry, the charge is `∂ᵥL t (q t) (q' t) (ξ (q t))`.

Sources: E. Noether, "Invariant variation problems", English translation by M. A. Tavel,
Transport Theory and Statistical Physics 1 (1971), 186–207, arXiv:physics/0503066v3;
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989),
Chapter 4. -/
public theorem_wanted noether_pointSymmetry_charge {n : ℕ}
    (I : Set ℝ) (U : Set (Fin n → ℝ)) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (hU : IsOpen U) (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (I ×ˢ U ×ˢ univ)) (q : ℝ → Fin n → ℝ) (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ t ∈ I, q t ∈ U)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t))
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (hξ : ContDiffOn ℝ 1 ξ U)
    (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (I ×ˢ U))
    (hSymm : ∀ t ∈ I, ∀ x ∈ U, ∀ v : Fin n → ℝ,
      fderiv ℝ (fun y => L t y v) x (ξ x) + fderiv ℝ (fun w => L t x w) v (fderiv ℝ ξ x v) =
        deriv (fun s => F s x) t + fderiv ℝ (fun y => F t y) x v) :
    ∀ s ∈ I, ∀ t ∈ I,
      fderiv ℝ (fun w => L s (q s) w) (deriv q s) (ξ (q s)) - F s (q s) =
        fderiv ℝ (fun w => L t (q t) w) (deriv q t) (ξ (q t)) - F t (q t)

end WantedExt.Physics
