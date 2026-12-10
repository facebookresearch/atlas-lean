/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Bang–bang extremals of control-affine chemo-immunotherapy
-/

@[expose] public section

namespace WantedExt.Biology.BangBangChemoImmunotherapyWanted

open Set MeasureTheory
open scoped Matrix

/-- **Bang–bang extremals of control-affine chemo-immunotherapy models.** For arbitrary
vector fields `f`, `gu`, and `gv` on `Fin n → ℝ`, the state equation is
`ẇ = f(w) + u • gu(w) + v • gv(w)` and the running cost is `ℓ(w) + A u + B v`.
The Hamiltonian `H = ℓ(w) + A u + B v + p ⬝ᵥ (f + u • gu + v • gv)` is affine in each dose, with
switching functions `φu(w, p) = A + p ⬝ᵥ gu(w)` and `φv(w, p) = B + p ⬝ᵥ gv(w)`.

On a finite treatment interval `[0, T]`, assume nonnegative dose bounds, measurable controls
with `u ∈ [0, uMax]` and `v ∈ [0, vMax]` almost everywhere, the control-affine state equation
almost everywhere, and the Hamiltonian minimum condition for the costate `p` almost everywhere.
Then a positive switching function selects dose zero, and a negative one selects the maximal
dose. Each dose is therefore at a boundary wherever its switching function is nonzero,
almost everywhere. If a switching function vanishes, the Hamiltonian is independent of its
dose. A singular arc is an interval on which that switching function vanishes; the minimum
condition does not determine that dose there (every admissible dose attains the same
value). Isolated zeros do not assert singular arcs, and no finiteness of switches is claimed.

The almost-everywhere formulation accounts for measurable controls and the minimum principle;
the minimum condition is assumed, without asserting existence of extremals.

Source: B. S. Kidane, M. S. H. Motayed and S. Wang, *Optimal chemo-immunotherapy scheduling:
A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics*, arXiv:2609.11213 (2026),
Sections 2–3, "Structural contrast: control-affine vs. saturating pharmacodynamics",
https://doi.org/10.48550/arXiv.2609.11213; published in Discrete and Continuous Dynamical
Systems - B 38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072. -/
theorem_wanted controlAffineHamiltonian_bangBang (n : ℕ)
    (f gu gv : (Fin n → ℝ) → (Fin n → ℝ)) (ℓ : (Fin n → ℝ) → ℝ)
    (A B uMax vMax T : ℝ) (w p : ℝ → Fin n → ℝ) (u v : ℝ → ℝ)
    (hT : 0 < T) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax)
    (hu : AEMeasurable u (volume.restrict (Icc 0 T)))
    (hv : AEMeasurable v (volume.restrict (Icc 0 T)))
    (hbounds : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      u t ∈ Icc 0 uMax ∧ v t ∈ Icc 0 vMax)
    (hstate : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt w (f (w t) + u t • gu (w t) + v t • gv (w t)) t)
    (hminimum : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMinOn (fun q : ℝ × ℝ ↦
        ℓ (w t) + A * q.1 + B * q.2 +
          p t ⬝ᵥ (f (w t) + q.1 • gu (w t) + q.2 • gv (w t)))
        (Icc 0 uMax ×ˢ Icc 0 vMax) (u t, v t)) :
    let H := fun (x y : Fin n → ℝ) (a b : ℝ) ↦
      ℓ x + A * a + B * b + y ⬝ᵥ (f x + a • gu x + b • gv x)
    let φu := fun (x y : Fin n → ℝ) ↦ A + y ⬝ᵥ gu x
    let φv := fun (x y : Fin n → ℝ) ↦ B + y ⬝ᵥ gv x
    (∀ (x y : Fin n → ℝ) (a b : ℝ),
      H x y a b = H x y 0 0 + φu x y * a + φv x y * b) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (0 < φu (w t) (p t) → u t = 0) ∧
        (φu (w t) (p t) < 0 → u t = uMax) ∧
        (0 < φv (w t) (p t) → v t = 0) ∧
        (φv (w t) (p t) < 0 → v t = vMax) ∧
        (φu (w t) (p t) ≠ 0 → u t = 0 ∨ u t = uMax) ∧
        (φv (w t) (p t) ≠ 0 → v t = 0 ∨ v t = vMax) ∧
        (φu (w t) (p t) = 0 → ∀ a : ℝ,
          H (w t) (p t) a (v t) = H (w t) (p t) (u t) (v t)) ∧
        (φv (w t) (p t) = 0 → ∀ b : ℝ,
          H (w t) (p t) (u t) b = H (w t) (p t) (u t) (v t))

end WantedExt.Biology.BangBangChemoImmunotherapyWanted
