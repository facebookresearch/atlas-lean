/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The SL(2,ℂ) trace identity and the Mandelstam relations -/

namespace WantedExt.Physics

/-- For `A B : SL(2,ℂ)`, `tr A * tr B = tr (A * B) + tr (A * B⁻¹)`. Consequently the traces
of holonomies of an `SU(2)` or `SL(2,ℂ)` connection around loops through a common point satisfy
`T[α] * T[β] = T[αβ] + T[αβ⁻¹]`, the relation underlying loop variables.

Let `P → Σ` be a principal bundle with structure group `G = SU(2)` or `SL(2,ℂ)` and `ω` a
connection on it. For a piecewise smooth loop `γ` based at `x ∈ Σ`, let `h γ ∈ G` be its
holonomy in the fundamental representation (defined up to conjugation by the choice of a point
in the fibre over `x`), with the convention `h (αβ) = h α * h β` for the composed loop `αβ`,
and set `T[γ] = tr (h γ)`. Then:

1. `tr A * tr B = tr (A * B) + tr (A * B⁻¹)` for `A B : SL(2,ℂ)`.
2. `T[γ]` does not depend on the point chosen in the fibre, `T[γ⁻¹] = T[γ]`, and `T` of the
   constant loop is `2`.
3. `T[α] * T[β] = T[αβ] + T[αβ⁻¹]` for loops `α β` based at `x`.

In Lean, loops are an abstract type `Loop` with composition `comp`, reversal `rev` and constant
loop `triv`, and `h : Loop → SL(2,ℂ)` is the holonomy for a fixed choice of fibre point. The
reversal and constant-loop holonomy laws (`h (rev γ) = (h γ)⁻¹`, `h triv = 1`) are the standard
path-lifting facts; the page states only the composition convention, so they are supplied as
hypotheses. The fundamental representation of `SU(2)` consists of unitary determinant-one
`2 × 2` complex matrices, hence lands in `SL(2,ℂ)`; instantiating `h` with the `SU(2)`
holonomies viewed in `SL(2,ℂ)` gives the `SU(2)` case of (2)-(3).

Sources: C. Rovelli and L. Smolin, "Loop space representation of quantum general relativity",
Nuclear Physics B 331 (1990), 80-152, https://doi.org/10.1016/0550-3213(90)90019-A; S. A. Major,
"A spin network primer", American Journal of Physics 67 (1999), 972-980, arXiv:gr-qc/9905020v2,
Section 2.1 (the spinor identity), https://doi.org/10.1119/1.19175; W. M. Goldman, "Trace
coordinates on Fricke spaces of some simple hyperbolic surfaces", in Handbook of Teichmüller
Theory, Vol. II (EMS, 2009), pp. 611-684, https://doi.org/10.4171/055-1/16, arXiv:0901.1404v1,
Section 2.2, Theorem 2.2.1, Eq. (2.2.5) (part 1), and Eqs. (2.2.1)-(2.2.4) (the trace of the
identity, Cayley-Hamilton and the trace of the inverse), https://arxiv.org/abs/0901.1404v1. -/
public theorem_wanted sl2c_trace_identity_mandelstam :
    (∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      A.val.trace * B.val.trace = (A * B).val.trace + (A * B⁻¹).val.trace) ∧
    ∀ (Loop : Type) (comp : Loop → Loop → Loop) (rev : Loop → Loop) (triv : Loop)
      (h : Loop → Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (∀ α β, h (comp α β) = h α * h β) →
      (∀ γ, h (rev γ) = (h γ)⁻¹) →
      h triv = 1 →
      let T : Loop → ℂ := fun γ => (h γ).val.trace
      (∀ (c : Matrix.SpecialLinearGroup (Fin 2) ℂ) (γ : Loop),
        (c * h γ * c⁻¹).val.trace = T γ) ∧
      (∀ γ, T (rev γ) = T γ) ∧ (T triv = 2) ∧
      ∀ α β, T α * T β = T (comp α β) + T (comp α (rev β))

end WantedExt.Physics
