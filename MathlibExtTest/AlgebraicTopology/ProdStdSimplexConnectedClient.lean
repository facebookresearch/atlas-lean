/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.ProdStdSimplexConnected
import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

/-!
# Client: connectedness of the simplex cylinder

The product `Δ[n] ⊗ Δ[1]` and the standard simplex `Δ[n]` are connected, and the cylinder is
literally the domain of a relative homotopy of maps out of `Δ[n]`.
-/

open CategoryTheory MonoidalCategory Simplicial

namespace ProdStdSimplexConnectedClient

open SSet

example (p q : ℕ) : (Δ[p] ⊗ Δ[q] : SSet.{0}).IsConnected := inferInstance

example (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{0}).IsConnected := inferInstance

example (n : ℕ) : (Δ[n] : SSet.{0}).IsConnected := inferInstance

/-- The origin edge joins `(0, 0)` to an arbitrary vertex of the cylinder. -/
example (n : ℕ) (z : (Δ[n] ⊗ Δ[1] : SSet.{0}) _⦋0⦌) :
    (Δ[n] ⊗ Δ[1] : SSet.{0}).δ 0 (prodStdSimplex.originEdge (prodStdSimplex.objEquiv z 0)) = z ∧
      (Δ[n] ⊗ Δ[1] : SSet.{0}).δ 1 (prodStdSimplex.originEdge (prodStdSimplex.objEquiv z 0)) =
        prodStdSimplex.origin :=
  ⟨prodStdSimplex.δ_zero_originEdge z, prodStdSimplex.δ_one_originEdge _⟩

/-- The domain of a relative homotopy of maps out of `Δ[n]` is connected. -/
example {n : ℕ} {Y : SSet.{0}} {A : (Δ[n] : SSet.{0}).Subcomplex} {B : Y.Subcomplex}
    {φ : (A : SSet) ⟶ (B : SSet)} {f g : RelativeMorphism A B φ}
    (H : RelativeMorphism.Homotopy f g) :
    ∃ h : Δ[n] ⊗ Δ[1] ⟶ Y, h = H.h ∧ (Δ[n] ⊗ Δ[1] : SSet.{0}).IsConnected :=
  ⟨H.h, rfl, inferInstance⟩

end ProdStdSimplexConnectedClient
