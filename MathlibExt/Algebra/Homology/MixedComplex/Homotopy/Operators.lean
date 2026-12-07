/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction

/-!
# The mixed operator under earned homology equivalences

The ordinary homology isomorphism of a mixed homotopy equivalence commutes
with the degree-one operator induced by B. Both directions use the original
mixed maps, and the operator is the existing cycles-to-homology construction.

Only homology in the two displayed degrees is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace MixedComplex.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {M N : MixedComplex C}

/-- The earned forward ordinary homology isomorphisms preserve the induced B operator. -/
theorem homologyOperator_hom (e : MixedComplex.HomotopyEquiv M N) (n : ℕ)
    [M.underlying.HasHomology n] [N.underlying.HasHomology n]
    [M.underlying.HasHomology (n + 1)] [N.underlying.HasHomology (n + 1)] :
    (e.toHomologyIso n).hom ≫ N.homologyB n =
      M.homologyB n ≫ (e.toHomologyIso (n + 1)).hom := by
  rw [toHomologyIso_hom, toHomologyIso_hom]
  exact MixedComplex.homologyB_naturality e.hom n

/-- The stored inverse mixed map preserves the same actual operator. -/
theorem homologyOperator_inv (e : MixedComplex.HomotopyEquiv M N) (n : ℕ)
    [M.underlying.HasHomology n] [N.underlying.HasHomology n]
    [M.underlying.HasHomology (n + 1)] [N.underlying.HasHomology (n + 1)] :
    (e.toHomologyIso n).inv ≫ M.homologyB n =
      N.homologyB n ≫ (e.toHomologyIso (n + 1)).inv := by
  rw [toHomologyIso_inv, toHomologyIso_inv]
  exact MixedComplex.homologyB_naturality e.inv n

end MixedComplex.HomotopyEquiv
