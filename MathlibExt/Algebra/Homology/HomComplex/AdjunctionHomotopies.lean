/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionCochainComplexes

/-!
**Actual homotopies between adjoint cochain maps correspond coefficientwise.**

Let $F\dashv G$ be additive between preadditive categories, $K,L$ integer
complexes and $\phi_1,\phi_2:F(K)\to L$ cochain maps. Native homotopy
coordinates identify a homotopy with a degree-$-1$ Hom cochain $h$ satisfying
$\phi_1-\phi_2=\delta^{-1,0}h$.

The coefficientwise Hom adjunction commutes with the signed differential
and sends degree-zero map cochains to their actual adjoint map cochains.
It therefore preserves and reflects this equation and gives a bijection of
the full homotopy fibres. The construction uses the original native homotopy
coordinates, not a chosen quotient class or desired Hom-equivalence premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **The Hom adjunction on the degree-zero cochain of an actual map.**

For a cochain map $\phi:F(K)\to L$, its native degree-zero Hom
cochain maps to the native degree-zero Hom cochain of the actual adjoint map.
The two coefficient families are the same original Hom adjunction in every degree.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_ofHom
    (φ : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) :
    adjunctionHomCochainAddEquiv adj K L 0 (Cochain.ofHom φ) =
      Cochain.ofHom (adjunctionCochainHomAddEquiv adj K L φ) := by
  letI : G.Additive := adj.right_adjoint_additive
  apply Cochain.ext
  intro p q hpq
  have hq : q = p := by omega
  subst q
  rw [adjunctionHomCochainAddEquiv_v, Cochain.ofHom_v, Cochain.ofHom_v,
    adjunctionCochainHomAddEquiv_f]

/-- **The full native homotopy equation is preserved and reflected.**

For actual cochain maps $\phi_1,\phi_2:F(K)\to L$ and a degree-$-1$
cochain $h$, the original equation
$\phi_1=\delta^{-1,0}h+\phi_2$ holds if and only if it holds for
their adjoint map cochains and the coefficientwise adjoint of $h$.
The original degree-zero differential sign is retained.

Source: derived here.
-/
theorem adjunctionHomotopyEquation_iff
    (φ₁ φ₂ : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L)
    (h : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L (-1)) :
    Cochain.ofHom φ₁ = δ (-1) 0 h + Cochain.ofHom φ₂ ↔
      Cochain.ofHom (adjunctionCochainHomAddEquiv adj K L φ₁) =
        δ (-1) 0 (adjunctionHomCochainAddEquiv adj K L (-1) h) +
          Cochain.ofHom (adjunctionCochainHomAddEquiv adj K L φ₂) := by
  letI : G.Additive := adj.right_adjoint_additive
  constructor
  · intro he
    have ht := congrArg (adjunctionHomCochainAddEquiv adj K L 0) he
    rw [adjunctionHomCochainAddEquiv_ofHom, map_add,
      adjunctionHomCochainAddEquiv_δ, adjunctionHomCochainAddEquiv_ofHom] at ht
    exact ht
  · intro he
    apply (adjunctionHomCochainAddEquiv adj K L 0).injective
    rw [adjunctionHomCochainAddEquiv_ofHom, map_add,
      adjunctionHomCochainAddEquiv_δ, adjunctionHomCochainAddEquiv_ofHom]
    exact he

/-- **Bijection of the actual homotopy fibres for adjoint cochain maps.**

For $\phi_1,\phi_2:F(K)\to L$, native homotopy coordinates and the
coefficientwise signed Hom adjunction give a bijection between their actual
homotopies and those between their actual adjoint maps $K\to G(L)$.
Neither functor is assumed exact and no support condition is imposed.

Source: derived here.
-/
def adjunctionHomotopyEquiv
    (φ₁ φ₂ : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) :
    Homotopy φ₁ φ₂ ≃ Homotopy
      (adjunctionCochainHomAddEquiv adj K L φ₁) (adjunctionCochainHomAddEquiv adj K L φ₂) := by
  letI : G.Additive := adj.right_adjoint_additive
  let E := adjunctionHomCochainAddEquiv adj K L (-1)
  let e :
      {h : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L (-1) //
        Cochain.ofHom φ₁ = δ (-1) 0 h + Cochain.ofHom φ₂} ≃
      {h : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) (-1) //
        Cochain.ofHom (adjunctionCochainHomAddEquiv adj K L φ₁) = δ (-1) 0 h +
          Cochain.ofHom (adjunctionCochainHomAddEquiv adj K L φ₂)} :=
    { toFun := fun h => ⟨E h.1, (adjunctionHomotopyEquation_iff adj K L φ₁ φ₂ h.1).1 h.2⟩
      invFun := fun h => ⟨E.symm h.1, (adjunctionHomotopyEquation_iff adj K L φ₁ φ₂ (E.symm h.1)).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact h.2)⟩
      left_inv := fun h => Subtype.ext (E.symm_apply_apply h.1)
      right_inv := fun h => Subtype.ext (E.apply_symm_apply h.1) }
  exact (Cochain.equivHomotopy φ₁ φ₂).trans
    (e.trans (Cochain.equivHomotopy
      (adjunctionCochainHomAddEquiv adj K L φ₁) (adjunctionCochainHomAddEquiv adj K L φ₂)).symm)

/-- **Original degree-$-1$ cochain coordinate of the homotopy bijection.**

For an actual homotopy $h:\phi_1\simeq\phi_2$, its adjoint homotopy
has native coordinate equal to the coefficientwise Hom adjunction of the
original native coordinate of $h$. This records the full parameter, before quotienting.

Source: derived here.
-/
theorem adjunctionHomotopyEquiv_coordinate
    (φ₁ φ₂ : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) (h : Homotopy φ₁ φ₂) :
    ((Cochain.equivHomotopy
      (adjunctionCochainHomAddEquiv adj K L φ₁) (adjunctionCochainHomAddEquiv adj K L φ₂))
        (adjunctionHomotopyEquiv adj K L φ₁ φ₂ h)).1 =
      adjunctionHomCochainAddEquiv adj K L (-1) ((Cochain.equivHomotopy φ₁ φ₂ h).1) := by
  letI : G.Additive := adj.right_adjoint_additive
  dsimp only [adjunctionHomotopyEquiv, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]

end CochainComplex.HomComplex
