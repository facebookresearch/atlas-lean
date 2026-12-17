/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomPairedNaturality

/-!
**The additive Hom adjunction gives the adjunction on integer cochain complexes.**

Let $F\dashv G$ be additive between preadditive categories. The actual
degree-zero cocycle adjunction, combined with the native identification of
degree-zero cocycles and cochain maps, gives an additive bijection
$\operatorname{Hom}(F(K),L)\simeq\operatorname{Hom}(K,G(L))$.
Its source and target naturalities earn a native adjunction of the mapped
cochain-complex functors. The unit and counit are the original ones in every degree.

The construction uses no exactness, boundedness or product-preservation
assumption. Right-adjoint additivity is derived from the original adjunction.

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
  (adj : F ⊣ G)

/-- **Additive Hom adjunction on actual integer cochain maps.**

For integer complexes $K$ and $L$, the native degree-zero Hom cocycle
identification and actual cocycle adjunction give the cochain-map bijection
$\operatorname{Hom}(F(K),L)\simeq\operatorname{Hom}(K,G(L))$.

Source: derived here.
-/
def adjunctionCochainHomAddEquiv (K : CochainComplex C ℤ) (L : CochainComplex D ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    (((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) ≃+
      (K ⟶ ((G.mapHomologicalComplex (.up ℤ)).obj L)) := by
  letI : G.Additive := adj.right_adjoint_additive
  exact (Cocycle.equivHom _ _).trans
    ((adjunctionHomCocycleAddEquiv adj K L 0).trans (Cocycle.equivHom _ _).symm)

/-- **Component of the cochain-map adjunction.**

For $\phi:F(K)\to L$ and integer $p$, the degree-$p$ component of
its adjoint cochain map is the original Hom adjunction of $\phi^p$.

Source: derived here.
-/
theorem adjunctionCochainHomAddEquiv_f (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    (φ : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) (p : ℤ) :
    (adjunctionCochainHomAddEquiv adj K L φ).f p =
      adj.homEquiv (K.X p) (L.X p) (φ.f p) := by
  letI : G.Additive := adj.right_adjoint_additive
  change (adjunctionHomCochainAddEquiv adj K L 0 (Cochain.ofHom φ)).v p p (add_zero p) = _
  rw [adjunctionHomCochainAddEquiv_v, Cochain.ofHom_v]

/-- **Component of the inverse cochain-map adjunction.**

For $\phi:K\to G(L)$ and integer $p$, the inverse adjoint cochain
map has component given by the inverse original Hom adjunction of $\phi^p$.

Source: derived here.
-/
theorem adjunctionCochainHomAddEquiv_symm_f (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)
    (p : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ φ : K ⟶ ((G.mapHomologicalComplex (.up ℤ)).obj L),
      ((adjunctionCochainHomAddEquiv adj K L).symm φ).f p =
        (adj.homEquiv (K.X p) (L.X p)).symm (φ.f p) := by
  letI : G.Additive := adj.right_adjoint_additive
  intro φ
  change ((adjunctionHomCochainAddEquiv adj K L 0).symm (Cochain.ofHom φ)).v p p (add_zero p) = _
  rw [adjunctionHomCochainAddEquiv_symm_v, Cochain.ofHom_v]

/-- **Source-complex naturality of the actual cochain-map adjunction.**

For $\phi:K'\to K$ and $f:F(K)\to L$, the adjoint of
$f\circ F(\phi)$ is the adjoint of $f$ precomposed with $\phi$.
Each component is the original Hom naturality square.

Source: derived here.
-/
theorem adjunctionCochainHomAddEquiv_left
    {K K' : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (φ : K' ⟶ K) (f : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) :
    adjunctionCochainHomAddEquiv adj K' L (((F.mapHomologicalComplex (.up ℤ)).map φ) ≫ f) =
      φ ≫ adjunctionCochainHomAddEquiv adj K L f := by
  letI : G.Additive := adj.right_adjoint_additive
  ext p
  rw [adjunctionCochainHomAddEquiv_f, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, adjunctionCochainHomAddEquiv_f]
  exact adj.homEquiv_naturality_left (φ.f p) (f.f p)

/-- **Target-complex naturality of the actual cochain-map adjunction.**

For $f:F(K)\to L$ and $\psi:L\to L'$, the adjoint of
$\psi\circ f$ is $G(\psi)$ postcomposed with the adjoint of $f$.
The target complex may have unrestricted integer support.

Source: derived here.
-/
theorem adjunctionCochainHomAddEquiv_right
    {K : CochainComplex C ℤ} {L L' : CochainComplex D ℤ}
    (f : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) (ψ : L ⟶ L') :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionCochainHomAddEquiv adj K L' (f ≫ ψ) =
      adjunctionCochainHomAddEquiv adj K L f ≫ ((G.mapHomologicalComplex (.up ℤ)).map ψ) := by
  letI : G.Additive := adj.right_adjoint_additive
  ext p
  rw [adjunctionCochainHomAddEquiv_f, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, adjunctionCochainHomAddEquiv_f]
  exact adj.homEquiv_naturality_right (f.f p) (ψ.f p)

/-- **Inverse source-complex naturality on actual cochain maps.**

For $\phi:K'\to K$ and $f:K\to G(L)$, inverse Hom adjunction
intertwines source precomposition by $\phi$ and by $F(\phi)$.
No source comparison is assumed invertible.

Source: derived here.
-/
theorem adjunctionCochainHomAddEquiv_symm_left
    {K K' : CochainComplex C ℤ} {L : CochainComplex D ℤ} (φ : K' ⟶ K) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ f : K ⟶ ((G.mapHomologicalComplex (.up ℤ)).obj L),
      (adjunctionCochainHomAddEquiv adj K' L).symm (φ ≫ f) =
        ((F.mapHomologicalComplex (.up ℤ)).map φ) ≫ (adjunctionCochainHomAddEquiv adj K L).symm f := by
  letI : G.Additive := adj.right_adjoint_additive
  intro f
  apply (adjunctionCochainHomAddEquiv adj K' L).injective
  rw [AddEquiv.apply_symm_apply, adjunctionCochainHomAddEquiv_left, AddEquiv.apply_symm_apply]

/-- **Constructed adjunction between the mapped integer cochain functors.**

The coefficientwise cochain-map Hom bijection and its two naturalities
earn the native adjunction $F_*\dashv G_*$ on integer cochain complexes.
The original right-adjoint additive structure is derived and applied explicitly.

Source: derived here.
-/
def adjunctionMapCochainComplex :
    letI : G.Additive := adj.right_adjoint_additive
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) := by
  letI : G.Additive := adj.right_adjoint_additive
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun K L => (adjunctionCochainHomAddEquiv adj K L).toEquiv
      homEquiv_naturality_left_symm := fun φ f => adjunctionCochainHomAddEquiv_symm_left adj φ f
      homEquiv_naturality_right := fun f ψ => adjunctionCochainHomAddEquiv_right adj f ψ }

/-- **The cochain-complex adjunction has the original degreewise unit.**

For an integer complex $K$ and degree $p$, the unit component of the
constructed mapped-complex adjunction is the original unit on $K^p$.

Source: derived here.
-/
theorem adjunctionMapCochainComplex_unit_f (K : CochainComplex C ℤ) (p : ℤ) :
    ((adjunctionMapCochainComplex adj).unit.app K).f p = adj.unit.app (K.X p) := by
  letI : G.Additive := adj.right_adjoint_additive
  change (adjunctionCochainHomAddEquiv adj K ((F.mapHomologicalComplex (.up ℤ)).obj K) (𝟙 _)).f p = _
  rw [adjunctionCochainHomAddEquiv_f, HomologicalComplex.id_f]
  simp only [adj.homEquiv_unit, Functor.map_id, Category.comp_id]

/-- **The cochain-complex adjunction has the original degreewise counit.**

For an integer complex $L$ and degree $p$, the counit component of the
constructed mapped-complex adjunction is the original counit on $L^p$.

Source: derived here.
-/
theorem adjunctionMapCochainComplex_counit_f (L : CochainComplex D ℤ) (p : ℤ) :
    ((adjunctionMapCochainComplex adj).counit.app L).f p = adj.counit.app (L.X p) := by
  letI : G.Additive := adj.right_adjoint_additive
  change ((adjunctionCochainHomAddEquiv adj ((G.mapHomologicalComplex (.up ℤ)).obj L) L).symm (𝟙 _)).f p = _
  rw [adjunctionCochainHomAddEquiv_symm_f, HomologicalComplex.id_f]
  simp only [adj.homEquiv_counit, Functor.map_id, Category.id_comp]

end CochainComplex.HomComplex
