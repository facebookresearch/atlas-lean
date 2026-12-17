/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomClasses
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMaps

/-!
**Paired source and arbitrary-target-complex naturality of the Hom adjunction.**

Let $F\dashv G$ be additive, $\phi:K'\to K$ a map of integer complexes
in $C$ and $\psi:L\to L'$ a map of integer complexes in $D$. On each
degree-$n$ Hom cochain, precomposition by $F(\phi)$ and postcomposition by
$\psi$ correspond under the termwise adjunction to precomposition by
$\phi$ and postcomposition by $G(\psi)$.

The same paired identity holds for the actual cocycle subgroups and their
native quotients by outgoing differential images. Neither complex is restricted
to single-object support and neither map must be an isomorphism.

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
  (adj : F ⊣ G) {K K' : CochainComplex C ℤ} {L L' : CochainComplex D ℤ}

/-- **Paired Hom cochain naturality in both complexes.**

For $\phi:K'\to K$, $\psi:L\to L'$ and a degree-$n$ cochain
$z:F(K)\to L$, the coefficient $\psi^q\circ z^{p,q}\circ F(\phi^p)$
has adjoint $G(\psi^q)\circ\widehat z^{p,q}\circ\phi^p$.
The statement uses the native degree-zero cochains of both complex maps.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_paired
    (φ : K' ⟶ K) (ψ : L ⟶ L') (n : ℤ)
    (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionHomCochainAddEquiv adj K' L' n
        (((Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map φ)).comp z (zero_add n)).comp
          (Cochain.ofHom ψ) (add_zero n)) =
      ((Cochain.ofHom φ).comp (adjunctionHomCochainAddEquiv adj K L n z) (zero_add n)).comp
        (Cochain.ofHom ((G.mapHomologicalComplex (.up ℤ)).map ψ)) (add_zero n) := by
  letI : G.Additive := adj.right_adjoint_additive
  ext p q hpq
  simp only [adjunctionHomCochainAddEquiv_v, Cochain.comp_zero_cochain_v,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  change adj.homEquiv (K'.X p) (L'.X q) ((F.map (φ.f p) ≫ z.v p q hpq) ≫ ψ.f q) =
    (φ.f p ≫ adj.homEquiv (K.X p) (L.X q) (z.v p q hpq)) ≫ G.map (ψ.f q)
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]

/-- **Paired naturality on the genuine Hom cocycles.**

For the same source and target complex maps, the adjoint of
$\psi\circ z\circ F(\phi)$ equals $G(\psi)\circ\widehat z\circ\phi$
as a native degree-$n$ cocycle. Its underlying cochain is the paired cochain identity.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_paired
    (φ : K' ⟶ K) (ψ : L ⟶ L') (n : ℤ)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionHomCocycleAddEquiv adj K' L' n
        ((z.precomp ((F.mapHomologicalComplex (.up ℤ)).map φ)).postcomp ψ) =
      ((adjunctionHomCocycleAddEquiv adj K L n z).precomp φ).postcomp
        ((G.mapHomologicalComplex (.up ℤ)).map ψ) := by
  letI : G.Additive := adj.right_adjoint_additive
  apply Subtype.ext
  change adjunctionHomCochainAddEquiv adj K' L' n
      (((Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map φ)).comp z.1 (zero_add n)).comp
        (Cochain.ofHom ψ) (add_zero n)) =
    ((Cochain.ofHom φ).comp (adjunctionHomCochainAddEquiv adj K L n z.1) (zero_add n)).comp
      (Cochain.ofHom ((G.mapHomologicalComplex (.up ℤ)).map ψ)) (add_zero n)
  exact adjunctionHomCochainAddEquiv_paired adj φ ψ n z.1

/-- **Paired naturality on the genuine Hom cohomology quotient.**

For $\phi:K'\to K$, $\psi:L\to L'$ and a native degree-$n$ Hom
class $e:F(K)\to L$, the class adjunction intertwines both original
precomposition and postcomposition maps. The target quotient is the actual
Hom cohomology class group for $K'\to G(L')$.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_paired
    (φ : K' ⟶ K) (ψ : L ⟶ L') (n : ℤ)
    (e : CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionHomClassAddEquiv adj K' L' n
        (CohomologyClass.postcompMap ψ
          (CohomologyClass.precompMap ((F.mapHomologicalComplex (.up ℤ)).map φ) e)) =
      CohomologyClass.postcompMap ((G.mapHomologicalComplex (.up ℤ)).map ψ)
        (CohomologyClass.precompMap φ (adjunctionHomClassAddEquiv adj K L n e)) := by
  letI : G.Additive := adj.right_adjoint_additive
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  rw [CohomologyClass.precompMap_mk, CohomologyClass.postcompMap_mk,
    adjunctionHomClassAddEquiv_mk, adjunctionHomClassAddEquiv_mk,
    CohomologyClass.precompMap_mk, CohomologyClass.postcompMap_mk,
    adjunctionHomCocycleAddEquiv_paired]

end CochainComplex.HomComplex
