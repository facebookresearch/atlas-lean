/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantTotal
public import MathlibExt.Algebra.Homology.TotalComplexMap

/-!
# Finite first-quadrant totalization under a coefficient functor

Let C and D be preadditive categories with finite coproducts, and let
F : C ⥤ D be additive and preserve finite coproducts. For a bicomplex K
with chain shape ComplexShape.down ℕ in both directions, total degree n
is the finite antidiagonal p+q=n. The canonical comparison
σₙ : F((Tot K)ₙ) ≅ (Tot(FK))ₙ carries each mapped coprojection to the
corresponding coprojection of FK. Here FK applies F in both directions.

The comparisons commute with both signed contributions to the native
chain-total differential and with maps of bicomplexes. They form an
isomorphism F(Tot K) ≅ Tot(FK) of chain complexes, naturally in K.
Only finite coproduct preservation is used; category object and morphism
universes remain independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe v₁ u₁ v₂ u₂

namespace HomologicalComplex₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteCoproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasFiniteCoproducts D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteCoproducts F]

/-- Let C,D be preadditive categories with finite coproducts and F : C ⥤ D
be additive and preserve finite coproducts. For a bicomplex K with chain
shape down ℕ in both directions and n∈ℕ, the finite-antidiagonal comparison
σₙ identifies F((Tot K)ₙ) with (Tot(FK))ₙ. It is induced by mapping the
coprojections of the bidegrees p+q=n. -/
noncomputable abbrev firstQuadrantMapTotalXIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (n : ℕ) :
    F.obj ((K.total (ComplexShape.down ℕ)).X n) ≅
      ((mapBicomplex F K).total (ComplexShape.down ℕ)).X n :=
  mapTotalXIso F (ComplexShape.down ℕ) K n

/-- Let C,D have finite coproducts and be preadditive, and let F : C ⥤ D
be additive and preserve finite coproducts. For a down-ℕ bicomplex K and
p,q,n∈ℕ with p+q=n, the forward degree comparison σₙ satisfies
F(ι_(p,q)) ≫ σₙ.hom = ι_(p,q) in the total of FK. The two coprojections
refer to the same bidegree and the same equality of total degrees. -/
@[reassoc (attr := simp)]
theorem map_ιTotal_comp_firstQuadrantMapTotalXIso_hom
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p q n : ℕ) (h : p + q = n) :
    F.map (K.ιTotal (ComplexShape.down ℕ) p q n h) ≫
        (firstQuadrantMapTotalXIso F K n).hom =
      (mapBicomplex F K).ιTotal (ComplexShape.down ℕ) p q n h :=
  map_ιTotal_comp_mapTotalXIso_hom F (ComplexShape.down ℕ) K p q n h

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a down-ℕ bicomplex K and p+q=n,
the inverse degree comparison satisfies ι_(p,q) ≫ σₙ.inv = F(ι_(p,q)).
Thus it returns each coprojection of the total of FK to the mapped
coprojection of the same original antidiagonal summand. -/
@[reassoc (attr := simp)]
theorem mapped_ιTotal_comp_firstQuadrantMapTotalXIso_inv
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p q n : ℕ) (h : p + q = n) :
    (mapBicomplex F K).ιTotal (ComplexShape.down ℕ) p q n h ≫
        (firstQuadrantMapTotalXIso F K n).inv =
      F.map (K.ιTotal (ComplexShape.down ℕ) p q n h) :=
  mapped_ιTotal_comp_mapTotalXIso_inv F (ComplexShape.down ℕ) K p q n h

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a down-ℕ bicomplex K and arbitrary
p,q,n∈ℕ, write ι⁰_(p,q;n) for the total coprojection when p+q=n and zero
otherwise. The comparison satisfies F(ι⁰_(p,q;n)) ≫ σₙ.hom = ι⁰_(p,q;n)
in FK, so the formula also holds off the antidiagonal. -/
@[reassoc (attr := simp)]
theorem map_ιTotalOrZero_comp_firstQuadrantMapTotalXIso_hom
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p q n : ℕ) :
    F.map (K.ιTotalOrZero (ComplexShape.down ℕ) p q n) ≫
        (firstQuadrantMapTotalXIso F K n).hom =
      (mapBicomplex F K).ιTotalOrZero (ComplexShape.down ℕ) p q n :=
  map_ιTotalOrZero_comp_mapTotalXIso_hom F (ComplexShape.down ℕ) K p q n

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a down-ℕ bicomplex K, let d₁(p,q;n)
be its native signed horizontal contribution K_(p,q) → (Tot K)ₙ.
For every p,q,n∈ℕ, F(d₁(p,q;n)) ≫ σₙ.hom = d₁^(FK)(p,q;n).
Both contributions use the same chain-total shape and sign convention. -/
@[reassoc (attr := simp)]
theorem map_d₁_comp_firstQuadrantMapTotalXIso_hom
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p q n : ℕ) :
    F.map (K.d₁ (ComplexShape.down ℕ) p q n) ≫
        (firstQuadrantMapTotalXIso F K n).hom =
      (mapBicomplex F K).d₁ (ComplexShape.down ℕ) p q n :=
  map_d₁_comp_mapTotalXIso_hom F (ComplexShape.down ℕ) K p q n

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a down-ℕ bicomplex K, let d₂(p,q;n)
be its native signed vertical contribution K_(p,q) → (Tot K)ₙ.
For every p,q,n∈ℕ, F(d₂(p,q;n)) ≫ σₙ.hom = d₂^(FK)(p,q;n).
The native chain-total signs are retained on both sides. -/
@[reassoc (attr := simp)]
theorem map_d₂_comp_firstQuadrantMapTotalXIso_hom
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (p q n : ℕ) :
    F.map (K.d₂ (ComplexShape.down ℕ) p q n) ≫
        (firstQuadrantMapTotalXIso F K n).hom =
      (mapBicomplex F K).d₂ (ComplexShape.down ℕ) p q n :=
  map_d₂_comp_mapTotalXIso_hom F (ComplexShape.down ℕ) K p q n

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a bicomplex K with both shapes down ℕ,
the degree comparisons σᵢ,σⱼ intertwine the total differentials:
σᵢ.hom ≫ d_(i,j)^(Tot(FK)) = F(d_(i,j)^(Tot K)) ≫ σⱼ.hom.
This holds for all i,j∈ℕ, including pairs outside the chain relation. -/
theorem firstQuadrantMapTotalXIso_hom_d
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (i j : ℕ) :
    (firstQuadrantMapTotalXIso F K i).hom ≫
        ((mapBicomplex F K).total (ComplexShape.down ℕ)).d i j =
      F.map ((K.total (ComplexShape.down ℕ)).d i j) ≫
        (firstQuadrantMapTotalXIso F K j).hom :=
  mapTotalXIso_hom_d F (ComplexShape.down ℕ) K i j

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a bicomplex K with both shapes down ℕ,
the degree comparisons assemble into the chain isomorphism
F(Tot K) ≅ Tot(FK). In degree n its hom is σₙ.hom and its inverse is
σₙ.inv; these are also the generated hom_f and inv_f coordinate equations.
The differential uses the original native signed chain-total convention. -/
@[simps! hom_f inv_f]
noncomputable abbrev firstQuadrantMapTotalIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (K.total (ComplexShape.down ℕ)) ≅
      (mapBicomplex F K).total (ComplexShape.down ℕ) :=
  mapTotalIso F (ComplexShape.down ℕ) K

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. For a map f : K → L of bicomplexes whose
two shapes are down ℕ, the chain comparison σ is natural:
F(Tot(f)) ≫ σ_L.hom = σ_K.hom ≫ Tot(F(f)). Here F(f) maps both
bicomplex directions and Tot(f) is the original native total map. -/
theorem firstQuadrantMapTotalIso_hom_naturality
    {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (f : K ⟶ L) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (HomologicalComplex₂.total.map f (ComplexShape.down ℕ)) ≫
        (firstQuadrantMapTotalIso F L).hom =
      (firstQuadrantMapTotalIso F K).hom ≫
        HomologicalComplex₂.total.map ((mapBicomplexFunctor F).map f)
          (ComplexShape.down ℕ) :=
  mapTotalIso_hom_naturality F (ComplexShape.down ℕ) f

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. This functor sends a bicomplex K with
both shapes down ℕ to F(Tot K), applying F degreewise after totalization.
A bicomplex map f is sent to F(Tot(f)); both the differential and the
morphism are the native chain-complex functor maps. -/
abbrev firstQuadrantMapAfterTotalFunctor :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤
      HomologicalComplex D (ComplexShape.down ℕ) :=
  mapAfterTotalFunctor F (ComplexShape.down ℕ)

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. This functor sends a bicomplex K with
both shapes down ℕ to Tot(FK), where FK applies F in both directions.
A map f is sent to Tot(F(f)), using the original finite-antidiagonal total
and its native signed chain differential. -/
abbrev firstQuadrantTotalAfterMapFunctor :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤
      HomologicalComplex D (ComplexShape.down ℕ) :=
  totalAfterMapFunctor F (ComplexShape.down ℕ)

/-- Let C,D be preadditive with finite coproducts and F : C ⥤ D additive
and finite-coproduct preserving. The chain comparisons σ_K form a natural
isomorphism from K ↦ F(Tot K) to K ↦ Tot(FK) on down-ℕ bicomplexes.
Its component at K is firstQuadrantMapTotalIso F K; in degree n the
component maps are σₙ.hom and σₙ.inv on the same finite antidiagonal. -/
noncomputable abbrev firstQuadrantMapTotalNatIso :
    firstQuadrantMapAfterTotalFunctor F ≅ firstQuadrantTotalAfterMapFunctor F :=
  mapTotalNatIso F (ComplexShape.down ℕ)

end HomologicalComplex₂

end

end
