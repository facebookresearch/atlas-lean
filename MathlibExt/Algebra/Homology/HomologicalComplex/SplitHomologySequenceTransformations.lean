/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceCoefficients

/-!
# Noninvertible coefficient transformations on actual split homology sequences

For a given short complex \(S\) of native complexes, additive coefficients
\(F,G\), and arbitrary \(\tau:F\to G\), apply the native coefficient
complex map and the native homology functor. The resulting morphism
\(H_i(F(S))\to H_i(G(S))\) retains both original arrows of the sequence.

Identity and composition use the original coefficient transformations. For
actual splittings of the three source terms, the existing canonical
homology-sequence comparisons commute with this map and with the original
\(\tau\) on \(H_i(S)\). No invertibility of \(\tau\) is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}

/-- **The actual coefficient map on the original homology sequence.** For
abelian \(C,D\), shape \(c\), short complex \(S\) of complexes, degree
\(i\), additive \(F,G\), and arbitrary \(\tau:F\to G\), apply the
native coefficient map to \(S\) and its native degree-\(i\) homology functor.

Source: derived here. -/
def ordinaryHomologySequenceCoefficientMap (S : ShortComplex (HomologicalComplex C c))
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i ⟶
      ordinaryHomologySequence (S.map (G.mapHomologicalComplex c)) i :=
  ((homologyFunctor D c i).mapShortComplex).map
    (S.mapNatTrans (NatTrans.mapHomologicalComplex τ c))

/-- **Identity coefficients act identically on the actual homology sequence.**
For original \(S\), additive \(F:C\to D\), and degree \(i\) between
abelian categories, the sequence coefficient map induced by \(1_F\) is the identity.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientMap_id
    (S : ShortComplex (HomologicalComplex C c)) (F : C ⥤ D) [F.Additive] (i : I) :
    ordinaryHomologySequenceCoefficientMap S F F (𝟙 F) i =
      𝟙 (ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i) := by
  unfold ordinaryHomologySequenceCoefficientMap
  rw [NatTrans.mapHomologicalComplex_id]
  change ((homologyFunctor D c i).mapShortComplex).map (𝟙 _) = 𝟙 _
  exact Functor.map_id _ _

/-- **The zero coefficient gives the actual zero homology-sequence map.** For
abelian \(C,D\), original \(S,i\), and additive \(F:C\to D\), the native
coefficient transformation \(0:F\to F\) induces the zero full short-complex map.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientMap_zero
    (S : ShortComplex (HomologicalComplex C c)) (F : C ⥤ D) [F.Additive] (i : I) :
    ordinaryHomologySequenceCoefficientMap S F F (0 : F ⟶ F) i = 0 := by
  unfold ordinaryHomologySequenceCoefficientMap
  have h : S.mapNatTrans (NatTrans.mapHomologicalComplex (0 : F ⟶ F) c) = 0 := by
    apply ShortComplex.hom_ext <;> rfl
  rw [h, Functor.map_zero]

/-- **Arbitrary coefficient composition preserves the actual sequence maps.**
For abelian \(C,D\), original \(S,i\), additive \(F,G,L\), and any
\(\tau:F\to G\), \(\sigma:G\to L\), the map of \(\sigma\tau\)
equals the composite of the two original homology-sequence coefficient maps.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientMap_comp
    (S : ShortComplex (HomologicalComplex C c)) (F G L : C ⥤ D)
    [F.Additive] [G.Additive] [L.Additive] (τ : F ⟶ G) (σ : G ⟶ L) (i : I) :
    ordinaryHomologySequenceCoefficientMap S F L (τ ≫ σ) i =
      ordinaryHomologySequenceCoefficientMap S F G τ i ≫
        ordinaryHomologySequenceCoefficientMap S G L σ i := by
  unfold ordinaryHomologySequenceCoefficientMap
  rw [NatTrans.mapHomologicalComplex_comp]
  have h : S.mapNatTrans (NatTrans.mapHomologicalComplex τ c ≫
        NatTrans.mapHomologicalComplex σ c) =
      S.mapNatTrans (NatTrans.mapHomologicalComplex τ c) ≫
        S.mapNatTrans (NatTrans.mapHomologicalComplex σ c) := by
    apply ShortComplex.hom_ext <;> rfl
  rw [h, Functor.map_comp]

private theorem canonical_coefficient_homology_square (K : HomologicalComplex C c)
    (s : Splitting K) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (s.mapHomologyIso G i).hom =
      (s.mapHomologyIso F i).hom ≫ τ.app (K.homology i) := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := s.preservesLeftHomologyOf G i
  letI := s.preservesRightHomologyOf G i
  have h : homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i =
      (s.mapHomologyIso F i).hom ≫ τ.app (K.homology i) ≫ (s.mapHomologyIso G i).inv := by
    exact ShortComplex.homologyMap_mapNatTrans (S := K.sc i) (F := F) (G := G) τ
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Arbitrary coefficient maps preserve the native sequence comparison.**
Let \(S\) have actual term splittings \(s_1,s_2,s_3\) in abelian \(C\),
and let additive \(F,G:C\to D\) have any \(\tau:F\to G\). The actual
homology-sequence coefficient map and \(\tau\) on \(H_i(S)\) commute with
the original canonical sequence isomorphisms.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_naturality
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    ordinaryHomologySequenceCoefficientMap S F G τ i ≫
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ G i).hom =
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom ≫
        (ordinaryHomologySequence S i).mapNatTrans τ := by
  apply ShortComplex.hom_ext
  · exact canonical_coefficient_homology_square S.X₁ s₁ F G τ i
  · exact canonical_coefficient_homology_square S.X₂ s₂ F G τ i
  · exact canonical_coefficient_homology_square S.X₃ s₃ F G τ i

/-- **The inverse native sequence comparisons have the same coefficient square.**
For actual \(S,s_1,s_2,s_3,F,G,\tau,i\), the inverse isomorphisms commute
with the original coefficient map on \(H_i(S)\) and the actual mapped
homology-sequence coefficient map. No inverse of \(\tau\) is assumed.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_inv_naturality
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    (ordinaryHomologySequence S i).mapNatTrans τ ≫
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ G i).inv =
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv ≫
        ordinaryHomologySequenceCoefficientMap S F G τ i := by
  apply (cancel_epi (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom).mp
  rw [← Category.assoc, ← ordinaryHomologySequenceCoefficientIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- **Noninvertible two-step coefficients retain the full sequence comparison.**
For original \(S,s_1,s_2,s_3,i\), additive \(F,G,L\), and any
\(\tau:F\to G\), \(\sigma:G\to L\), both original coefficient maps
composed before the final canonical comparison equal the two-step coefficient
map composed after the first comparison.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_comp_naturality
    (S : ShortComplex (HomologicalComplex C c))
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F G L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
    (τ : F ⟶ G) (σ : G ⟶ L) (i : I) :
    (ordinaryHomologySequenceCoefficientMap S F G τ i ≫
        ordinaryHomologySequenceCoefficientMap S G L σ i) ≫
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ L i).hom =
        (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom ≫
          ((ordinaryHomologySequence S i).mapNatTrans τ ≫
            (ordinaryHomologySequence S i).mapNatTrans σ) := by
  rw [Category.assoc, ordinaryHomologySequenceCoefficientIso_naturality,
    ← Category.assoc, ordinaryHomologySequenceCoefficientIso_naturality, Category.assoc]

end HomologicalComplex
