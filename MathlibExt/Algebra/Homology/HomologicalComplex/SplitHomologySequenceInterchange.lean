/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceTransformations

/-!
# Original sequence maps and noninvertible coefficient interchange

For short complexes \(S,T\) of native complexes, retain an arbitrary original
map \(\phi:S\to T\). Apply the native complex coefficient functor and the
native ordinary homology functor to its three original components.

The canonical term comparisons give the actual sequence comparison square.
An arbitrary coefficient transformation \(\tau:F\to G\) commutes with the
same source map. These are equalities of full morphisms of short complexes,
not only equalities of object values or an assumed comparison square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}
  {S T : ShortComplex (HomologicalComplex C c)}

/-- **The actual source map on the mapped homology sequences.** For abelian
\(C,D\), shape \(c\), original \(\phi:S\to T\), additive \(F:C\to D\),
and degree \(i\), apply the two existing native functors to \(\phi\).
Its components are \(H_i(F(\phi_j))\) on the original mapped sequence terms.

Source: derived here. -/
def ordinaryMappedHomologySequenceMap (φ : S ⟶ T) (F : C ⥤ D) [F.Additive] (i : I) :
    ordinaryHomologySequence (S.map (F.mapHomologicalComplex c)) i ⟶
      ordinaryHomologySequence (T.map (F.mapHomologicalComplex c)) i :=
  ((homologyFunctor D c i).mapShortComplex).map
    (((F.mapHomologicalComplex c).mapShortComplex).map φ)

/-- **The original sequence map preserves the canonical coefficient comparison.**
Let \(S,T\) have actual splittings \(s_j,t_j\) of their three terms, with
arbitrary original \(\phi:S\to T\). For additive \(F:C\to D\), the
actual mapped homology map and \(F(H_i\phi)\) commute with the two canonical
sequence isomorphisms, without compatibility of the chosen reverse maps.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_source_naturality
    (φ : S ⟶ T) (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (t₁ : Splitting T.X₁) (t₂ : Splitting T.X₂) (t₃ : Splitting T.X₃)
    (F : C ⥤ D) [F.Additive] (i : I) :
    ordinaryMappedHomologySequenceMap φ F i ≫
        (ordinaryHomologySequenceCoefficientIso T t₁ t₂ t₃ F i).hom =
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom ≫
        (F.mapShortComplex).map (((homologyFunctor C c i).mapShortComplex).map φ) := by
  apply ShortComplex.hom_ext
  · exact Splitting.mapHomologyIso_naturality s₁ t₁ φ.τ₁ F i
  · exact Splitting.mapHomologyIso_naturality s₂ t₂ φ.τ₂ F i
  · exact Splitting.mapHomologyIso_naturality s₃ t₃ φ.τ₃ F i

/-- **The inverse sequence comparisons have the original source square.**
For actual \(S,T,s_j,t_j,\phi,F,i\) between abelian categories, the native
\(F(H_i\phi)\) and mapped homology-sequence map commute with both inverse
canonical sequence comparisons.

Source: derived here. -/
theorem ordinaryHomologySequenceCoefficientIso_source_inv_naturality
    (φ : S ⟶ T) (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (t₁ : Splitting T.X₁) (t₂ : Splitting T.X₂) (t₃ : Splitting T.X₃)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (F.mapShortComplex).map (((homologyFunctor C c i).mapShortComplex).map φ) ≫
        (ordinaryHomologySequenceCoefficientIso T t₁ t₂ t₃ F i).inv =
      (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).inv ≫
        ordinaryMappedHomologySequenceMap φ F i := by
  apply (cancel_epi (ordinaryHomologySequenceCoefficientIso S s₁ s₂ s₃ F i).hom).mp
  rw [← Category.assoc, ← ordinaryHomologySequenceCoefficientIso_source_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

private theorem homology_source_coefficient_square (K L : HomologicalComplex C c)
    (φ : K ⟶ L) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        homologyMap ((G.mapHomologicalComplex c).map φ) i =
      homologyMap ((F.mapHomologicalComplex c).map φ) i ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app L) i := by
  rw [← homologyMap_comp, ← homologyMap_comp,
    ← NatTrans.mapHomologicalComplex_naturality τ φ]

/-- **Original source maps commute with arbitrary coefficient transformations.**
For abelian \(C,D\), arbitrary shape \(c\), short complexes \(S,T\),
original \(\phi:S\to T\), additive \(F,G\), and any \(\tau:F\to G\),
the two full native short-complex routes from \(H_i(F(S))\) to \(H_i(G(T))\)
are equal. The coefficient transformation need not be invertible.

Source: derived here. -/
theorem ordinaryHomologySequence_source_coefficient_interchange
    (φ : S ⟶ T) (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    ordinaryHomologySequenceCoefficientMap S F G τ i ≫
        ordinaryMappedHomologySequenceMap φ G i =
      ordinaryMappedHomologySequenceMap φ F i ≫
        ordinaryHomologySequenceCoefficientMap T F G τ i := by
  apply ShortComplex.hom_ext
  · exact homology_source_coefficient_square S.X₁ T.X₁ φ.τ₁ F G τ i
  · exact homology_source_coefficient_square S.X₂ T.X₂ φ.τ₂ F G τ i
  · exact homology_source_coefficient_square S.X₃ T.X₃ φ.τ₃ F G τ i

/-- **Two noninvertible coefficient steps retain the original source map.**
For original \(\phi:S\to T\), additive \(F,G,L\), arbitrary
\(\tau:F\to G\), \(\sigma:G\to L\), and degree \(i\), the original
mapped source map commutes with both coefficient steps composed in their given order.

Source: derived here. -/
theorem ordinaryHomologySequence_two_coefficients_source_interchange
    (φ : S ⟶ T) (F G L : C ⥤ D) [F.Additive] [G.Additive] [L.Additive]
    (τ : F ⟶ G) (σ : G ⟶ L) (i : I) :
    (ordinaryHomologySequenceCoefficientMap S F G τ i ≫
        ordinaryHomologySequenceCoefficientMap S G L σ i) ≫
      ordinaryMappedHomologySequenceMap φ L i =
        ordinaryMappedHomologySequenceMap φ F i ≫
          (ordinaryHomologySequenceCoefficientMap T F G τ i ≫
            ordinaryHomologySequenceCoefficientMap T G L σ i) := by
  rw [Category.assoc, ordinaryHomologySequence_source_coefficient_interchange,
    ← Category.assoc, ordinaryHomologySequence_source_coefficient_interchange, Category.assoc]

end HomologicalComplex
