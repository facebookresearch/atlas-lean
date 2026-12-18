/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Coefficient homology at a one-sided complex endpoint

The native homology-preservation constructors for a zero first or second map
give a comparison at one actual degree of a complex. A zero outgoing differential
needs preservation of its actual incoming cokernel. A zero incoming differential
needs preservation of its actual outgoing kernel. These hypotheses are local;
the functor need not preserve all homology or all short exact sequences.

Source: native `Functor.preservesLeftHomology_of_zero_g`,
`Functor.preservesLeftHomology_of_zero_f`, and `ShortComplex.mapHomologyIso`.
The naturality statements use the native homology maps and coefficient maps.
-/

@[expose] public section

universe vC uC vD uD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {I : Type uI} {c : ComplexShape I}

/-- **Actual upper-endpoint coefficient homology.**
For abelian `C : Type uC`, `Category.{vC} C`, abelian `D : Type uD`,
`Category.{vD} D`, an actual `K : HomologicalComplex C c` on `I : Type uI`,
`i : I`, and additive `F : C ⥤ D`, assume `(K.sc i).g = 0` and preservation of
the native cokernel diagram of `(K.sc i).f`. The canonical comparison is
\[
  H_i(FK)\cong F(H_iK).
\]
Only the actual endpoint homology is asserted to commute with `F`.

Source: the native zero-outgoing-map homology-preservation constructor and
`ShortComplex.mapHomologyIso`. -/
noncomputable def upperEndpointHomologyIso (K : HomologicalComplex C c)
    (F : C ⥤ D) [F.Additive] (i : I) (hg : (K.sc i).g = 0)
    [PreservesColimit (parallelPair (K.sc i).f 0) F] :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) := by
  letI := F.preservesLeftHomology_of_zero_g (K.sc i) hg
  exact (K.sc i).mapHomologyIso F

/-- **Actual lower-endpoint coefficient homology.**
In the same abelian categories, index type `I`, shape `c`, actual complex `K`,
degree `i`, and additive `F : C ⥤ D`, assume `(K.sc i).f = 0` and preservation of
the native kernel diagram of `(K.sc i).g`. Then
\[
  H_i(FK)\cong F(H_iK).
\]
No preservation of the unrelated incoming cokernel is assumed.

Source: the native zero-incoming-map homology-preservation constructor and
`ShortComplex.mapHomologyIso`. -/
noncomputable def lowerEndpointHomologyIso (K : HomologicalComplex C c)
    (F : C ⥤ D) [F.Additive] (i : I) (hf : (K.sc i).f = 0)
    [PreservesLimit (parallelPair (K.sc i).g 0) F] :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) := by
  letI := F.preservesLeftHomology_of_zero_f (K.sc i) hf
  exact (K.sc i).mapHomologyIso F

/-- **Source naturality at two actual upper endpoints.**
For the same abelian categories and shape, actual complexes `K,L`, a morphism
`φ : K ⟶ L`, degree `i`, and additive `F`, assume both outgoing maps in the
native short complexes are zero and `F` preserves their incoming cokernels.
The actual homology square is
\[
  H_i(F\varphi)\,e_L=e_K\,F(H_i\varphi).
\]

Source: native `ShortComplex.mapHomologyIso_hom_naturality`. -/
lemma upperEndpointHomologyIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (i : I) (hK : (K.sc i).g = 0) (hL : (L.sc i).g = 0)
    [PreservesColimit (parallelPair (K.sc i).f 0) F]
    [PreservesColimit (parallelPair (L.sc i).f 0) F] :
    homologyMap ((F.mapHomologicalComplex c).map φ) i ≫
        (upperEndpointHomologyIso L F i hL).hom =
      (upperEndpointHomologyIso K F i hK).hom ≫ F.map (homologyMap φ i) := by
  letI := F.preservesLeftHomology_of_zero_g (K.sc i) hK
  letI := F.preservesLeftHomology_of_zero_g (L.sc i) hL
  exact ShortComplex.mapHomologyIso_hom_naturality
    (F := F) (φ := (shortComplexFunctor C c i).map φ)

/-- **Source naturality at two actual lower endpoints.**
For the same abelian categories and shape, actual complexes `K,L`, morphism
`φ : K ⟶ L`, degree `i`, and additive `F`, assume both incoming maps are zero
and `F` preserves their outgoing kernel diagrams. The comparison square is
\[
  H_i(F\varphi)\,e_L=e_K\,F(H_i\varphi).
\]

Source: native `ShortComplex.mapHomologyIso_hom_naturality`. -/
lemma lowerEndpointHomologyIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (i : I) (hK : (K.sc i).f = 0) (hL : (L.sc i).f = 0)
    [PreservesLimit (parallelPair (K.sc i).g 0) F]
    [PreservesLimit (parallelPair (L.sc i).g 0) F] :
    homologyMap ((F.mapHomologicalComplex c).map φ) i ≫
        (lowerEndpointHomologyIso L F i hL).hom =
      (lowerEndpointHomologyIso K F i hK).hom ≫ F.map (homologyMap φ i) := by
  letI := F.preservesLeftHomology_of_zero_f (K.sc i) hK
  letI := F.preservesLeftHomology_of_zero_f (L.sc i) hL
  exact ShortComplex.mapHomologyIso_hom_naturality
    (F := F) (φ := (shortComplexFunctor C c i).map φ)

/-- **Noninvertible coefficient square at an actual upper endpoint.**
For the same abelian categories, actual complex `K`, degree `i`, additive
`F,G : C ⥤ D`, and arbitrary `τ : F ⟶ G`, assume the actual outgoing differential
is zero and both functors preserve its incoming cokernel. Then
\[
  H_i(\tau_K)\,e_G=e_F\,\tau_{H_iK}.
\]
The complex coefficient map is native `NatTrans.mapHomologicalComplex`.

Source: native `ShortComplex.homologyMap_mapNatTrans` and the native inverse law. -/
lemma upperEndpointHomologyIso_coefficient (K : HomologicalComplex C c)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I)
    (hg : (K.sc i).g = 0)
    [PreservesColimit (parallelPair (K.sc i).f 0) F]
    [PreservesColimit (parallelPair (K.sc i).f 0) G] :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (upperEndpointHomologyIso K G i hg).hom =
      (upperEndpointHomologyIso K F i hg).hom ≫ τ.app (K.homology i) := by
  letI := F.preservesLeftHomology_of_zero_g (K.sc i) hg
  letI := F.preservesRightHomology_of_zero_g (K.sc i) hg
  letI := G.preservesLeftHomology_of_zero_g (K.sc i) hg
  letI := G.preservesRightHomology_of_zero_g (K.sc i) hg
  change ShortComplex.homologyMap ((K.sc i).mapNatTrans τ) ≫
      ((K.sc i).mapHomologyIso G).hom =
    ((K.sc i).mapHomologyIso F).hom ≫ τ.app (K.sc i).homology
  rw [ShortComplex.homologyMap_mapNatTrans (K.sc i) τ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Noninvertible coefficient square at an actual lower endpoint.**
For the same abelian categories, actual complex `K`, degree `i`, additive
`F,G : C ⥤ D`, and arbitrary `τ : F ⟶ G`, assume the actual incoming differential
is zero and both functors preserve its outgoing kernel. Then
\[
  H_i(\tau_K)\,e_G=e_F\,\tau_{H_iK}.
\]

Source: native `ShortComplex.homologyMap_mapNatTrans` with the zero-first-map data. -/
lemma lowerEndpointHomologyIso_coefficient (K : HomologicalComplex C c)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I)
    (hf : (K.sc i).f = 0)
    [PreservesLimit (parallelPair (K.sc i).g 0) F]
    [PreservesLimit (parallelPair (K.sc i).g 0) G] :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (lowerEndpointHomologyIso K G i hf).hom =
      (lowerEndpointHomologyIso K F i hf).hom ≫ τ.app (K.homology i) := by
  letI := F.preservesLeftHomology_of_zero_f (K.sc i) hf
  letI := F.preservesRightHomology_of_zero_f (K.sc i) hf
  letI := G.preservesLeftHomology_of_zero_f (K.sc i) hf
  letI := G.preservesRightHomology_of_zero_f (K.sc i) hf
  change ShortComplex.homologyMap ((K.sc i).mapNatTrans τ) ≫
      ((K.sc i).mapHomologyIso G).hom =
    ((K.sc i).mapHomologyIso F).hom ≫ τ.app (K.sc i).homology
  rw [ShortComplex.homologyMap_mapNatTrans (K.sc i) τ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HomologicalComplex

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **A strict upper cochain bound gives the actual zero outgoing map.**
For abelian `C : Type uC`, `Category.{vC} C`, an actual integer cochain complex
`K`, and native strict term bound `K.IsStrictlyLE n`,
\[
  (K.\mathrm{sc}(n)).g=d_K^{n,n+1}=0.
\]
The bound concerns actual complex terms, not only vanishing cohomology.

Source: native strict support and the positively indexed native next-degree law. -/
lemma sc_g_eq_zero_of_strictlyLE (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyLE n] : (K.sc n).g = 0 := by
  change K.d n ((ComplexShape.up ℤ).next n) = 0
  rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)]
  exact (K.isZero_of_isStrictlyLE n (n + 1) (by omega)).eq_of_tgt _ _

/-- **A strict lower cochain bound gives the actual zero incoming map.**
For the same abelian `C`, actual integer cochain complex `K`, and native strict
term bound `K.IsStrictlyGE n`,
\[
  (K.\mathrm{sc}(n)).f=d_K^{n-1,n}=0.
\]

Source: native strict support and the positively indexed native previous-degree law. -/
lemma sc_f_eq_zero_of_strictlyGE (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyGE n] : (K.sc n).f = 0 := by
  change K.d ((ComplexShape.up ℤ).prev n) n = 0
  rw [(ComplexShape.up ℤ).prev_eq'
    (show (ComplexShape.up ℤ).Rel (n - 1) n from by change n - 1 + 1 = n; omega)]
  exact (K.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _

end CochainComplex
