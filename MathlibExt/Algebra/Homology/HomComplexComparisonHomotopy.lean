/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexClassProducts
public import MathlibExt.Algebra.Homology.HomComplexClassTransport

/-!
# Actual comparison-map homotopies on native graded classes

The already constructed comparison reader is the original source inverse
action followed by the original target forward action. Actual homotopies of
the comparison maps therefore give the same native class reader in every
degree. The inverse comparison homotopy is earned by the two actual inverse
maps, rather than supplied as an outcome.

The same reader retains the constructed graded products and their original
middle comparison. Degree-zero ordinary Hom readers are the corresponding
actual maps before their native classes are formed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M K' L' M' Z : CochainComplex C ℤ}

private def inverseComparisonHomotopy (a a' : K ≅ K')
    (h : Homotopy a.hom a'.hom) : Homotopy a.inv a'.inv := by
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Category.id_comp, Category.comp_id] using
    ((h.compLeft a.inv).compRight a'.inv).symm

namespace CohomologyClass

/-- **The existing comparison reader is the two original actual cochain-map actions.**

**Hypotheses.** Let `C` be preadditive with independent worlds, let
`a : K ≅ K'`, `b : L ≅ L'` be actual cochain isomorphisms and let `x`
be a native degree `n` class from `K` to `L`. The already constructed
comparison reader equals precomposition by `a.inv` followed by postcomposition
by `b.hom`. This retains the same native quotient and actual representative maps.

Source: derived here. -/
theorem transport_eq_actions (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (x : CohomologyClass K L n) :
    transport a b n x = postcomp b.hom n (precomp a.inv n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [transport_mk, precomp_mk, postcomp_mk]
  rfl

/-- **Actual homotopic comparison maps give the same reader in every degree.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a,a' : K ≅ K'`, `b,b' : L ≅ L'`, and supply actual homotopies between
their forward comparison maps. For every native degree `n` class `x`,
the two already constructed comparison readers agree. The needed inverse
source homotopy is constructed from the original comparison maps and their inverses.

Source: derived here. -/
theorem transport_eq_of_comparison_homotopies (a a' : K ≅ K') (b b' : L ≅ L')
    (ha : Homotopy a.hom a'.hom) (hb : Homotopy b.hom b'.hom)
    {n : ℤ} (x : CohomologyClass K L n) : transport a b n x = transport a' b' n x := by
  rw [transport_eq_actions, transport_eq_actions]
  have hsource := precomp_eq_of_homotopy (M := L) (inverseComparisonHomotopy a a' ha) n
  have htarget := postcomp_eq_of_homotopy (K := K') hb n
  rw [hsource, htarget]

/-- **The existing comparison reader retains the constructed native graded product.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, `c : M ≅ M'`, native classes `x : K → L`
and `y : L → M` of degrees `n,m`, and the original equation `n+m=t`.
The reader of the product is the product of the two actual readers with
the same original middle comparison. No product comparison outcome is assumed.

Source: derived here. -/
theorem transport_gradedProduct (a : K ≅ K') (b : L ≅ L') (c : M ≅ M')
    {n m t : ℤ} (hnt : n + m = t) (x : CohomologyClass K L n)
    (y : CohomologyClass L M m) :
    transport a c t (gradedProduct hnt x y) =
      gradedProduct hnt (transport a b n x) (transport b c m y) := by
  refine CohomologyClass.rec ?_ x
  intro z
  refine CohomologyClass.rec ?_ y
  intro w
  simp only [gradedProduct_mk_mk, transport_mk, Cocycle.transport_comp]

/-- **The existing comparison reader retains the original identity class.**

**Hypotheses.** In a preadditive category take an actual cochain isomorphism
`a : K ≅ K'`. The already constructed two-endpoint reader sends the native
degree-zero class of the original source identity to the original target identity
class. The actual inverse and forward comparison maps cancel.

Source: derived here. -/
theorem transport_identityClass (a : K ≅ K') :
    transport a a 0 (mk (Cocycle.ofHom (𝟙 K))) = mk (Cocycle.ofHom (𝟙 K')) := by
  rw [transport_mk_ofHom]
  have h : a.homCongr a (𝟙 K) = 𝟙 K' := by simp [Iso.homCongr]
  rw [h]

/-- **The reader product is unchanged by actual homotopies of its comparison maps.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a,a' : K ≅ K'`, `b,b' : L ≅ L'`, `c,c' : M ≅ M'`, actual homotopies
between all three pairs of forward maps, and native classes `x,y` of degrees
`n,m` with `n+m=t`. The products of the actual readers agree, retaining
the original representatives and degree equation.

Source: derived here. -/
theorem transport_gradedProduct_eq_of_comparison_homotopies
    (a a' : K ≅ K') (b b' : L ≅ L') (c c' : M ≅ M')
    (ha : Homotopy a.hom a'.hom) (hb : Homotopy b.hom b'.hom)
    (hc : Homotopy c.hom c'.hom) {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y : CohomologyClass L M m) :
    gradedProduct hnt (transport a b n x) (transport b c m y) =
      gradedProduct hnt (transport a' b' n x) (transport b' c' m y) := by
  rw [transport_eq_of_comparison_homotopies a a' b b' ha hb,
    transport_eq_of_comparison_homotopies b b' c c' hb hc]

/-- **The original degree-zero ordinary reader has an actual homotopy-invariant class.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a,a' : K ≅ K'`, an actual homotopy of their forward maps, and an actual
cochain map `f : Z ⟶ K`. The native ordinary Hom readers with identity
source comparison give the same degree-zero native class. The original map
`f` is retained; equality of its unquotiented readers is not assumed.

Source: derived here. -/
theorem ordinaryReader_class_eq_of_target_homotopy (a a' : K ≅ K')
    (ha : Homotopy a.hom a'.hom) (f : Z ⟶ K) :
    mk (Cocycle.ofHom ((Iso.refl Z).homCongr a f)) =
      mk (Cocycle.ofHom ((Iso.refl Z).homCongr a' f)) := by
  have h := congrArg (fun g : CohomologyClass Z K 0 →+ CohomologyClass Z K' 0 =>
    g (mk (Cocycle.ofHom f))) (postcomp_eq_of_homotopy (K := Z) ha 0)
  simpa only [postcomp_mk_ofHom, Iso.homCongr, Iso.refl_inv, Category.id_comp] using h

end CohomologyClass

end CochainComplex.HomComplex
