/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexCocycleTransport

/-!
# Cohomology classes of actual transported Hom-complex representatives

The native additive quotient constructor descends the actual cocycle reader.
Its defining relation is proved using the transported lower-degree boundary
witness. Reverse transport recovers every original class, so equality and
nonvanishing are reflected by the same actual comparison maps.

The results retain degree-zero maps, actual homotopies and graded products of
representatives. No cohomology comparison isomorphism is supplied as input.
The native group and quotient types remain the same throughout.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M K' L' M' K'' L'' : CochainComplex C ℤ}

/-- **The actual cocycle reader descends through the native cohomology quotient.**

**Hypotheses.** Let `C` be preadditive with independent worlds, let
`a : K ≅ K'`, `b : L ≅ L'` be actual cochain isomorphisms, and let `n`
be any integer degree. The result is the additive map of native cohomology
classes whose value on a representative is the class of its actual reader.
The native quotient constructor uses the proved boundary-witness calculation.

Source: derived here. -/
def transport (a : K ≅ K') (b : L ≅ L') (n : ℤ) :
    CohomologyClass K L n →+ CohomologyClass K' L' n :=
  descAddMonoidHom
    ((mkAddMonoidHom (K := K') (L := L') (n := n)).comp
      (Cocycle.transportAddMonoidHom a b n)) (by
    intro z hz
    change mk (Cocycle.transport a b z) = 0
    exact (mk_eq_zero_iff _).mpr (Cocycle.transport_mem_coboundaries a b z hz))

/-- **The descended reader has the original transported cocycle as representative.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` native cocycle `z`.
The reader of its cohomology class is the class of the actual cocycle reader.
This is the characteristic equation of the native quotient descent.

Source: derived here. -/
@[simp]
theorem transport_mk (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cocycle K L n) :
    transport a b n (mk z) = mk (Cocycle.transport a b z) := rfl

/-- **Identity comparison maps retain every native cohomology class.**

**Hypotheses.** Let `C` be preadditive and let `x` be a native degree `n`
cohomology class between arbitrary integer-indexed cochain complexes `K,L`.
The reader through their identity isomorphisms is the original class `x`.

Source: derived here. -/
@[simp]
theorem transport_refl {n : ℤ} (x : CohomologyClass K L n) :
    transport (Iso.refl K) (Iso.refl L) n x = x := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp

/-- **Reverse actual comparisons recover every original cohomology class.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` class `x`.
Transport through the comparisons and their inverses is the original class.
The equality follows from the actual inverse calculation on representatives.

Source: derived here. -/
@[simp]
theorem transport_symm_transport (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (x : CohomologyClass K L n) :
    transport a.symm b.symm n (transport a b n x) = x := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp

/-- **Successive comparison paths agree on the native cohomology quotient.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `a' : K' ≅ K''`, `b : L ≅ L'`, `b' : L' ≅ L''`
and a degree `n` class `x`. Successive readers equal the reader through
the two composed comparison maps, retaining the same representative paths.

Source: derived here. -/
theorem transport_trans (a : K ≅ K') (a' : K' ≅ K'')
    (b : L ≅ L') (b' : L' ≅ L'') {n : ℤ} (x : CohomologyClass K L n) :
    transport a' b' n (transport a b n x) = transport (a ≪≫ a') (b ≪≫ b') n x := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [transport_mk, Cocycle.transport_trans]

/-- **The actual class reader reflects equality.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and any integer degree `n`.
The descended additive reader is injective because its explicit reverse
reader recovers every original class. No comparison-isomorphism outcome is assumed.

Source: derived here. -/
theorem transport_injective (a : K ≅ K') (b : L ≅ L') (n : ℤ) :
    Function.Injective (transport a b n) := by
  intro x y h
  have h' := congrArg (transport a.symm b.symm n) h
  simpa only [transport_symm_transport] using h'

/-- **Equality of actual transported classes is equality of original classes.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and two degree `n` classes `x,y`.
Their readers agree exactly when their original native classes agree.

Source: derived here. -/
theorem transport_eq_iff (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (x y : CohomologyClass K L n) : transport a b n x = transport a b n y ↔ x = y := by
  constructor
  · exact transport_injective a b n
  · intro h
    exact congrArg (transport a b n) h

/-- **Actual comparison maps preserve and reflect a nonzero cohomology class.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` class `x`.
The reader is nonzero exactly when the original native class is nonzero.
The conclusion uses additivity and the actual reverse reader.

Source: derived here. -/
theorem transport_ne_zero_iff (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (x : CohomologyClass K L n) : transport a b n x ≠ 0 ↔ x ≠ 0 := by
  have h : transport a b n x = 0 ↔ x = 0 := by
    simpa only [map_zero] using transport_eq_iff a b x 0
  exact not_congr h

/-- **The descended reader retains the native degree-zero class of a map.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a cochain map `f : K ⟶ L`.
The class reader sends the original zero cocycle of `f` to the zero cocycle
of the native ordinary Hom reader `a.homCongr b f`.

Source: derived here. -/
theorem transport_mk_ofHom (a : K ≅ K') (b : L ≅ L') (f : K ⟶ L) :
    transport a b 0 (mk (Cocycle.ofHom f)) = mk (Cocycle.ofHom (a.homCongr b f)) := by
  rw [transport_mk, Cocycle.transport_ofHom]

/-- **Actual homotopic maps have the same native degree-zero class.**

**Hypotheses.** Let `C` be preadditive, let `f,g : K ⟶ L` be actual cochain
maps and supply an actual homotopy `h : Homotopy f g`.
Their zero cocycles represent the same native cohomology class. The witness
for their difference is the original degree minus one cochain of `h`.

Source: derived here. -/
theorem mk_ofHom_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) :
    mk (Cocycle.ofHom f) = mk (Cocycle.ofHom g) := by
  apply (mk_eq_mk_iff _ _).mpr
  apply (mem_coboundaries_iff (Cocycle.ofHom f - Cocycle.ofHom g) (-1) (by decide)).mpr
  refine ⟨Cochain.ofHomotopy h, ?_⟩
  change δ (-1) 0 (Cochain.ofHomotopy h) = Cochain.ofHom f - Cochain.ofHom g
  exact δ_ofHomotopy h

/-- **Actual homotopy representatives remain equal after the comparison readers.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, maps `f,g : K ⟶ L` and an actual homotopy
between them. The native classes of their ordinary Hom readers agree.
This retains the actual original maps before and after quotient descent.

Source: derived here. -/
theorem transport_mk_ofHom_eq_of_homotopy (a : K ≅ K') (b : L ≅ L')
    {f g : K ⟶ L} (h : Homotopy f g) :
    mk (Cocycle.ofHom (a.homCongr b f)) = mk (Cocycle.ofHom (a.homCongr b g)) := by
  have hc := congrArg (transport a b 0) (mk_ofHom_eq_of_homotopy h)
  simpa only [transport_mk_ofHom] using hc

/-- **The descended reader retains graded products of actual representatives.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, `c : M ≅ M'`, composable cocycles `z,w`
of degrees `n,m` and the original degree equation `n+m=t`.
Reading the class of their native cocycle composite gives the class of the
composite of their actual readers, with the same middle comparison.

Source: derived here. -/
theorem transport_mk_comp (a : K ≅ K') (b : L ≅ L') (c : M ≅ M')
    {n m t : ℤ} (z : Cocycle K L n) (w : Cocycle L M m) (hnm : n + m = t) :
    transport a c t (mk (z.comp w hnm)) =
      mk ((Cocycle.transport a b z).comp (Cocycle.transport b c w) hnm) := by
  rw [transport_mk, Cocycle.transport_comp]

/-- **A boundary perturbation does not change the transported class.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, degree `n` cocycles `z,w`, and an actual
degree `m` cochain `h` with `m+1=n` whose differential is `z-w`.
The original two cocycles, and hence their actual readers, represent the
same native cohomology class.

Source: derived here. -/
theorem transport_mk_eq_of_boundary (a : K ≅ K') (b : L ≅ L')
    {n m : ℤ} (z w : Cocycle K L n) (h : Cochain K L m) (hm : m + 1 = n)
    (hd : δ m n h = (z - w : Cocycle K L n)) :
    transport a b n (mk z) = transport a b n (mk w) := by
  apply congrArg (transport a b n)
  apply (mk_eq_mk_iff z w).mpr
  exact (mem_coboundaries_iff (z - w) m hm).mpr ⟨h, hd⟩

end CochainComplex.HomComplex.CohomologyClass
