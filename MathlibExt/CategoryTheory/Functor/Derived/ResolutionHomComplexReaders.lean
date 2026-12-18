/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexClassTransport
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomReaderTransport

/-!
# Original right-derived comparisons on graded Hom-complex representatives

When the coefficient category consists of cochain complexes, the existing
original-unit computation maps are actual cochain isomorphisms. Their native
graded representative readers retain the original differentials, products,
cocycles and cohomology classes.

Each comparison is earned from the public right-derivability theorem for the
supplied adapted replacement. The definitions construct no right-derived
functor, resolution-choice isomorphism or replacement object. The coefficient
functor itself is arbitrary; no additivity or exactness premise is added to it.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

universe uA vA uC vC uD vD uB vB

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {B : Type uB} [Category.{vB} B] [Preadditive B]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ CochainComplex B ℤ) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)

/-- **The original computation maps read every graded representative.**

**Hypotheses.** Let `A,C,D,B` have independent object and morphism universes,
with `B` preadditive. Supply a right-derivability structure `Φ`, a coefficient
functor `T` with its native right-derived functor, a localization `L`, and
`h : Φ.Derives T`. Supply actual adapted replacements `u : K ⟶ Φ(X)` and
`v : K' ⟶ Φ(Y)` in `W₂`, and a native degree `n` cochain between their
coefficient models. The original-unit comparison maps earn the cochain
isomorphisms used by the actual graded reader.

Source: derived here. -/
def totalRightDerivedResolutionCochainReader
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cochain (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) :
    Cochain ((T.totalRightDerived L W₂).obj (L.obj K))
      ((T.totalRightDerived L W₂).obj (L.obj K')) n := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact Cochain.transport (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) z

/-- **The reader has the original forward component equation.**

**Hypotheses.** Use the preceding independent-world right-derived data,
actual weak replacements `u,v`, a degree `n` representative `z`, and integers
`p,q` with `p+n=q`. If `d_u,d_v` are the original computation maps, then
`d_u.f p ≫ reader(z).v p q = z.v p q ≫ d_v.f q`.
This equation retains both original maps and the original component of `z`.

Source: derived here. -/
theorem totalRightDerivedResolutionCochainReader_component
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cochain (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n)
    (p q : ℤ) (hpq : p + n = q) :
    (totalRightDerivedResolutionComparison T L W₂ u hu).f p ≫
        (totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv z).v p q hpq =
      z.v p q hpq ≫ (totalRightDerivedResolutionComparison T L W₂ v hv).f q := by
  let du := totalRightDerivedResolutionComparison T L W₂ u hu
  let dv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso du :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso dv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  have hi : du.f p ≫ (asIso du).inv.f p = 𝟙 ((T.obj (Φ.functor.obj X)).X p) :=
    congrArg (fun f : T.obj (Φ.functor.obj X) ⟶ T.obj (Φ.functor.obj X) => f.f p)
      (asIso du).hom_inv_id
  change du.f p ≫ (Cochain.transport (asIso du) (asIso dv) z).v p q hpq = _
  rw [Cochain.transport_v, ← Category.assoc (du.f p) ((asIso du).inv.f p)
    (z.v p q hpq ≫ dv.f q), hi, Category.id_comp]

/-- **The original comparison reader commutes with the native differential.**

**Hypotheses.** Use the preceding right-derived data and actual weak
replacements `u,v`. For a degree `n` native cochain `z` and any integer `m`,
the original comparison reader commutes with `δ n m`, including degrees
outside the differential shape. No additivity of `T` is assumed.

Source: derived here. -/
theorem totalRightDerivedResolutionCochainReader_δ
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cochain (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) (m : ℤ) :
    δ n m (totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv z) =
      totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv (δ n m z) := by
  simp only [totalRightDerivedResolutionCochainReader, Cochain.transport_δ]

/-- **The reader preserves products through the actual middle replacement.**

**Hypotheses.** Use independent-world right-derived data and three actual
weak replacements `u,v,w` of `K,K',K''` into the supplied adapted models
`Φ(X),Φ(Y),Φ(Z)`. Take composable native cochains `z,z'` of degrees `n,m`
with `n+m=t`. The reader of their composite equals the composite of their
readers, retaining the same original computation map for the middle model.

Source: derived here. -/
theorem totalRightDerivedResolutionCochainReader_comp
    (X Y Z : A) {K K' K'' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K'' ⟶ Φ.functor.obj Z) (hw : W₂ w) {n m t : ℤ}
    (z : Cochain (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n)
    (z' : Cochain (T.obj (Φ.functor.obj Y)) (T.obj (Φ.functor.obj Z)) m)
    (hnm : n + m = t) :
    totalRightDerivedResolutionCochainReader Φ T L h X Z u hu w hw (z.comp z' hnm) =
      (totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv z).comp
        (totalRightDerivedResolutionCochainReader Φ T L h Y Z v hv w hw z') hnm := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ w hw) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z w hw
  simpa only [totalRightDerivedResolutionCochainReader] using
    Cochain.transport_comp (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
      (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))
      (asIso (totalRightDerivedResolutionComparison T L W₂ w hw)) z z' hnm

/-- **An actual localized replacement square retains its mapped cochain representative.**

**Hypotheses.** Use the preceding right-derived data and actual weak
replacements `u,v`. Supply a base map `a : K ⟶ K'` and an actual model
map `g : Φ(X) ⟶ Φ(Y)` whose square commutes after `L`. The reader of the
zero cochain of `T.map g` is the zero cochain of `RT.map (L.map a)`.
The actual original maps, rather than a supplied comparison result, enter the equation.

Source: derived here. -/
theorem totalRightDerivedResolutionCochainReader_of_localized_square
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (a : K ⟶ K')
    (g : Φ.functor.obj X ⟶ Φ.functor.obj Y)
    (hs : L.map u ≫ L.map g = L.map a ≫ L.map v) :
    totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv
        (Cochain.ofHom (T.map g)) =
      Cochain.ofHom ((T.totalRightDerived L W₂).map (L.map a)) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  simpa only [totalRightDerivedResolutionCochainReader, Cochain.transport_ofHom] using
    congrArg Cochain.ofHom
      (totalRightDerivedResolutionMap_homCongr_of_localized_square Φ T L h X Y u hu v hv a g hs)

/-- **The original computation maps read actual cocycles in every degree.**

**Hypotheses.** Use the preceding right-derived data, actual weak
replacements `u,v`, and a native degree `n` cocycle between their coefficient
models. The result uses the same original comparison maps and native cocycle
precomposition and postcomposition; no new resolution factory is constructed.

Source: derived here. -/
def totalRightDerivedResolutionCocycleReader
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) :
    Cocycle ((T.totalRightDerived L W₂).obj (L.obj K))
      ((T.totalRightDerived L W₂).obj (L.obj K')) n := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact Cocycle.transport (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) z

/-- **The actual cocycle reader has the original cochain reader as its representative.**

**Hypotheses.** Use the preceding right-derived data, actual weak
replacements `u,v` and a degree `n` cocycle `z`. Its underlying transported
cochain is the exact original graded reader of its original representative.

Source: derived here. -/
@[simp]
theorem totalRightDerivedResolutionCocycleReader_coe
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) :
    (totalRightDerivedResolutionCocycleReader Φ T L h X Y u hu v hv z :
      Cochain ((T.totalRightDerived L W₂).obj (L.obj K))
        ((T.totalRightDerived L W₂).obj (L.obj K')) n) =
    totalRightDerivedResolutionCochainReader Φ T L h X Y u hu v hv
      (z : Cochain (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) := rfl

/-- **The original comparison reader descends to the native cohomology classes.**

**Hypotheses.** Use independent-world right-derived data and actual weak
replacements `u,v`, with any integer degree `n`. The additive class reader
is the native quotient descent of the same cocycle reader through the
already earned original computation isomorphisms. No cohomology outcome is
supplied as input and no additivity or exactness of `T` is added.

Source: derived here. -/
def totalRightDerivedResolutionHomComplexClassReader
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (n : ℤ) :
    CohomologyClass (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n →+
      CohomologyClass ((T.totalRightDerived L W₂).obj (L.obj K))
        ((T.totalRightDerived L W₂).obj (L.obj K')) n := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact CohomologyClass.transport (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) n

/-- **The original class reader retains the same actual cocycle representative.**

**Hypotheses.** Use the preceding right-derived data, actual weak
replacements `u,v` and a degree `n` cocycle `z`. Reading its native class
gives the native class of its actual original-comparison cocycle reader.

Source: derived here. -/
@[simp]
theorem totalRightDerivedResolutionHomComplexClassReader_mk
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv n
        (CohomologyClass.mk z) =
      CohomologyClass.mk (totalRightDerivedResolutionCocycleReader Φ T L h X Y u hu v hv z) := rfl

/-- **The original class reader reflects equality of actual native classes.**

**Hypotheses.** Use the preceding right-derived data, actual weak
replacements `u,v` and any integer degree `n`. The native class reader is
injective by the explicit reverse comparison reader. This reflects equality
of original classes without a comparison-isomorphism premise.

Source: derived here. -/
theorem totalRightDerivedResolutionHomComplexClassReader_injective
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (n : ℤ) :
    Function.Injective (totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv n) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact CohomologyClass.transport_injective
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) n

/-- **A nonzero original class remains nonzero under the original comparison reader.**

**Hypotheses.** Use the preceding right-derived data, actual weak
replacements `u,v` and a native degree `n` class `x` between the coefficient
models. Its reader is nonzero exactly when the original class is nonzero.
The original maps and native groups remain fixed.

Source: derived here. -/
theorem totalRightDerivedResolutionHomComplexClassReader_ne_zero_iff
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) {n : ℤ}
    (x : CohomologyClass (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv n x ≠ 0 ↔ x ≠ 0 := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact CohomologyClass.transport_ne_zero_iff
    (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
    (asIso (totalRightDerivedResolutionComparison T L W₂ v hv)) x

/-- **Actual homotopy representatives have the same original-reader class.**

**Hypotheses.** Use the preceding right-derived data and actual weak
replacements `u,v`. Let `f,g` be actual cochain maps between their coefficient
models and supply an actual homotopy between them. The classes of the actual
original-comparison cocycle readers agree; the native degree minus one
boundary witness is retained.

Source: derived here. -/
theorem totalRightDerivedResolutionHomComplexClassReader_ofHom_homotopy
    (X Y : A) {K K' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    {f g : T.obj (Φ.functor.obj X) ⟶ T.obj (Φ.functor.obj Y)} (hf : Homotopy f g) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv 0
        (CohomologyClass.mk (Cocycle.ofHom f)) =
      totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv 0
        (CohomologyClass.mk (Cocycle.ofHom g)) := by
  apply congrArg (totalRightDerivedResolutionHomComplexClassReader Φ T L h X Y u hu v hv 0)
  exact CohomologyClass.mk_ofHom_eq_of_homotopy hf

/-- **The original cocycle reader retains the actual middle replacement in products.**

**Hypotheses.** Use independent-world right-derived data and three supplied
weak replacements `u,v,w`. Let `z,z'` be composable native cocycles between
their actual coefficient models, of degrees `n,m` with `n+m=t`.
Reading their native product equals the native product of their actual
readers, through the same original middle computation map.

Source: derived here. -/
theorem totalRightDerivedResolutionCocycleReader_comp
    (X Y Z : A) {K K' K'' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K'' ⟶ Φ.functor.obj Z) (hw : W₂ w) {n m t : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n)
    (z' : Cocycle (T.obj (Φ.functor.obj Y)) (T.obj (Φ.functor.obj Z)) m)
    (hnm : n + m = t) :
    totalRightDerivedResolutionCocycleReader Φ T L h X Z u hu w hw (z.comp z' hnm) =
      (totalRightDerivedResolutionCocycleReader Φ T L h X Y u hu v hv z).comp
        (totalRightDerivedResolutionCocycleReader Φ T L h Y Z v hv w hw z') hnm := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ w hw) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z w hw
  simpa only [totalRightDerivedResolutionCocycleReader] using
    Cocycle.transport_comp (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))
      (asIso (totalRightDerivedResolutionComparison T L W₂ v hv))
      (asIso (totalRightDerivedResolutionComparison T L W₂ w hw)) z z' hnm

/-- **Products of actual cocycle representatives keep their original-reader classes.**

**Hypotheses.** Use the preceding independent-world right-derived data,
three actual weak replacements `u,v,w`, composable native cocycles `z,z'`
of degrees `n,m`, and the original degree equation `n+m=t`.
The class reader sends the class of their original product to the class of
the product of their original-comparison readers. No quotient product factory
or cohomology comparison isomorphism is introduced.

Source: derived here. -/
theorem totalRightDerivedResolutionHomComplexClassReader_mk_comp
    (X Y Z : A) {K K' K'' : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K'' ⟶ Φ.functor.obj Z) (hw : W₂ w) {n m t : ℤ}
    (z : Cocycle (T.obj (Φ.functor.obj X)) (T.obj (Φ.functor.obj Y)) n)
    (z' : Cocycle (T.obj (Φ.functor.obj Y)) (T.obj (Φ.functor.obj Z)) m)
    (hnm : n + m = t) :
    totalRightDerivedResolutionHomComplexClassReader Φ T L h X Z u hu w hw t
        (CohomologyClass.mk (z.comp z' hnm)) =
      CohomologyClass.mk
        ((totalRightDerivedResolutionCocycleReader Φ T L h X Y u hu v hv z).comp
          (totalRightDerivedResolutionCocycleReader Φ T L h Y Z v hv w hw z') hnm) := by
  rw [totalRightDerivedResolutionHomComplexClassReader_mk,
    totalRightDerivedResolutionCocycleReader_comp]

end CategoryTheory.Functor
