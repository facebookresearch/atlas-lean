/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Authors: @toskua, Avocado
module
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import MathlibExt.Algebra.Homology.HomComplex.CocycleBoundary
public import Mathlib.CategoryTheory.Linear.Basic
public import MathlibExt.Algebra.Homology.HomComplex.Map
public import MathlibExt.Algebra.Homology.ShortComplex.CycleClassProjection

/-!
# Hom-complex classes, shifts and triangle representatives

In an abelian category, applying Hom(Z, -) to an integer cochain complex
identifies it with the Hom complex from the degree-zero complex Z[0].
The comparison is natural in the target complex. Its homology classes are
represented by cocycles, compatibly with postcomposition, shifts and the
boundary maps of triangles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object and K an integer cochain complex. Write F_Z=Hom_C(Z,−)
and H_Z(K)=HomComplex(Z[0],K). The cochain-complex isomorphism e_K : F_Z(K) ≅ H_Z(K)
is `Hom.isoOfComponents` with degree-n component
`(Cochain.fromSingleEquiv (zero_add n)).symm.toAddCommGrpIso`.
Thus its component sends f : Z → K^n to `Cochain.fromSingleMk f (zero_add n)`;
the differential compatibility is the native `δ_fromSingleMk` identity. -/
def mappedComplexIsoHomSingle (Z : C) (K : CochainComplex C ℤ) :
    ((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj K ≅
      CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := Z) (K := K) (p := 0) (q := n) (n := n) (zero_add n)).symm.toAddCommGrpIso)
    (fun i j hij => ?_)
  ext f
  exact CochainComplex.HomComplex.Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)

/-- Let C be abelian, Z an object, K an integer cochain complex and n ∈ ℤ. The degree-n component of
F_Z(K) ≅ HomComplex(Z[0],K) sends f : Z → K^n to the degree-n homogeneous cochain determined by
f at source degree zero, namely fromSingleMk f. -/
@[simp] theorem mappedComplexIsoHomSingle_hom_apply (Z : C)
    (K : CochainComplex C ℤ) (n : ℤ) (f : Z ⟶ K.X n) :
    @DFunLike.coe
      ((Z ⟶ K.X n) →+ CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor C 0).obj Z) K n)
      (Z ⟶ K.X n)
      (fun _ => CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor C 0).obj Z) K n)
      AddMonoidHom.instFunLike
      (ConcreteCategory.hom ((mappedComplexIsoHomSingle Z K).hom.f n)) f =
      CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n) := rfl

/-- Let C be abelian, Z an object and g : K → L a cochain map. If e_K : F_Z(K) ≅ HomComplex(Z[0],K)
and e_L are the canonical comparisons, then F_Z(g) ≫ e_L.hom = e_K.hom ≫
HomComplex.map(𝟙 Z[0],g). -/
theorem mappedComplexIsoHomSingle_naturality (Z : C)
    {K L : CochainComplex C ℤ} (g : K ⟶ L) :
    ((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).map g ≫
        (mappedComplexIsoHomSingle Z L).hom =
      (mappedComplexIsoHomSingle Z K).hom ≫
        CochainComplex.HomComplex.map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) g := by
  ext n f
  change CochainComplex.HomComplex.Cochain.fromSingleMk (f ≫ g.f n) (zero_add n) =
    ((CochainComplex.HomComplex.Cochain.ofHom (𝟙 ((CochainComplex.singleFunctor C 0).obj Z))).comp
      (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n)) (zero_add n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n)
  rw [CochainComplex.HomComplex.Cochain.id_comp]
  exact CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp f (zero_add n) g

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K L : CochainComplex C ℤ) (q : ℤ)

/-- Let C be abelian, K,L integer cochain complexes and q ∈ ℤ. For
`h = leftHomologyData K L q`, the additive cocycle-class map is the composite
`h.π ≫ h.homologyIso.inv`. On a cocycle z it has value `h.homologyIso.inv (h.π z)`.
Equivalently, it is `CohomologyClass.mk z` transported by `(homologyAddEquiv K L q).symm`
to the native homology object. -/
def cocycleClassMap : AddCommGrpCat.of (Cocycle K L q) ⟶ (HomComplex K L).homology q :=
  (leftHomologyData K L q).π ≫ (leftHomologyData K L q).homologyIso.inv

/-- Let C be abelian, K,L integer cochain complexes, q ∈ ℤ and z a degree-q Hom-complex cocycle. The
additive equivalence homologyAddEquiv sends cocycleClassMap(z) to CohomologyClass.mk(z),
the class of z modulo homogeneous coboundaries. -/
theorem homologyAddEquiv_cocycleClassMap (z : Cocycle K L q) :
    homologyAddEquiv K L q (cocycleClassMap K L q z) = CohomologyClass.mk z := by
  have h : cocycleClassMap K L q ≫ (leftHomologyData K L q).homologyIso.hom =
      (leftHomologyData K L q).π := by
    dsimp only [cocycleClassMap]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [homologyAddEquiv, Iso.addCommGroupIsoToAddEquiv,
    AddCommGrpCat.comp_apply] using! (ConcreteCategory.congr_hom h z)

/-- Let C be abelian, K,L integer cochain complexes and q ∈ ℤ. The map from degree-q cocycles to
H^q(HomComplex(K,L)) is the composite of the lift to cycles of the forgetful map z ↦ z.val and
the canonical homology projection π_q. The cocycle equation δz=0 supplies this lift. -/
theorem cocycleClassMap_eq :
    cocycleClassMap K L q =
      ((HomComplex K L).sc q).liftCycles
        (AddCommGrpCat.ofHom (Cocycle.toCochainAddMonoidHom K L q))
        (by ext z; exact z.δ_eq_zero _) ≫ (HomComplex K L).homologyπ q := by
  let S : ShortComplex AddCommGrpCat.{v} := (HomComplex K L).sc q
  let h : S.LeftHomologyData := leftHomologyData K L q
  dsimp only [cocycleClassMap]
  rw [h.π_comp_homologyIso_inv]
  have hh : S.liftCycles h.i h.wi = h.cyclesIso.inv := by
    apply (cancel_mono S.iCycles).1
    rw [ShortComplex.liftCycles_i, h.cyclesIso_inv_comp_iCycles]
  rw [← hh]
  rfl

end CochainComplex.HomComplex

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, K,L integer cochain complexes and q ∈ ℤ. There is an additive equivalence
H^q(HomComplex(K,L)) ≅ Hom_{K(C)}([K],[L][q]), where K(C) is the homotopy category of integer
cochain complexes. It sends the class of a cocycle to the quotient class of the corresponding
cochain map K → L[q], followed by the quotient shift comparison. -/
def homologyShiftedHomEquiv (K L : CochainComplex C ℤ) (q : ℤ) :
    (HomComplex K L).homology q ≃+
      ((HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
        ((HomotopyCategory.quotient C (.up ℤ)).obj L)⟦q⟧) :=
  (homologyAddEquiv K L q).trans
    ((CohomologyClass.homAddEquiv (K := K) (L := L) (n := q)).trans
      (Linear.homCongr ℤ (Iso.refl ((HomotopyCategory.quotient C (.up ℤ)).obj K))
        (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso q).app L)).toAddEquiv)

/-- Let C be abelian, K,L integer cochain complexes, q ∈ ℤ and z a degree-q cocycle from K to L. The
shifted-Hom equivalence sends cocycleClassMap(z) to z.shiftedHom : [K] → [L][q] in the
homotopy category: the quotient homotopy class of the cochain map represented by z. -/
theorem homologyShiftedHomEquiv_cocycleClassMap
    (K L : CochainComplex C ℤ) (q : ℤ) (z : Cocycle K L q) :
    homologyShiftedHomEquiv K L q (cocycleClassMap K L q z) = z.shiftedHom := by
  rw [homologyShiftedHomEquiv, AddEquiv.trans_apply, homologyAddEquiv_cocycleClassMap]
  change (𝟙 _ ≫ (CohomologyClass.homAddEquiv (K := K) (L := L) (n := q)
      (CohomologyClass.mk z))) ≫
      (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso q).app L).hom = z.shiftedHom
  rw [Category.id_comp]
  rfl

end CochainComplex.HomComplex

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, g : K → L a cochain map and q ∈ ℤ. For a degree-q cocycle z from
Z[0] to K, the homology map induced by HomComplex.map(𝟙 Z[0],g) sends [z] to the canonical
class of z postcomposed with g. -/
theorem cocycleClassMap_postcomp (Z : C) {K L : CochainComplex C ℤ}
    (g : K ⟶ L) (q : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj Z) K q) :
    HomologicalComplex.homologyMap (map (𝟙 ((singleFunctor C 0).obj Z)) g) q
      (cocycleClassMap _ K q z) =
        cocycleClassMap _ L q (z.postcomp g) := by
  let A := HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K
  let B := HomComplex ((CochainComplex.singleFunctor C 0).obj Z) L
  let f := map (𝟙 ((singleFunctor C 0).obj Z)) g
  let t : AddCommGrpCat.of (Cocycle ((singleFunctor C 0).obj Z) K q) ⟶
      AddCommGrpCat.of (Cocycle ((singleFunctor C 0).obj Z) L q) :=
    AddCommGrpCat.ofHom {
      toFun := fun z => z.postcomp g
      map_zero' := by apply Cocycle.ext; simp
      map_add' := fun z z' => by apply Cocycle.ext; simp }
  have h : cocycleClassMap _ K q ≫ HomologicalComplex.homologyMap f q =
      t ≫ cocycleClassMap _ L q := by
    rw [cocycleClassMap_eq, cocycleClassMap_eq]
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality]
    rw [← Category.assoc]
    dsimp only [HomologicalComplex.cyclesMap]
    rw [ShortComplex.liftCycles_comp_cyclesMap]
    have hc : (B.sc q).liftCycles
        (AddCommGrpCat.ofHom (Cocycle.toCochainAddMonoidHom ((singleFunctor C 0).obj Z) K q) ≫
          ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (.up ℤ) q).map f).τ₂)
        (by
          ext z
          change δ q _ (((Cochain.ofHom (𝟙 _)).comp z.val (zero_add q)).comp
            (Cochain.ofHom g) (add_zero q)) = 0
          rw [Cochain.id_comp]
          exact (z.postcomp g).δ_eq_zero _) =
      t ≫
        (B.sc q).liftCycles
          (AddCommGrpCat.ofHom (Cocycle.toCochainAddMonoidHom ((singleFunctor C 0).obj Z) L q))
          (by ext z; exact z.δ_eq_zero _) := by
      apply (cancel_mono (B.iCycles q)).1
      change _ ≫ (B.sc q).iCycles = _ ≫ _ ≫ (B.sc q).iCycles
      simp only [ShortComplex.liftCycles_i]
      ext z
      change ((Cochain.ofHom (𝟙 _)).comp z.val (zero_add q)).comp
        (Cochain.ofHom g) (add_zero q) = (z.postcomp g).val
      rw [Cochain.id_comp]
      rfl
    exact congrArg (fun a => a ≫ B.homologyπ q) hc
  simpa only [t, AddCommGrpCat.comp_apply] using! (ConcreteCategory.congr_hom h z)

/-- Let C be abelian, K,L integer cochain complexes and q ∈ ℤ. The canonical class map from degree-q
cocycles to H^q(HomComplex(K,L)) is surjective: every homology class is represented by a cocycle
z. -/
theorem cocycleClassMap_surjective (K L : CochainComplex C ℤ) (q : ℤ) :
    Function.Surjective (cocycleClassMap K L q) := by
  intro x
  obtain ⟨z, hz⟩ := (homologyAddEquiv K L q x).mk_surjective
  refine ⟨z, ?_⟩
  apply (homologyAddEquiv K L q).injective
  rw [homologyAddEquiv_cocycleClassMap]
  exact hz

/-- Let C be abelian, Z an object, g : K → L a cochain map, q ∈ ℤ and x ∈ H^q(HomComplex(Z[0],K)).
Under the shifted-Hom equivalences, the image of x by H^q(HomComplex.map(𝟙 Z[0],g)) is the
shifted homotopy morphism representing x followed by [g][q] : [K][q] → [L][q]. -/
theorem homologyShiftedHomEquiv_postcomp (Z : C) {K L : CochainComplex C ℤ}
    (g : K ⟶ L) (q : ℤ)
    (x : (HomComplex ((singleFunctor C 0).obj Z) K).homology q) :
    homologyShiftedHomEquiv ((singleFunctor C 0).obj Z) L q
      (HomologicalComplex.homologyMap
        (map (𝟙 ((singleFunctor C 0).obj Z)) g) q x) =
      homologyShiftedHomEquiv ((singleFunctor C 0).obj Z) K q x ≫
        ((HomotopyCategory.quotient C (.up ℤ)).map g)⟦q⟧' := by
  obtain ⟨z, rfl⟩ := cocycleClassMap_surjective ((singleFunctor C 0).obj Z) K q x
  rw [cocycleClassMap_postcomp, homologyShiftedHomEquiv_cocycleClassMap,
    homologyShiftedHomEquiv_cocycleClassMap]
  simpa only [Cocycle.shiftedHom] using
    Cocycle.mappedShiftedHom_postcomp (HomotopyCategory.quotient C (.up ℤ)) z g

end CochainComplex.HomComplex

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, K an integer cochain complex and a ∈ ℤ.
Write e_K : F_Z(K) ≅ HomComplex(Z[0],K) for `mappedComplexIsoHomSingle`, and let
σ_{a,K} : F_Z(K[a]) ≅ F_Z(K)[a] be the mapped-Coyoneda shift isomorphism.
The target-shift comparison is the composite
`shiftFunctor.mapIso e_K.symm ≪≫ σ_{a,K}.symm ≪≫ e_{K[a]}`,
from HomComplex(Z[0],K)[a] to HomComplex(Z[0],K[a]). -/
def homSingleShiftIso (Z : C) (K : CochainComplex C ℤ) (a : ℤ) :
    (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧ ≅
      CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧) :=
  (shiftFunctor (CochainComplex AddCommGrpCat.{v} ℤ) a).mapIso
    (mappedComplexIsoHomSingle Z K).symm ≪≫
    (((preadditiveCoyoneda.obj (Opposite.op Z)).mapHomologicalComplex
      (.up ℤ)).commShiftIso a).symm.app K ≪≫
      mappedComplexIsoHomSingle Z (K⟦a⟧)

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. For f : Z → K^{q+a},
the degree-q component of h_{a,K} sends the homogeneous cochain from Z[0] to K of degree q+a
determined by f to the degree-q cochain from Z[0] to K[a] determined by that same f. -/
theorem homSingleShiftIso_hom_fromSingle (Z : C) (K : CochainComplex C ℤ)
    (a q : ℤ) (f : Z ⟶ K.X (q + a)) :
    (homSingleShiftIso Z K a).hom.f q
      (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add (q + a))) =
      CochainComplex.HomComplex.Cochain.fromSingleMk (K := K⟦a⟧)
        (p := 0) (q := q) (n := q) f (zero_add q) := by
  dsimp [homSingleShiftIso, mappedComplexIsoHomSingle, AddEquiv.toAddCommGrpIso]
  change (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := Z) (K := K⟦a⟧) (p := 0) (q := q) (n := q) (zero_add q)).symm
    ((CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := Z) (K := K) (p := 0) (q := q + a) (n := q + a) (zero_add (q + a)))
        (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add (q + a)))) = _
  rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  rfl

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. The map u from degree-q
cocycles of HomComplex(Z[0],K[a]) to HomComplex(Z[0],K)[a]^q first forgets the cocycle condition
and then applies the inverse degree-q component of h_{a,K}. -/
def homSingleShiftCycleInclusion (Z : C) (K : CochainComplex C ℤ) (a q : ℤ) :
    AddCommGrpCat.of
      (CochainComplex.HomComplex.Cocycle
        ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧) q) ⟶
      ((CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧).X q :=
  AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom _ _ q) ≫
    (homSingleShiftIso Z K a).inv.f q

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. The transported
inclusion u = homSingleShiftCycleInclusion satisfies u ≫ d_{HomComplex(Z[0],K)[a],q,q+1} = 0, so
its values lie in the cycles of the shifted Hom complex. -/
theorem homSingleShiftCycleInclusion_cycle (Z : C) (K : CochainComplex C ℤ) (a q : ℤ) :
    homSingleShiftCycleInclusion Z K a q ≫
      ((CochainComplex.HomComplex
        ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧).d q (q + 1) = 0 := by
  let A : CochainComplex AddCommGrpCat.{v} ℤ :=
    CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧)
  let B : CochainComplex AddCommGrpCat.{v} ℤ :=
    (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧
  let c : AddCommGrpCat.of
      (CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧) q) ⟶
      A.X q := AddCommGrpCat.ofHom
        (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom _ _ q)
  let g : A ⟶ B := (homSingleShiftIso Z K a).inv
  have hz : c ≫ A.d q (q + 1) = 0 := by
    ext z
    exact z.δ_eq_zero _
  have hg : g.f q ≫ B.d q (q + 1) = A.d q (q + 1) ≫ g.f (q + 1) :=
    g.comm q (q + 1)
  dsimp only [homSingleShiftCycleInclusion]
  change (c ≫ g.f q) ≫ B.d q (q + 1) = 0
  rw [Category.assoc, hg, ← Category.assoc, hz, zero_comp]

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. Write h :
HomComplex(Z[0],K)[a] ≅ HomComplex(Z[0],K[a]) and u for the transported cocycle inclusion. The
canonical cycle-class map into H^q(HomComplex(Z[0],K[a])) followed by H^q(h.inv) equals
liftCycles(u) followed by the homology projection of HomComplex(Z[0],K)[a]. -/
theorem homSingleShiftCycleClassMap (Z : C) (K : CochainComplex C ℤ) (a q : ℤ) :
    CochainComplex.HomComplex.cocycleClassMap _ (K⟦a⟧) q ≫
      HomologicalComplex.homologyMap (homSingleShiftIso Z K a).inv q =
    (((CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧).sc q).liftCycles
      (homSingleShiftCycleInclusion Z K a q)
      (by
        change homSingleShiftCycleInclusion Z K a q ≫
          ((CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧).d
            q ((ComplexShape.up ℤ).next q) = 0
        have hn : (ComplexShape.up ℤ).next q = q + 1 :=
          ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
        rw [hn]
        exact homSingleShiftCycleInclusion_cycle Z K a q) ≫
        ((CochainComplex.HomComplex
          ((CochainComplex.singleFunctor C 0).obj Z) K)⟦a⟧).homologyπ q := by
  rw [CochainComplex.HomComplex.cocycleClassMap_eq]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  dsimp only [HomologicalComplex.cyclesMap]
  rw [ShortComplex.liftCycles_comp_cyclesMap]
  dsimp only [homSingleShiftCycleInclusion]
  rfl

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. Follow the inclusion of
degree-q cocycles of HomComplex(Z[0],K[a]) into HomComplex(Z[0],K)[a]^q by the middle component
of its homology-shift short-complex comparison. The resulting map sends z to the underlying
degree-(q+a) cochain of z.rightUnshift, from Z[0] to K. -/
theorem homSingleShiftCycleInclusion_rightUnshift
    (Z : C) (K : CochainComplex C ℤ) (a q : ℤ) :
    homSingleShiftCycleInclusion Z K a q ≫
        ((CochainComplex.shiftShortComplexFunctorIso AddCommGrpCat.{v} a q (q + a)
          (by omega)).hom.app
            (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)).τ₂ =
      AddCommGrpCat.ofHom {
        toFun := fun z :
          CochainComplex.HomComplex.Cocycle
            ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧) q =>
          (z.rightUnshift (q + a) rfl).val
        map_zero' := by
          exact congrArg (fun z => z.val)
            (CochainComplex.HomComplex.Cocycle.rightShiftAddEquiv
              (K := (CochainComplex.singleFunctor C 0).obj Z) (L := K)
              (q + a) a q rfl).symm.map_zero
        map_add' := fun z z' =>
          congrArg (fun z => z.val)
            ((CochainComplex.HomComplex.Cocycle.rightShiftAddEquiv
              (K := (CochainComplex.singleFunctor C 0).obj Z) (L := K)
              (q + a) a q rfl).symm.map_add z z') } := by
  ext z
  obtain ⟨f, hf, hz⟩ :=
    CochainComplex.HomComplex.Cocycle.fromSingleMk_surjective z q (zero_add q) (q + 1) rfl
  subst z
  dsimp [homSingleShiftCycleInclusion, homSingleShiftIso, mappedComplexIsoHomSingle,
    AddEquiv.toAddCommGrpIso, CochainComplex.shiftShortComplexFunctorIso,
    CochainComplex.shiftShortComplexFunctor']
  change CochainComplex.HomComplex.Cochain.fromSingleMk (K := K)
      (p := 0) (q := q + a) (n := q + a)
      ((CochainComplex.HomComplex.Cochain.fromSingleEquiv
        (X := Z) (K := K⟦a⟧) (p := 0) (q := q) (n := q) (zero_add q))
          (CochainComplex.HomComplex.Cochain.fromSingleMk (K := K⟦a⟧) f (zero_add q)))
      (zero_add (q + a)) =
    ((CochainComplex.HomComplex.Cocycle.fromSingleMk
      f (zero_add q) (q + 1) rfl hf).rightUnshift (q + a) rfl).val
  rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  simpa only [CochainComplex.HomComplex.Cocycle.fromSingleMk,
    CochainComplex.HomComplex.Cocycle.rightUnshift] using!
      (CochainComplex.HomComplex.Cochain.fromSingleMk_rightUnshift Z K a q f).symm


end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. The isomorphism χ_{a,q}
: H^q(HomComplex(Z[0],K[a])) ≅ H^{q+a}(HomComplex(Z[0],K)) is induced by the inverse of h_{a,K},
followed by the canonical homology shift of the complex HomComplex(Z[0],K). -/
def homSingleShiftHomologyIso (Z : C) (K : CochainComplex C ℤ) (a q : ℤ) :
    (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧)).homology q ≅
      (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K).homology (q + a) :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (.up ℤ) q).mapIso
      (homSingleShiftIso Z K a).symm ≪≫
    (CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{v} a q (q + a)
      (by omega)).app (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K)

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. If z is a degree-q
cocycle from Z[0] to K[a], then χ_{a,q} sends its canonical class to the canonical class of
z.rightUnshift, a degree-(q+a) cocycle from Z[0] to K. -/
theorem homSingleShiftHomologyIso_cocycleClassMap (Z : C)
    (K : CochainComplex C ℤ) (a q : ℤ)
    (z : CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧) q) :
    (homSingleShiftHomologyIso Z K a q).hom
      (CochainComplex.HomComplex.cocycleClassMap _ (K⟦a⟧) q z) =
      CochainComplex.HomComplex.cocycleClassMap _ K (q + a)
        (z.rightUnshift (q + a) rfl) := by
  let A := CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K
  have hm := homSingleShiftCycleClassMap Z K a q
  let u := homSingleShiftCycleInclusion Z K a q
  have hu : u ≫ (A⟦a⟧).d q (q + 1) = 0 :=
    homSingleShiftCycleInclusion_cycle Z K a q
  have hn : (ComplexShape.up ℤ).next q = q + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  have hn' : (ComplexShape.up ℤ).next (q + a) = q + a + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  let σ : (A⟦a⟧).homology q ≅ A.homology (q + a) :=
    (CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{v}
      a q (q + a) (by omega)).app A
  have hτ : ((CochainComplex.shiftShortComplexFunctorIso AddCommGrpCat.{v}
      a q (q + a) (by omega)).hom.app A).τ₂ =
      (A.shiftFunctorObjXIso a q (q + a) rfl).hom := by
    dsimp only [CochainComplex.shiftShortComplexFunctorIso,
      CochainComplex.shiftShortComplexFunctor', CochainComplex.shiftEval,
      CochainComplex.shiftFunctorObjXIso]
    rfl
  have hp₀ := CochainComplex.liftCycles_shift_homologyπ A u (q + 1) hn hu
    (q + a) (by omega) (q + a + 1) hn'
  have hσ : ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v}
      (ComplexShape.up ℤ) 0).shiftIso a q (q + a) (by omega)).inv.app A = σ.inv := by
    dsimp only [Functor.shiftIso, σ]
    rfl
  rw [hσ] at hp₀
  have hp := congrArg (fun t => t ≫ σ.hom) hp₀
  simp only [HomologicalComplex.liftCycles, Category.assoc] at hp
  have h := (Category.assoc
    (CochainComplex.HomComplex.cocycleClassMap _ (K⟦a⟧) q)
    (HomologicalComplex.homologyMap (homSingleShiftIso Z K a).inv q)
    ((CochainComplex.ShiftSequence.shiftIso
      AddCommGrpCat.{v} a q (q + a) (by omega)).hom.app A)).symm.trans
      ((congrArg (fun t => t ≫ (CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{v}
          a q (q + a) (by omega)).hom.app A) hm).trans hp)
  let R := (CochainComplex.HomComplex.Cocycle.rightShiftAddEquiv
      (K := (CochainComplex.singleFunctor C 0).obj Z) (L := K)
      (q + a) a q rfl).symm
  let rmap : AddCommGrpCat.of
      (CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj Z) (K⟦a⟧) q) ⟶
      AddCommGrpCat.of
        (CochainComplex.HomComplex.Cocycle ((CochainComplex.singleFunctor C 0).obj Z) K (q + a)) :=
    AddCommGrpCat.ofHom R.toAddMonoidHom
  have hi := homSingleShiftCycleInclusion_rightUnshift Z K a q
  let inc := homSingleShiftCycleInclusion Z K a q ≫
    ((CochainComplex.shiftShortComplexFunctorIso AddCommGrpCat.{v} a q (q + a)
      (by omega)).hom.app A).τ₂
  have hinc : inc ≫ (A.sc (q + a)).g = 0 := by
    have hin : inc = rmap ≫
        AddCommGrpCat.ofHom
          (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom _ K (q + a)) := hi
    have hc : AddCommGrpCat.ofHom
        (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom _ K (q + a)) ≫
        (A.sc (q + a)).g = 0 := by
      ext y
      exact y.δ_eq_zero _
    exact (congrArg (fun morphism => morphism ≫ (A.sc (q + a)).g) hin).trans
      ((Category.assoc rmap
        (AddCommGrpCat.ofHom (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom _ K (q + a)))
        (A.sc (q + a)).g).trans
          ((congrArg (fun morphism => rmap ≫ morphism) hc).trans comp_zero))
  have hnative : (u ≫ (A.shiftFunctorObjXIso a q (q + a) rfl).hom) ≫
      (A.sc (q + a)).g = 0 :=
    (congrArg (fun m => (u ≫ m) ≫ (A.sc (q + a)).g) hτ).symm.trans hinc
  have hcycles : (A.sc (q + a)).liftCycles
      (u ≫ (A.shiftFunctorObjXIso a q (q + a) rfl).hom) hnative =
      (A.sc (q + a)).liftCycles inc hinc := by
    apply (cancel_mono (A.sc (q + a)).iCycles).1
    simp only [ShortComplex.liftCycles_i]
    exact (congrArg (fun m => u ≫ m) hτ).symm
  have hbridge : (A.sc (q + a)).liftCycles
      (u ≫ (A.shiftFunctorObjXIso a q (q + a) rfl).hom) hnative ≫
        A.homologyπ (q + a) =
      (A.sc (q + a)).liftCycles inc hinc ≫ A.homologyπ (q + a) :=
    congrArg (fun m => m ≫ A.homologyπ (q + a)) hcycles
  let c := (A.sc (q + a)).liftCycles
    (u ≫ (A.shiftFunctorObjXIso a q (q + a) rfl).hom) hnative
  have hcancel : (c ≫ A.homologyπ (q + a) ≫ σ.inv) ≫ σ.hom =
      c ≫ A.homologyπ (q + a) :=
    (congrArg (fun m => m ≫ σ.hom)
      (Category.assoc c (A.homologyπ (q + a)) σ.inv).symm).trans
        ((Category.assoc (c ≫ A.homologyπ (q + a)) σ.inv σ.hom).trans
          ((congrArg (fun m => (c ≫ A.homologyπ (q + a)) ≫ m)
            σ.inv_hom_id).trans (Category.comp_id _)))
  have hr : rmap ≫ CochainComplex.HomComplex.cocycleClassMap _ K (q + a) =
      (A.sc (q + a)).liftCycles
        (homSingleShiftCycleInclusion Z K a q ≫
          ((CochainComplex.shiftShortComplexFunctorIso AddCommGrpCat.{v} a q (q + a)
            (by omega)).hom.app A).τ₂) hinc ≫ A.homologyπ (q + a) := by
    rw [CochainComplex.HomComplex.cocycleClassMap_eq]
    have hcy : rmap ≫ (A.sc (q + a)).liftCycles
          (AddCommGrpCat.ofHom
            (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom _ K (q + a)))
          (by ext y; exact y.δ_eq_zero _) =
        (A.sc (q + a)).liftCycles
          (homSingleShiftCycleInclusion Z K a q ≫
            ((CochainComplex.shiftShortComplexFunctorIso AddCommGrpCat.{v} a q (q + a)
              (by omega)).hom.app A).τ₂) hinc := by
      apply (cancel_mono (A.sc (q + a)).iCycles).1
      simp only [Category.assoc, ShortComplex.liftCycles_i]
      exact hi.symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ A.homologyπ (q + a)) hcy)
  simpa only [homSingleShiftHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, HomologicalComplex.homologyFunctor_map, AddCommGrpCat.comp_apply,
    rmap, R] using! (ConcreteCategory.congr_hom (((h.trans hcancel).trans hbridge).trans hr.symm) z)


end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, T a triangle of integer cochain complexes with d : T₃ → T₁[1], q
∈ ℤ and x ∈ H^q(HomComplex(Z[0],T₃)). Write ψ for the shifted-Hom equivalence and χ for the
single-Hom target-shift comparison. Then ψ_{T₁,q+1}(χ_{1,q}(H^q(postcomp(d))(x))) equals the
degree-q-to-(q+1) boundary of Hom_{K(C)}([Z[0]],−) on the quotient triangle applied to
ψ_{T₃,q}(x). It uses the actual map d and shift-add order 1,q. -/
theorem homSingleShiftHomology_boundary (Z : C)
    (T : Triangle (CochainComplex C ℤ)) (q : ℤ)
    (x : (CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z)
      T.obj₃).homology q) :
    CochainComplex.HomComplex.homologyShiftedHomEquiv
        ((CochainComplex.singleFunctor C 0).obj Z) T.obj₁ (q + 1)
        ((homSingleShiftHomologyIso Z T.obj₁ 1 q).hom
          (HomologicalComplex.homologyMap
            (CochainComplex.HomComplex.map
              (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) T.mor₃) q x)) =
      (preadditiveCoyoneda.obj (op
          ((HomotopyCategory.quotient C (.up ℤ)).obj
            ((CochainComplex.singleFunctor C 0).obj Z)))).homologySequenceδ
        ((HomotopyCategory.quotient C (.up ℤ)).mapTriangle.obj T)
        q (q + 1) rfl
        (CochainComplex.HomComplex.homologyShiftedHomEquiv
          ((CochainComplex.singleFunctor C 0).obj Z) T.obj₃ q x) := by
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.cocycleClassMap_surjective
    ((CochainComplex.singleFunctor C 0).obj Z) T.obj₃ q x
  rw [CochainComplex.HomComplex.cocycleClassMap_postcomp,
    homSingleShiftHomologyIso_cocycleClassMap,
    CochainComplex.HomComplex.homologyShiftedHomEquiv_cocycleClassMap,
    CochainComplex.HomComplex.homologyShiftedHomEquiv_cocycleClassMap]
  exact (CochainComplex.HomComplex.Cocycle.shiftedHom_boundary T q z).symm

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, K an integer cochain complex and a ∈ ℤ. Write e_K : F_Z(K) ≅
HomComplex(Z[0],K), h_{a,K} for the single-Hom shift isomorphism and σ_{a,K} : F_Z(K[a]) ≅
F_Z(K)[a] for the Coyoneda shift comparison. Then e_{K[a]}.hom ≫ h_{a,K}.inv = σ_{a,K}.hom ≫
e_K.hom[a] as cochain maps. -/
theorem mappedComplexIsoHomSingle_shift (Z : C) (K : CochainComplex C ℤ) (a : ℤ) :
    (mappedComplexIsoHomSingle Z (K⟦a⟧)).hom ≫ (homSingleShiftIso Z K a).inv =
      (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app K ≫
        (mappedComplexIsoHomSingle Z K).hom⟦a⟧' := by
  simp [homSingleShiftIso, Category.assoc]

/-- Let C be abelian, Z an object, K an integer cochain complex and a,q ∈ ℤ. Let e_K : F_Z(K) ≅
HomComplex(Z[0],K), σ : F_Z(K[a]) ≅ F_Z(K)[a], s : H^q(F_Z(K)[a]) ≅ H^{q+a}(F_Z(K)) and χ :
H^q(HomComplex(Z[0],K[a])) ≅ H^{q+a}(HomComplex(Z[0],K)) be the canonical comparisons. Then
H^q(e_{K[a]}.hom) ≫ χ.hom = H^q(σ.hom) ≫ s.hom ≫ H^{q+a}(e_K.hom). -/
theorem mappedComplexIsoHomSingle_homology_shift (Z : C)
    (K : CochainComplex C ℤ) (a q : ℤ) :
    HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z (K⟦a⟧)).hom q ≫
        (homSingleShiftHomologyIso Z K a q).hom =
      HomologicalComplex.homologyMap
          ((((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex
            (.up ℤ)).commShiftIso a).hom.app K) q ≫
        ((CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{v} a q (q + a)
          (by omega)).hom.app
          (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj K)) ≫
        HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z K).hom (q + a) := by
  simp only [homSingleShiftHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_hom, HomologicalComplex.homologyFunctor_map]
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    mappedComplexIsoHomSingle_shift, HomologicalComplex.homologyMap_comp]
  rw [Category.assoc]
  congr 1
  exact ((CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{v} a q (q + a)
    (by omega)).hom.naturality (mappedComplexIsoHomSingle Z K).hom)

end CategoryTheory.DerivedCoyoneda

end

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, Z an object, T a triangle of integer cochain complexes with d : T₃ → T₁[1], q
∈ ℤ and x ∈ H^q(F_Z(T₃)), where F_Z=Hom_C(Z,−). Apply H^q(F_Z(d)), then the Coyoneda shift
comparison H^q(F_Z(T₁[1])) → H^q(F_Z(T₁)[1]), and the homology shift to degree q+1. Under F_Z(K)
≅ HomComplex(Z[0],K) and the shifted-Hom equivalence, this result is the covariant Hom boundary
of the quotient triangle applied to the shifted homotopy morphism representing x. Every arrow
uses the actual third map d and the canonical shift comparisons. -/
theorem mappedCoyoneda_triangle_representative (Z : C)
    (T : Triangle (CochainComplex C ℤ)) (q : ℤ)
    (x : (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj
      T.obj₃).homology q) :
    CochainComplex.HomComplex.homologyShiftedHomEquiv
      ((CochainComplex.singleFunctor C 0).obj Z) T.obj₁ (q + 1)
      (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z T.obj₁).hom (q + 1)
        (((CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{v} 1 q (q + 1)
          (by omega)).hom.app
          (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).obj T.obj₁))
          (HomologicalComplex.homologyMap
            ((((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex
              (.up ℤ)).commShiftIso 1).hom.app
              T.obj₁) q
            (HomologicalComplex.homologyMap
              (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex
                (.up ℤ)).map T.mor₃) q x)))) =
      (preadditiveCoyoneda.obj (op
        ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((CochainComplex.singleFunctor C 0).obj Z)))).homologySequenceδ
        ((HomotopyCategory.quotient C (.up ℤ)).mapTriangle.obj T) q (q + 1) rfl
        (CochainComplex.HomComplex.homologyShiftedHomEquiv
          ((CochainComplex.singleFunctor C 0).obj Z) T.obj₃ q
          (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z T.obj₃).hom q x)) := by
  have hn := congrArg (fun f => HomologicalComplex.homologyMap f q)
    (mappedComplexIsoHomSingle_naturality Z T.mor₃)
  simp only [HomologicalComplex.homologyMap_comp] at hn
  have hs := mappedComplexIsoHomSingle_homology_shift Z T.obj₁ 1 q
  have h := congrArg (fun f =>
      HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (.up ℤ)).map T.mor₃) q ≫ f) hs
  simp only [← Category.assoc] at h
  rw [hn] at h
  have hx := ConcreteCategory.congr_hom h x
  simp only [AddCommGrpCat.comp_apply] at hx
  exact (congrArg
    (CochainComplex.HomComplex.homologyShiftedHomEquiv
      ((CochainComplex.singleFunctor C 0).obj Z) T.obj₁ (q + 1)) hx.symm).trans
        (homSingleShiftHomology_boundary Z T q
          (HomologicalComplex.homologyMap (mappedComplexIsoHomSingle Z T.obj₃).hom q x))

end CategoryTheory.DerivedCoyoneda

end


/-! Original reader spellings retained through the canonical maps. -/
@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Original postcomposition reader, implemented by the canonical Hom-complex map. -/
abbrev homComplexPostcompSingle (Z : C) {K L : CochainComplex C ℤ} (g : K ⟶ L) :
    CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) K ⟶
      CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj Z) L :=
  CochainComplex.HomComplex.map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) g

alias homSingleShiftCycleInclusion_original_rightUnshift :=
  homSingleShiftCycleInclusion_rightUnshift
alias homSingleShiftHomologyIso_originalCycleClass := homSingleShiftHomologyIso_cocycleClassMap
end CategoryTheory.DerivedCoyoneda

namespace CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original cocycle reader is the same canonical homology class map. -/
abbrev originalCycleClassMap (K L : CochainComplex C ℤ) (q : ℤ) :
    AddCommGrpCat.of (Cocycle K L q) ⟶ (HomComplex K L).homology q :=
  cocycleClassMap K L q

alias homologyAddEquiv_originalCycleClass := homologyAddEquiv_cocycleClassMap
alias originalCycleClassMap_eq := cocycleClassMap_eq
alias homologyShiftedHomEquiv_originalCycleClass := homologyShiftedHomEquiv_cocycleClassMap
alias originalCycleClassMap_postcomp := cocycleClassMap_postcomp
alias originalCycleClassMap_surjective := cocycleClassMap_surjective

/-- Original postcomposition equivalence, received from native linear Hom congruence. -/
def homPostcompAddEquiv {D : Type*} [Category* D] [Preadditive D]
    (X : D) {Y Z : D} (e : Y ≅ Z) : (X ⟶ Y) ≃+ (X ⟶ Z) :=
  (Linear.homCongr ℤ (Iso.refl X) e).toAddEquiv

@[simp] theorem homPostcompAddEquiv_apply {D : Type*} [Category* D] [Preadditive D]
    (X : D) {Y Z : D} (e : Y ≅ Z) (f : X ⟶ Y) :
    homPostcompAddEquiv X e f = f ≫ e.hom := by
  change (𝟙 X ≫ f) ≫ e.hom = f ≫ e.hom
  rw [Category.id_comp]
end CochainComplex.HomComplex
end

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CochainComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
/-- The original shifted lift keeps the same native homology projection. -/
theorem liftCycles_shiftIso_homologyProjection (K : CochainComplex C ℤ) (a q : ℤ)
    {A : C} (f : A ⟶ (K⟦a⟧).X q) (hf : f ≫ (K⟦a⟧).d q (q + 1) = 0) :
    ((K⟦a⟧).sc q).liftCycles f (by
      have hn : (ComplexShape.up ℤ).next q = q + 1 :=
        ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
      change f ≫ (K⟦a⟧).d q ((ComplexShape.up ℤ).next q) = 0
      rw [hn]; exact hf) ≫ (K⟦a⟧).homologyπ q ≫
        (ShiftSequence.shiftIso C a q (q + a) (by omega)).hom.app K =
      (K.sc (q + a)).liftCycles
        (f ≫ ((shiftShortComplexFunctorIso C a q (q + a) (by omega)).hom.app K).τ₂)
        (by
          have h := ((shiftShortComplexFunctorIso C a q (q + a) (by omega)).hom.app K).comm₂₃
          rw [Category.assoc, h, ← Category.assoc]
          have hn : (ComplexShape.up ℤ).next q = q + 1 :=
            ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
          have hcycle : f ≫ ((K⟦a⟧).sc q).g = 0 := by
            change f ≫ (K⟦a⟧).d q ((ComplexShape.up ℤ).next q) = 0
            rw [hn]
            exact hf
          exact (congrArg (fun z => z ≫
            ((shiftShortComplexFunctorIso C a q (q + a) (by omega)).hom.app K).τ₃)
              hcycle).trans zero_comp) ≫ K.homologyπ (q + a) := by
  let e := (shiftShortComplexFunctorIso C a q (q + a) (by omega)).hom.app K
  have hf' : f ≫ ((K⟦a⟧).sc q).g = 0 := by
    have hn : (ComplexShape.up ℤ).next q = q + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    change f ≫ (K⟦a⟧).d q ((ComplexShape.up ℤ).next q) = 0
    rw [hn]
    exact hf
  exact (congrArg (fun t => ((K⟦a⟧).sc q).liftCycles f hf' ≫
      (K⟦a⟧).homologyπ q ≫ t)
      (ShiftSequence.shiftIso_hom_app (C := C) a q (q + a) (by omega) K)).trans
    (ShortComplex.liftCycles_homologyMap e f hf')
end CochainComplex
end

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory
universe u v
namespace CategoryTheory.DerivedCoyoneda
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original postcomposition reader evaluates to the same actual homogeneous composition. -/
@[simp] theorem homComplexPostcompSingle_f_apply (Z : C) {K L : CochainComplex C ℤ}
    (g : K ⟶ L) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain ((CochainComplex.singleFunctor C 0).obj Z) K n) :
    (homComplexPostcompSingle Z g).f n z =
      z.comp (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n) := by
  change ((CochainComplex.HomComplex.Cochain.ofHom
      (𝟙 ((CochainComplex.singleFunctor C 0).obj Z))).comp z (zero_add n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n) = _
  rw [CochainComplex.HomComplex.Cochain.id_comp]
end CategoryTheory.DerivedCoyoneda

namespace CochainComplex.HomComplex
/-- The original inverse postcomposition reader uses the actual inverse isomorphism. -/
@[simp] theorem homPostcompAddEquiv_symm_apply {D : Type*} [Category* D] [Preadditive D]
    (X : D) {Y Z : D} (e : Y ≅ Z) (f : X ⟶ Z) :
    (homPostcompAddEquiv X e).symm f = f ≫ e.inv := by
  change 𝟙 X ≫ (f ≫ e.inv) = f ≫ e.inv
  rw [Category.id_comp]
end CochainComplex.HomComplex
end
