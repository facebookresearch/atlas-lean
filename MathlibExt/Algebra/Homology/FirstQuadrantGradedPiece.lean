/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantFirstPage
public import MathlibExt.Algebra.Homology.PartialTotalStep
public import MathlibExt.Algebra.Homology.PartialTotalCoordinates
public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationFiniteComparison
public import MathlibExt.Algebra.Homology.PartialTotalSpectralObject

/-!
# Shifted vertical columns and horizontal graded-piece projections

Let `K` be a first-quadrant bicomplex in a preadditive category with a zero object and finite
coproducts. Horizontal filtration stage `p` retains columns `0,…,p`. Its top-column quotient
has vertical degree `q` in total degree `p+q`.

Extend column `p` from chain to cochain degrees and shift by `p`, placing its degree `q` at
`-p-q`. The shifted differential has sign `(-1)^p`. Top-summand projections kill every
preceding-column summand and every preceding filtration stage. They vanish in cochain degrees
above `-p`, and their projected boundary is the signed vertical differential.

The finite horizontal stages identify naturally with the first-coordinate stupid-truncated
partial totals. The comparison preserves the actual inclusions into the full total and extends
to every extended-integer cut, including the negative zero stages and the total at top.
-/

@[expose] public section

open CategoryTheory Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

noncomputable section

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))


/-- The canonical nonnegative total-degree antidiagonal. -/
abbrev DownNatTotalFiber (n : ℕ) :=
  TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n

/-- The retained antidiagonal indices used by the public column-coordinate formulas. -/
abbrev DownNatHorizontalFilteredFiber (n p : ℕ) :=
  {x : DownNatTotalFiber n // x.val.1 ≤ p}

omit [HasZeroObject C] in
/-- The canonical partial-total object in a fixed total degree. -/
noncomputable abbrev horizontalFilteredTotalObj (p n : ℕ) : C :=
  (K.partialTotal p).X n

omit [HasZeroObject C] in
/-- The retained stage is the existing partial total, with its native differential. -/
noncomputable abbrev horizontalFilteredTotalComplex (p : ℕ) : ChainComplex C ℕ :=
  K.partialTotal p

omit [HasZeroObject C] in
/-- A retained cell is included by the canonical partial-total coordinate map. -/
noncomputable def horizontalFilteredTotalι (p n : ℕ)
    (x : DownNatHorizontalFilteredFiber n p) :
    (K.X x.val.val.1).X x.val.val.2 ⟶ horizontalFilteredTotalObj K p n :=
  K.partialTotalComponent p ⟨x.val.val.1, Nat.lt_succ_of_le x.property⟩
    x.val.val.2 n x.val.property

omit [HasZeroObject C] in
/-- The actual degreewise partial-total inclusion into the full total. -/
noncomputable abbrev horizontalFilteredTotalToTotal (p n : ℕ) :
    horizontalFilteredTotalObj K p n ⟶ (K.total (ComplexShape.down ℕ)).X n :=
  (K.partialTotalι p).f n

omit [HasZeroObject C] in
/-- The stage inclusion is the canonical partial-total chain map. -/
noncomputable abbrev horizontalFilteredTotalComplexToTotal (p : ℕ) :
    horizontalFilteredTotalComplex K p ⟶ K.total (ComplexShape.down ℕ) :=
  K.partialTotalι p

omit [HasZeroObject C] in
/-- The native partial-total differential in two arbitrary total degrees. -/
noncomputable abbrev horizontalFilteredTotalD (p n m : ℕ) :
    horizontalFilteredTotalObj K p n ⟶ horizontalFilteredTotalObj K p m :=
  (K.partialTotal p).d n m

omit [HasZeroObject C] in
/-- The native transition between two retained stages. -/
noncomputable abbrev horizontalFilteredTotalComplexMap {p r : ℕ} (h : p ≤ r) :
    horizontalFilteredTotalComplex K p ⟶ horizontalFilteredTotalComplex K r :=
  K.partialTotalMap h

omit [HasZeroObject C] in
/-- The degree component of the native stage transition. -/
noncomputable abbrev horizontalFilteredTotalMap {p r : ℕ} (h : p ≤ r) (n : ℕ) :
    horizontalFilteredTotalObj K p n ⟶ horizontalFilteredTotalObj K r n :=
  (K.partialTotalMap h).f n

omit [HasZeroObject C] in
/-- The canonical retained-cell retraction from the full total in a fixed degree. -/
noncomputable abbrev totalToHorizontalFilteredTotal (p n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶ horizontalFilteredTotalObj K p n :=
  totalToPartialTotal K p n

omit [HasZeroObject C] in
/-- Once the cut contains the total degree, use the native inclusion isomorphism. -/
noncomputable abbrev horizontalFilteredTotalIsoOfLE (p n : ℕ) (h : n ≤ p) :
    horizontalFilteredTotalObj K p n ≅ (K.total (ComplexShape.down ℕ)).X n :=
  partialTotalXIsoOfLE K p n h

@[reassoc]
theorem horizontalFilteredTotalι_toTotal (p n : ℕ)
    (x : DownNatHorizontalFilteredFiber n p) :
    horizontalFilteredTotalι K p n x ≫ horizontalFilteredTotalToTotal K p n =
      K.ιTotal (ComplexShape.down ℕ) x.val.val.1 x.val.val.2 n x.val.property :=
  K.partialTotalComponent_comp_partialTotalι p
    ⟨x.val.val.1, Nat.lt_succ_of_le x.property⟩ x.val.val.2 n x.val.property

omit [HasZeroObject C] in
@[reassoc]
theorem horizontalFilteredTotalComplexMap_toTotal {p r : ℕ} (h : p ≤ r) :
    horizontalFilteredTotalComplexMap K h ≫ horizontalFilteredTotalComplexToTotal K r =
      horizontalFilteredTotalComplexToTotal K p :=
  K.partialTotalMap_comp_partialTotalι h

omit [HasZeroObject C] in
@[reassoc]
theorem horizontalFilteredTotalMap_toTotal {p r : ℕ} (h : p ≤ r) (n : ℕ) :
    horizontalFilteredTotalMap K h n ≫ horizontalFilteredTotalToTotal K r n =
      horizontalFilteredTotalToTotal K p n := by
  simpa only [HomologicalComplex.comp_f] using
    HomologicalComplex.congr_hom (K.partialTotalMap_comp_partialTotalι h) n

omit [HasZeroObject C] in
theorem horizontalFilteredTotalD_toTotal (p n : ℕ) :
    horizontalFilteredTotalD K p (n + 1) n ≫ horizontalFilteredTotalToTotal K p n =
      horizontalFilteredTotalToTotal K p (n + 1) ≫
        (K.total (ComplexShape.down ℕ)).d (n + 1) n :=
  ((K.partialTotalι p).comm (n + 1) n).symm

@[reassoc]
theorem ιTotal_totalToHorizontalFilteredTotal (p n a b : ℕ) (h : a + b = n) :
    K.ιTotal (ComplexShape.down ℕ) a b n h ≫ totalToHorizontalFilteredTotal K p n =
      if ha : a ≤ p then horizontalFilteredTotalι K p n ⟨⟨(a, b), h⟩, ha⟩ else 0 :=
  ιTotal_totalToPartialTotal K p n a b h

@[reassoc]
theorem horizontalFilteredTotalToTotal_comp_retraction (p n : ℕ) :
    horizontalFilteredTotalToTotal K p n ≫ totalToHorizontalFilteredTotal K p n =
      𝟙 (horizontalFilteredTotalObj K p n) :=
  partialTotalι_f_comp_totalToPartialTotal K p n

/-- Maps from a fixed partial-total degree are determined by its retained-cell coordinates. -/
theorem horizontalFilteredTotal_hom_ext (p n : ℕ) {Y : C}
    {f g : horizontalFilteredTotalObj K p n ⟶ Y}
    (h : ∀ x : DownNatHorizontalFilteredFiber n p,
      horizontalFilteredTotalι K p n x ≫ f = horizontalFilteredTotalι K p n x ≫ g) :
    f = g := by
  let hPT : (K.firstStupidTrunc p).total (ComplexShape.down ℕ) = K.partialTotal p := rfl
  let toPartial : ((K.firstStupidTrunc p).total (ComplexShape.down ℕ)).X n ⟶
      (K.partialTotal p).X n := eqToHom (congrArg (fun L => L.X n) hPT)
  let _ : Epi toPartial :=
    inferInstanceAs (Epi (eqToHom (congrArg (fun L => L.X n) hPT)))
  apply (cancel_epi toPartial).1
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  by_cases hi : i < p + 1
  · let i' : Fin (p + 1) := ⟨i, hi⟩
    let e := ComplexShape.embeddingDownNatInitialSegment p
    have he : e.f i' = i := rfl
    let hST : K.stupidTrunc e = K.firstStupidTrunc p := rfl
    let toStage : ((K.stupidTrunc e).X i).X j ⟶ ((K.firstStupidTrunc p).X i).X j :=
      eqToHom (congrArg (fun L => (L.X i).X j) hST)
    let _ : Epi toStage :=
      inferInstanceAs (Epi (eqToHom (congrArg (fun L => (L.X i).X j) hST)))
    have hcoord : K.partialTotalComponent p i' j n hij =
        (K.stupidTruncXIso e he).inv.f j ≫ toStage ≫
          (K.firstStupidTrunc p).ιTotal (ComplexShape.down ℕ) i j n hij ≫ toPartial := by
      rfl
    apply (cancel_epi ((K.stupidTruncXIso e he).inv.f j ≫ toStage)).1
    have hc := h ⟨⟨(i, j), hij⟩, Nat.le_of_lt_succ hi⟩
    change K.partialTotalComponent p i' j n hij ≫ f =
      K.partialTotalComponent p i' j n hij ≫ g at hc
    rw [hcoord] at hc
    simpa only [Category.assoc] using hc
  · have hz : IsZero (((K.firstStupidTrunc p).X i).X j) := by
      apply (HomologicalComplex.eval C (ComplexShape.down ℕ) j).map_isZero
      apply K.isZero_stupidTrunc_X (ComplexShape.embeddingDownNatInitialSegment p)
      intro a ha
      change a.1 = i at ha
      omega
    exact hz.eq_of_src _ _

/-- The completed subobject is the actual canonical EInt-filtration subobject. -/
noncomputable abbrev horizontalCompleteFilteredTotalMonoOver (i : EInt) :
    MonoOver (K.total (ComplexShape.down ℕ)) :=
  (horizontalCompleteTotalFiltration K).toMonoOver.obj i

/-- The completed subobject transition is its existing canonical filtration morphism. -/
noncomputable abbrev horizontalCompleteFilteredTotalMonoOverMap {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalMonoOver K i ⟶ horizontalCompleteFilteredTotalMonoOver K j :=
  (horizontalCompleteTotalFiltration K).toMonoOver.map (homOfLE h)

/-- The complete stage is the canonical extended-integer partial-total object. -/
noncomputable abbrev horizontalCompleteFilteredTotalComplex (i : EInt) : ChainComplex C ℕ :=
  K.partialTotalEIntFiltration.obj i

/-- The complete transition is the canonical extended-integer partial-total map. -/
noncomputable abbrev horizontalCompleteFilteredTotalMap {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalComplex K i ⟶ horizontalCompleteFilteredTotalComplex K j :=
  K.partialTotalEIntFiltration.map (homOfLE h)

/-- The complete-stage inclusion is the existing canonical map to the total complex. -/
noncomputable abbrev horizontalCompleteFilteredTotalToTotal (i : EInt) :
    horizontalCompleteFilteredTotalComplex K i ⟶ K.total (ComplexShape.down ℕ) :=
  partialTotalEIntFiltrationι K i

theorem horizontalCompleteFilteredTotalComplex_coe_of_neg (a : ℤ) (ha : a < 0) :
    horizontalCompleteFilteredTotalComplex K (a : EInt) = (0 : ChainComplex C ℕ) := by
  change CategoryTheory.Functor.nonnegativeIntObj K.partialTotalFunctor a = 0
  rw [CategoryTheory.Functor.nonnegativeIntObj, ite_eq_right (by omega)]

/-- A negative completed stage remains zero after the canonical cochain extension. -/
theorem horizontalCompleteFiltrationCochainDiagram_obj_isZero_of_neg (a : ℤ) (ha : a < 0) :
    IsZero ((horizontalCompleteFiltrationCochainDiagram K).obj (a : EInt)) := by
  change IsZero ((ComplexShape.embeddingDownNat.extendFunctor C).obj
    (horizontalCompleteFilteredTotalComplex K (a : EInt)))
  apply (ComplexShape.embeddingDownNat.extendFunctor C).map_isZero
  rw [horizontalCompleteFilteredTotalComplex_coe_of_neg K a ha]
  exact isZero_zero (ChainComplex C ℕ)

@[reassoc]
theorem horizontalCompleteFilteredTotalMap_toTotal {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalMap K h ≫ horizontalCompleteFilteredTotalToTotal K j =
      horizontalCompleteFilteredTotalToTotal K i :=
  partialTotalEIntFiltration_map_comp_ι K h


/-- For a first-quadrant bicomplex K, the horizontal stage retaining a ≤ p is
the native partial total of the first-coordinate stupid truncation through p.
The isomorphism identifies both inclusions into Tot K. No exactness assumption
on K is needed, and the category's object and morphism universes are arbitrary. -/
noncomputable def horizontalFilteredTotalPartialTotalIso (p : ℕ) :
    horizontalFilteredTotalComplex K p ≅ K.partialTotal p :=
  Iso.refl (K.partialTotal p)

/-- The finite-stage comparison sends a retained cell inclusion to the
canonical partial-total cell coordinate with the same bidegree. -/
@[reassoc]
theorem horizontalFilteredTotalPartialTotalIso_ι
    (p n : ℕ) (x : DownNatHorizontalFilteredFiber n p) :
    horizontalFilteredTotalι K p n x ≫
      (horizontalFilteredTotalPartialTotalIso K p).hom.f n =
    K.partialTotalComponent p ⟨x.val.val.1, Nat.lt_succ_of_le x.property⟩
      x.val.val.2 n x.val.property := by
  change horizontalFilteredTotalι K p n x ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The finite-stage comparison commutes with the actual inclusions into the
full signed total complex. -/
@[reassoc (attr := simp)]
theorem horizontalFilteredTotalPartialTotalIso_hom_toTotal (p : ℕ) :
    (horizontalFilteredTotalPartialTotalIso K p).hom ≫ K.partialTotalι p =
      horizontalFilteredTotalComplexToTotal K p := by
  change 𝟙 (K.partialTotal p) ≫ K.partialTotalι p = K.partialTotalι p
  exact Category.id_comp _

/-- The comparison respects every horizontal stage inclusion p ≤ r and the
native partial-total transition, so it identifies the increasing filtrations. -/
@[reassoc]
theorem horizontalFilteredTotalPartialTotalIso_naturality
    {p r : ℕ} (h : p ≤ r) :
    horizontalFilteredTotalComplexMap K h ≫
      (horizontalFilteredTotalPartialTotalIso K r).hom =
    (horizontalFilteredTotalPartialTotalIso K p).hom ≫ K.partialTotalMap h := by
  change K.partialTotalMap h ≫ 𝟙 _ = 𝟙 _ ≫ K.partialTotalMap h
  simp only [Category.comp_id, Category.id_comp]

/-- The entire natural-indexed horizontal filtration diagram is the canonical
partial-total diagram; every component is the retained-coordinate comparison. -/
noncomputable def horizontalPartialTotalDiagramIso :
    (horizontalTotalFiltration K).diagram ≅ K.partialTotalFunctor :=
  Iso.refl K.partialTotalFunctor

/-- The complete horizontal chain filtration is naturally isomorphic to the
canonical extended-integer partial-total filtration. The comparison fixes the
full total at top, preserves the actual inclusions, and sends every negative
cut and bottom to the same zero stage. -/
noncomputable def horizontalCompletePartialTotalDiagramIso :
    (horizontalCompleteTotalFiltration K).diagram ≅ K.partialTotalEIntFiltration :=
  Iso.refl K.partialTotalEIntFiltration

/-- Place chain degree n in cochain degree −n. The comparison of complete
filtrations identifies the horizontal cochain diagram with the already-natural
canonical partial-total cochain filtration, including its zero and top cuts. -/
noncomputable def horizontalCompleteFiltrationPartialTotalIso :
    horizontalCompleteFiltrationCochainDiagram K ≅
      K.partialTotalEIntFiltration ⋙ ComplexShape.embeddingDownNat.extendFunctor C :=
  Iso.refl (K.partialTotalEIntFiltration ⋙ ComplexShape.embeddingDownNat.extendFunctor C)

/-- The shifted cochain presentation of a vertical column.

Extend vertical column `p` to integer cochain degrees and shift by `p`, so vertical degree `q`
lies at `-p-q` with differential sign `(-1)^p`. -/
noncomputable def horizontalColumnCochain (p : ℕ) :
    CochainComplex C ℤ :=
  (shiftFunctor (CochainComplex C ℤ) (p : ℤ)).obj
    ((K.X p).extend ComplexShape.embeddingDownNat)

/-- The degree-object comparison of a shifted vertical column.

The shifted column object at cochain degree `-p-q` is isomorphic to `K_(p,q)`. -/
noncomputable def horizontalColumnCochainXIso (p q : ℕ) :
    (horizontalColumnCochain K p).X (-(p : ℤ) - q) ≅
      (K.X p).X q :=
  CochainComplex.shiftFunctorObjXIso
      ((K.X p).extend ComplexShape.embeddingDownNat)
      (p : ℤ) (-(p : ℤ) - q) (-(q : ℤ)) (by omega) ≪≫
    (K.X p).extendXIso ComplexShape.embeddingDownNat (by simp)

omit [HasFiniteCoproducts C] in
/-- The upper support bound of a shifted vertical column.

The column cochain object is zero whenever the cochain degree is strictly above `-p`. -/
theorem horizontalColumnCochain_isZero_X_of_lt
    (p : ℕ) (i : ℤ) (hi : -(p : ℤ) < i) :
    IsZero ((horizontalColumnCochain K p).X i) := by
  apply IsZero.of_iso
    ((K.X p).isZero_extend_X ComplexShape.embeddingDownNat (i + p)
      (fun q hq => by
        simp only [ComplexShape.embeddingDownNat_f] at hq
        lia))
    (CochainComplex.shiftFunctorObjXIso
      ((K.X p).extend ComplexShape.embeddingDownNat)
      (p : ℤ) i (i + p) rfl)

/-- The finite-stage subobject at a nonnegative complete upper index.

The complete upper filtration subobject for column `p` is the natural horizontal filtration
subobject at stage `p`. -/
theorem horizontalCompleteFilteredTotalMonoOver_upper (p : ℕ) :
    horizontalCompleteFilteredTotalMonoOver K
        (horizontalFirstPageUpperIndex p) =
      (horizontalTotalFiltration K).toMonoOver.obj p := by
  simp [horizontalCompleteFilteredTotalMonoOver, horizontalFirstPageUpperIndex,
    horizontalCompleteTotalFiltration, partialTotalEIntFiltrationι, partialTotalEIntFiltration,
    CategoryTheory.Functor.nonnegativeEIntExtension, CategoryTheory.Functor.nonnegativeEIntObj,
    CategoryTheory.Functor.nonnegativeEIntMap, CategoryTheory.Functor.nonnegativeIntToTopMap,
    CategoryTheory.Functor.nonnegativeIntObjIso, CategoryTheory.Functor.nonnegativeIntObj,
    CategoryTheory.Functor.nonnegativeIntExtension, WithBotTop.rec, WithBotTop.coe,
    Int.toNat_natCast, partialTotalFunctor, partialTotalToTotal, horizontalTotalFiltration,
    eqToIso, eqToHom_refl, Category.id_comp, Category.comp_id]
  all_goals rfl

/-- The upper-subobject comparison with a natural filtration stage.

The equality of the complete upper subobject and natural stage gives their canonical
isomorphism. -/
noncomputable def horizontalCompleteFilteredTotalMonoOverUpperIso (p : ℕ) :
    horizontalCompleteFilteredTotalMonoOver K
        (horizontalFirstPageUpperIndex p) ≅
      (horizontalTotalFiltration K).toMonoOver.obj p :=
  eqToIso (horizontalCompleteFilteredTotalMonoOver_upper K p)

/-- The cochain comparison of a complete upper filtration subobject.

Forget the subobject comparison and apply chain-to-cochain extension to identify the upper
complete stage with the extended natural stage. -/
noncomputable def horizontalCompleteFiltrationCochainMonoUpperIso (p : ℕ) :
    (horizontalCompleteFiltrationCochainDiagram K).obj
        (horizontalFirstPageUpperIndex p) ≅
      (ComplexShape.embeddingDownNat.extendFunctor C).obj
        ((horizontalTotalFiltration K).toMonoOver.obj p).obj.left :=
  (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
    ((MonoOver.forget _ ⋙ Over.forget _).mapIso
      (horizontalCompleteFilteredTotalMonoOverUpperIso K p))

/-- The finite filtered-complex presentation of a complete upper stage.

The complete upper stage for column `p` is isomorphic to the cochain extension of finite
filtered stage `p`. -/
noncomputable def horizontalCompleteFiltrationCochainUpperIso (p : ℕ) :
    (horizontalCompleteFiltrationCochainDiagram K).obj
        (horizontalFirstPageUpperIndex p) ≅
      (horizontalFilteredTotalComplex K p).extend
        ComplexShape.embeddingDownNat :=
  horizontalCompleteFiltrationCochainMonoUpperIso K p ≪≫
    (ComplexShape.embeddingDownNat.extendFunctor C).mapIso
      (eqToIso (horizontalTotalFiltration_diagram_obj K p))

/-- The top bidegree index of a finite filtered total.

In total degree `p+q` and stage `p`, the top-column summand is indexed by `(p,q)`. -/
def horizontalFilteredTopIndex (p q : ℕ) :
    DownNatHorizontalFilteredFiber (p + q) p :=
  ⟨⟨(p, q), by simp⟩, by simp⟩

/-- The top-summand projection of a finite filtered total.

Project stage `p` in total degree `p+q` onto the bidegree `(p,q)` object. -/
noncomputable def horizontalFilteredTopProjection (p q : ℕ) :
    horizontalFilteredTotalObj K p (p + q) ⟶ (K.X p).X q :=
  (K.partialTotalRowQuotient p).f (p + q) ≫ (K.totalRowXIso p q (p + q) rfl).hom

/-- The top-column projection at a supported cochain degree.

At degree `-p-q`, transport the projection from finite stage `p` to bidegree `(p,q)` into the
shifted-column cochain presentation. -/
noncomputable def horizontalColumnProjectionComponent (p q : ℕ) :
    ((horizontalCompleteFiltrationCochainDiagram K).obj
      (horizontalFirstPageUpperIndex p)).X (-(p : ℤ) - q) ⟶
        (horizontalColumnCochain K p).X (-(p : ℤ) - q) :=
  (horizontalCompleteFiltrationCochainUpperIso K p).hom.f (-(p : ℤ) - q) ≫
    ((horizontalFilteredTotalComplex K p).extendXIso
      ComplexShape.embeddingDownNat
      (i := p + q) (i' := -(p : ℤ) - q) (by simp; omega)).hom ≫
    horizontalFilteredTopProjection K p q ≫
    (horizontalColumnCochainXIso K p q).inv

/-- The summand formula for a filtered top-column projection.

A summand inclusion followed by the top projection is the degree identification for the top
index and zero for every other index. -/
@[reassoc]
theorem horizontalFilteredTotalι_topProjection
    (p q : ℕ) (pq : DownNatHorizontalFilteredFiber (p + q) p) :
    horizontalFilteredTotalι K p (p + q) pq ≫
        horizontalFilteredTopProjection K p q =
      if h : pq = horizontalFilteredTopIndex p q then
        eqToHom (congrArg
          (fun x : DownNatHorizontalFilteredFiber (p + q) p =>
            (K.X x.val.val.1).X x.val.val.2) h)
      else 0 := by
  by_cases hx : pq = horizontalFilteredTopIndex p q
  · subst pq
    rw [dite_eq_left rfl]
    change K.partialTotalComponent p ⟨p, Nat.lt_succ_self p⟩ q (p + q) rfl ≫
      ((K.partialTotalRowQuotient p).f (p + q) ≫ (K.totalRowXIso p q (p + q) rfl).hom) = 𝟙 _
    rw [← Category.assoc, K.partialTotalComponent_comp_partialTotalRowQuotient,
      Iso.inv_hom_id]
  · rw [dite_eq_right hx]
    have hne : pq.val.val.1 ≠ p := by
      intro hp
      apply hx
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact hp
      · have hmem := pq.val.property
        change pq.val.val.1 + pq.val.val.2 = p + q at hmem
        dsimp [horizontalFilteredTopIndex]
        omega
    have hsum : pq.val.val.1 + pq.val.val.2 = p + q := by
      have hm := pq.val.property
      change pq.val.val.1 + pq.val.val.2 = p + q at hm
      exact hm
    change K.partialTotalComponent p ⟨pq.val.val.1, Nat.lt_succ_of_le pq.property⟩
      pq.val.val.2 (p + q) hsum ≫
        ((K.partialTotalRowQuotient p).f (p + q) ≫ (K.totalRowXIso p q (p + q) rfl).hom) = 0
    rw [← Category.assoc,
      K.partialTotalComponent_comp_partialTotalRowQuotient_eq_zero p
        ⟨pq.val.val.1, Nat.lt_succ_of_le pq.property⟩ pq.val.val.2 (p + q) hsum hne,
      zero_comp]

/-- The identity on the top filtered summand.

The top bidegree inclusion followed by its projection is the identity. -/
@[reassoc (attr := simp)]
theorem horizontalFilteredTopι_topProjection (p q : ℕ) :
    horizontalFilteredTotalι K p (p + q)
        (horizontalFilteredTopIndex p q) ≫
      horizontalFilteredTopProjection K p q = 𝟙 _ := by
  rw [horizontalFilteredTotalι_topProjection, dite_eq_left rfl]
  rfl

/-- The retained top-cell inclusion is the native last-row section in vertical coordinates. -/
@[reassoc]
theorem horizontalFilteredTopι_eq_native_section (p q : ℕ) :
    horizontalFilteredTotalι K p (p + q) (horizontalFilteredTopIndex p q) =
      (K.totalRowXIso p q (p + q) rfl).inv ≫
        K.partialTotalRowQuotientSectionF p (p + q) := by
  rw [K.partialTotalRowQuotientSectionF_eq p q (p + q) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change K.partialTotalComponent p ⟨p, Nat.lt_succ_self p⟩ q (p + q) rfl =
    (K.partialTotalLastRowIso p).inv.f q ≫
      (K.firstStupidTrunc p).ιTotal (ComplexShape.down ℕ) p q (p + q) rfl
  unfold partialTotalComponent partialTotal
  dsimp only
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- Vanishing of a lower-column summand under top projection.

A summand with horizontal index below `p` is killed by projection to the stage-`p` top column. -/
@[reassoc (attr := simp)]
theorem horizontalFilteredTotalι_topProjection_of_lt
    (p q : ℕ) (pq : DownNatHorizontalFilteredFiber (p + q) p)
    (h : pq.val.val.1 < p) :
    horizontalFilteredTotalι K p (p + q) pq ≫
      horizontalFilteredTopProjection K p q = 0 := by
  have hne : pq ≠ horizontalFilteredTopIndex p q := by
    intro hpq
    subst pq
    dsimp [horizontalFilteredTopIndex] at h
    omega
  rw [horizontalFilteredTotalι_topProjection, dite_eq_right hne]
  rfl

/-- Vanishing of a preceding filtration stage under the next top projection.

The inclusion of stage `p` into stage `p+1` followed by its new top-column projection is zero. -/
@[reassoc (attr := simp)]
theorem horizontalFilteredTotalMap_succ_topProjection (p q : ℕ) :
    horizontalFilteredTotalMap K (Nat.le_succ p) (p + 1 + q) ≫
      horizontalFilteredTopProjection K (p + 1) q = 0 := by
  have h := HomologicalComplex.congr_hom (K.partialTotalMap_comp_partialTotalRowQuotient p)
    (p + 1 + q)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h
  change (K.partialTotalMap (Nat.le_succ p)).f (p + 1 + q) ≫
    ((K.partialTotalRowQuotient (p + 1)).f (p + 1 + q) ≫
      (K.totalRowXIso (p + 1) q (p + 1 + q) rfl).hom) = 0
  rw [← Category.assoc, h, zero_comp]

/-- The vertical degree of a supported shifted-column coordinate.

For column `p` and cochain degree `i`, use `(-p-i).toNat` as the vertical-degree coordinate. -/
def horizontalColumnDegree (p : ℕ) (i : ℤ) : ℕ :=
  (-(p : ℤ) - i).toNat

/-- The degree identity on the support of a shifted column.

If `i ≤ -p`, then `i = -p - horizontalColumnDegree(p,i)`. -/
theorem horizontalColumnDegree_spec (p : ℕ) (i : ℤ)
    (hi : i ≤ -(p : ℤ)) :
    i = -(p : ℤ) - horizontalColumnDegree p i := by
  have hq := Int.toNat_of_nonneg (show 0 ≤ -(p : ℤ) - i by lia)
  unfold horizontalColumnDegree
  omega

/-- The top-column projection in every cochain degree.

Use the supported component projection when `i ≤ -p`, and the zero map when `i>-p`. -/
noncomputable def horizontalColumnProjection (p : ℕ) (i : ℤ) :
    ((horizontalCompleteFiltrationCochainDiagram K).obj
      (horizontalFirstPageUpperIndex p)).X i ⟶
        (horizontalColumnCochain K p).X i := by
  by_cases hi : i ≤ -(p : ℤ)
  · exact eqToHom (congrArg
      (fun j => ((horizontalCompleteFiltrationCochainDiagram K).obj
        (horizontalFirstPageUpperIndex p)).X j)
          (horizontalColumnDegree_spec p i hi)) ≫
      horizontalColumnProjectionComponent K p (horizontalColumnDegree p i) ≫
      eqToHom (congrArg
        (fun j => (horizontalColumnCochain K p).X j)
          (horizontalColumnDegree_spec p i hi).symm)
  · exact 0

/-- The supported formula for an arbitrary-degree column projection.

For `i ≤ -p`, the projection is the component at vertical degree `(-p-i).toNat`, transported
by the corresponding degree equalities. -/
theorem horizontalColumnProjection_eq_of_le (p : ℕ) (i : ℤ)
    (hi : i ≤ -(p : ℤ)) :
    horizontalColumnProjection K p i =
      eqToHom (congrArg
        (fun j => ((horizontalCompleteFiltrationCochainDiagram K).obj
          (horizontalFirstPageUpperIndex p)).X j)
            (horizontalColumnDegree_spec p i hi)) ≫
        horizontalColumnProjectionComponent K p (horizontalColumnDegree p i) ≫
        eqToHom (congrArg
          (fun j => (horizontalColumnCochain K p).X j)
            (horizontalColumnDegree_spec p i hi).symm) := by
  unfold horizontalColumnProjection
  rw [dite_eq_left hi]

/-- The zero projection above shifted-column support.

If `i>-p`, the arbitrary-degree top-column projection is zero. -/
theorem horizontalColumnProjection_eq_zero_of_lt (p : ℕ) (i : ℤ)
    (hi : -(p : ℤ) < i) :
    horizontalColumnProjection K p i = 0 := by
  unfold horizontalColumnProjection
  rw [dite_eq_right (by lia)]

/-- The full-total projection onto a fixed bidegree.

Project total degree `p+q` onto bidegree `(p,q)`, killing all other total summands. -/
noncomputable def horizontalTotalTopProjection (p q : ℕ) :
    (K.total (ComplexShape.down ℕ)).X (p + q) ⟶ (K.X p).X q :=
  K.totalDesc (fun a b h =>
    if hp : a = p then
      eqToHom (by
        subst a
        have hb : b = q := by
          change p + b = p + q at h
          omega
        subst b
        rfl)
    else 0)

omit [HasZeroObject C] in
/-- The summand formula for a full-total bidegree projection.

A total inclusion from `(a,b)` with `a+b=p+q` projects to the degree identification when
`a=p`, and to zero otherwise. -/
@[reassoc]
theorem ιTotal_horizontalTotalTopProjection
    (p q a b : ℕ) (h : a + b = p + q) :
    K.ιTotal (ComplexShape.down ℕ) a b (p + q) h ≫
        horizontalTotalTopProjection K p q =
      if hp : a = p then
        eqToHom (by
          subst a
          have hb : b = q := by
            omega
          subst b
          rfl)
      else 0 := by
  exact K.ι_totalDesc _ a b h

/-- Compatibility of filtered and full-total top projections.

The finite-stage inclusion into the full total followed by its top bidegree projection equals
the filtered top projection. -/
@[reassoc]
theorem horizontalFilteredTotalToTotal_totalTopProjection (p q : ℕ) :
    horizontalFilteredTotalToTotal K p (p + q) ≫
        horizontalTotalTopProjection K p q =
      horizontalFilteredTopProjection K p q := by
  apply horizontalFilteredTotal_hom_ext K p (p + q)
  rintro ⟨⟨⟨a, b⟩, hab⟩, ha⟩
  have hsum : a + b = p + q := by
    have hm := hab
    change a + b = p + q at hm
    exact hm
  rw [← Category.assoc, horizontalFilteredTotalι_toTotal]
  change K.ιTotal (ComplexShape.down ℕ) a b (p + q) hsum ≫
      horizontalTotalTopProjection K p q =
    horizontalFilteredTotalι K p (p + q) ⟨⟨(a, b), hab⟩, ha⟩ ≫
      horizontalFilteredTopProjection K p q
  rw [ιTotal_horizontalTotalTopProjection K p q a b hsum]
  by_cases hap : a = p
  · subst a
    have hb : b = q := by
      change p + b = p + q at hab
      omega
    subst b
    rw [dite_eq_left rfl]
    change 𝟙 _ = horizontalFilteredTotalι K p (p + q) (horizontalFilteredTopIndex p q) ≫
      horizontalFilteredTopProjection K p q
    exact (horizontalFilteredTopι_topProjection K p q).symm
  · rw [dite_eq_right hap]
    exact (horizontalFilteredTotalι_topProjection_of_lt K p q
      ⟨⟨(a, b), hab⟩, ha⟩ (by omega)).symm

omit [HasZeroObject C] in
/-- Vanishing of lower horizontal boundary terms under top projection.

A horizontal boundary from a total summand with first index at most `p` cannot reach the
projected column `p`, so its projection is zero. -/
theorem d₁_horizontalTotalTopProjection_of_le
    (p q a b : ℕ) (htotal : a + b = p + q + 1) (ha : a ≤ p) :
    K.d₁ (ComplexShape.down ℕ) a b (p + q) ≫
      horizontalTotalTopProjection K p q = 0 := by
  cases a with
  | zero =>
      rw [K.d₁_eq_zero (ComplexShape.down ℕ) 0 b (p + q) (by simp),
        zero_comp]
  | succ a =>
      have hab : a + b = p + q := by omega
      rw [K.d₁_eq (ComplexShape.down ℕ)
        (ComplexShape.down_mk (a + 1) a rfl) b (p + q) hab]
      simp only [Linear.units_smul_comp, Category.assoc]
      rw [ιTotal_horizontalTotalTopProjection, dite_eq_right (by omega),
        comp_zero, smul_zero]

omit [HasZeroObject C] in
/-- The signed vertical boundary in the top projected column.

The vertical total-boundary component from `(p,q+1)` projects to `ε₂(p,q+1) • d_vertical`,
with the standard sign `(-1)^p`. -/
theorem d₂_horizontalTotalTopProjection_top (p q : ℕ) :
    K.d₂ (ComplexShape.down ℕ) p (q + 1) (p + q) ≫
        horizontalTotalTopProjection K p q =
      ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
  rw [K.d₂_eq (ComplexShape.down ℕ) p
    (ComplexShape.down_mk (q + 1) q rfl) (p + q) (by simp)]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [ιTotal_horizontalTotalTopProjection, dite_eq_left rfl]
  simp

omit [HasZeroObject C] in
/-- Vanishing of lower vertical boundary terms under top projection.

The vertical boundary of a summand with first index below `p` is killed by projection to
column `p`. -/
theorem d₂_horizontalTotalTopProjection_of_lt
    (p q a b : ℕ) (htotal : a + b = p + q + 1) (ha : a < p) :
    K.d₂ (ComplexShape.down ℕ) a b (p + q) ≫
      horizontalTotalTopProjection K p q = 0 := by
  cases b with
  | zero =>
      rw [K.d₂_eq_zero (ComplexShape.down ℕ) a 0 (p + q) (by simp),
        zero_comp]
  | succ b =>
      have hab : a + b = p + q := by omega
      rw [K.d₂_eq (ComplexShape.down ℕ) a
        (ComplexShape.down_mk (b + 1) b rfl) (p + q) hab]
      simp only [Linear.units_smul_comp, Category.assoc]
      rw [ιTotal_horizontalTotalTopProjection, dite_eq_right (by omega),
        comp_zero, smul_zero]

omit [HasZeroObject C] in
/-- The full total boundary of a top-column summand after projection.

The boundary from `(p,q+1)` followed by projection to `(p,q)` is the vertical map with total
sign `ε₂(p,q+1)`. -/
theorem ιTotal_d_horizontalTotalTopProjection_top (p q : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) p (q + 1) (p + q + 1)
        (by change p + (q + 1) = p + q + 1; omega) ≫
        (K.total (ComplexShape.down ℕ)).d (p + q + 1) (p + q) ≫
        horizontalTotalTopProjection K p q =
      ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
  change K.ιTotal (ComplexShape.down ℕ) p (q + 1) (p + q + 1)
      (by change p + (q + 1) = p + q + 1; omega) ≫
      (K.D₁ (ComplexShape.down ℕ) (p + q + 1) (p + q) +
        K.D₂ (ComplexShape.down ℕ) (p + q + 1) (p + q)) ≫
      horizontalTotalTopProjection K p q = _
  simp only [Preadditive.comp_add, Preadditive.add_comp,
    K.ι_D₁_assoc, K.ι_D₂_assoc]
  rw [d₁_horizontalTotalTopProjection_of_le K p q p (q + 1) (by omega) le_rfl,
    d₂_horizontalTotalTopProjection_top K p q, zero_add]

omit [HasZeroObject C] in
/-- The projected total boundary of a lower-column summand.

A total summand with first index below `p` has zero boundary component after projection to
`(p,q)`. -/
theorem ιTotal_d_horizontalTotalTopProjection_of_lt
    (p q a b : ℕ) (htotal : a + b = p + q + 1) (ha : a < p) :
    K.ιTotal (ComplexShape.down ℕ) a b (p + q + 1) htotal ≫
        (K.total (ComplexShape.down ℕ)).d (p + q + 1) (p + q) ≫
        horizontalTotalTopProjection K p q = 0 := by
  change K.ιTotal (ComplexShape.down ℕ) a b (p + q + 1) htotal ≫
      (K.D₁ (ComplexShape.down ℕ) (p + q + 1) (p + q) +
        K.D₂ (ComplexShape.down ℕ) (p + q + 1) (p + q)) ≫
      horizontalTotalTopProjection K p q = 0
  simp only [Preadditive.comp_add, Preadditive.add_comp,
    K.ι_D₁_assoc, K.ι_D₂_assoc]
  rw [d₁_horizontalTotalTopProjection_of_le K p q a b htotal ha.le,
    d₂_horizontalTotalTopProjection_of_lt K p q a b htotal ha, zero_add]

/-- The filtered top-column differential identity.

The finite-stage boundary followed by top projection equals the previous top projection
followed by the vertical boundary with sign `ε₂(p,q+1)`. -/
theorem horizontalFilteredTotalD_topProjection (p q : ℕ) :
    horizontalFilteredTotalD K p (p + q + 1) (p + q) ≫
        horizontalFilteredTopProjection K p q =
      horizontalFilteredTopProjection K p (q + 1) ≫
        (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q) := by
  have hfactor := horizontalFilteredTotalToTotal_totalTopProjection K p q
  have hD := horizontalFilteredTotalD_toTotal K p (p + q)
  have hglobal :
      horizontalFilteredTotalD K p (p + q + 1) (p + q) ≫
          horizontalFilteredTopProjection K p q =
        horizontalFilteredTotalToTotal K p (p + q + 1) ≫
          (K.total (ComplexShape.down ℕ)).d (p + q + 1) (p + q) ≫
          horizontalTotalTopProjection K p q := by
    rw [← hfactor, ← Category.assoc, hD, Category.assoc]
  apply horizontalFilteredTotal_hom_ext K p (p + q + 1)
  rintro ⟨⟨⟨a, b⟩, hab⟩, ha⟩
  change a ≤ p at ha
  let idx : DownNatHorizontalFilteredFiber (p + q + 1) p := ⟨⟨(a, b), hab⟩, ha⟩
  calc
    horizontalFilteredTotalι K p (p + q + 1) idx ≫
        (horizontalFilteredTotalD K p (p + q + 1) (p + q) ≫
          horizontalFilteredTopProjection K p q) =
      K.ιTotal (ComplexShape.down ℕ) a b (p + q + 1) hab ≫
        (K.total (ComplexShape.down ℕ)).d (p + q + 1) (p + q) ≫
          horizontalTotalTopProjection K p q := by
      rw [hglobal, ← Category.assoc, horizontalFilteredTotalι_toTotal]
    _ = horizontalFilteredTotalι K p (p + q + 1) idx ≫
        (horizontalFilteredTopProjection K p (q + 1) ≫
          (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q)) := by
      by_cases hap : a = p
      · subst a
        have hb : b = q + 1 := by
          change p + b = p + q + 1 at hab
          omega
        subst b
        have hproj := congrArg (fun f => f ≫
          (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q))
          (horizontalFilteredTopι_topProjection K p (q + 1))
        simp only [horizontalFilteredTopIndex, Category.id_comp, Category.assoc] at hproj
        simpa only [idx, horizontalFilteredTopIndex, Category.assoc] using
          (ιTotal_d_horizontalTotalTopProjection_top K p q).trans hproj.symm
      · have hlt : a < p := by omega
        have hproj := congrArg (fun f => f ≫
          (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q))
          (horizontalFilteredTotalι_topProjection_of_lt K p (q + 1) idx hlt)
        simp only [zero_comp, Category.assoc] at hproj
        exact (ιTotal_d_horizontalTotalTopProjection_of_lt K p q a b hab hlt).trans
          hproj.symm

end HomologicalComplex₂

end
