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


public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.Restriction

/-!
# First-page homology transition coordinates

Neighboring bidegrees and integer filtration cuts frame the transition from the first
page to the second page. The framed homology data supplies the coordinate maps and the
zero-column inverse representative formula, including negative cuts at column zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

open PartialTotalSecondPageInternal

namespace PartialTotalFirstPageChoice

/- Page-one transition HomologyData -/


/-- Filtration cuts and degrees for the first-page homology transition.

At natural `(p, q)`, this data specifies the neighboring first-page bidegrees, six filtration
cuts for pages one and two, and three consecutive cochain degrees. The identities identify the
cuts with `p - 2`, `p - 1`, `p - 1`, `p`, `p`, and `p + 1`, and the middle degree with `-p -
q`, retaining integer indices at column zero. -/
structure PageTransitionIndex
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) : Type where
  /-- Incoming bidegree for the first-page transition.

A bidegree identified by `hpq` with the predecessor of `(p, q)` for the shape `(-1, 0)`,
namely the source of the incoming horizontal arrow. -/
  pqPrev : ℕ × ℕ
  /-- Outgoing bidegree for the first-page transition.

A bidegree identified by `hpq'` with the successor of `(p, q)` for the shape `(-1, 0)`. At
column zero this successor index stays at `(0, q)`. -/
  pqNext : ℕ × ℕ
/-- Incoming-index equality for the first-page transition.

The stored incoming bidegree equals `(ComplexShape.spectralSequenceNat ⟨-1, 0⟩).prev (p, q)`. -/
  hpq :
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).prev (p, q) = pqPrev
/-- Outgoing-index equality for the first-page transition.

The stored outgoing bidegree equals `(ComplexShape.spectralSequenceNat ⟨-1, 0⟩).next (p, q)`. -/
  hpq' :
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).next (p, q) = pqNext
  /-- Outer lower cut on page two.

The lower outer filtration cut, identified by `hi₀'` with `core.i₀ 2 (p, q)`. It is the
integer `p - 2`, interpreted in `EInt`. -/
  i₀' : EInt
  /-- Outer lower cut on page one.

The lower outer filtration cut, identified by `hi₀` with `core.i₀ 1 (p, q)`. It is the integer
`p - 1`, interpreted in `EInt`. -/
  i₀ : EInt
  /-- Lower middle cut shared by the first two pages.

The middle cut identified by `hi₁` with `core.i₁ (p, q)`, namely the integer `p - 1` in
`EInt`. -/
  i₁ : EInt
  /-- Upper middle cut shared by the first two pages.

The middle cut identified by `hi₂` with `core.i₂ (p, q)`, namely the integer `p` in `EInt`. -/
  i₂ : EInt
  /-- Outer upper cut on page one.

The upper outer filtration cut, identified by `hi₃` with `core.i₃ 1 (p, q)`, namely the
integer `p` in `EInt`. -/
  i₃ : EInt
  /-- Outer upper cut on page two.

The upper outer filtration cut, identified by `hi₃'` with `core.i₃ 2 (p, q)`, namely the
integer `p + 1` in `EInt`. -/
  i₃' : EInt
  /-- Lower neighboring cochain degree for the page transition.

The cochain degree satisfying `n₀ + 1 = n₁`. Since the middle degree is `-p - q`, this degree
is `-p - q - 1`. -/
  n₀ : ℤ
  /-- Middle cochain degree for the page transition.

The degree identified by `hn` with `core.deg (p, q)`, namely `-p - q`. -/
  n₁ : ℤ
  /-- Upper neighboring cochain degree for the page transition.

The cochain degree satisfying `n₁ + 1 = n₂`, hence `-p - q + 1`. -/
  n₂ : ℤ
/-- Identification of the page-two lower outer cut.

The cut `i₀'` equals `core.i₀ 2 (p, q) χ.pageTwoBound`, so it is the integer `p - 2` in
`EInt`. -/
  hi₀' : i₀' = (core).i₀ 2 (p, q) χ.pageTwoBound
/-- Identification of the page-one lower outer cut.

The cut `i₀` equals `core.i₀ 1 (p, q) χ.pageOneBound`, so it is the integer `p - 1` in `EInt`. -/
  hi₀ : i₀ = (core).i₀ 1 (p, q) χ.pageOneBound
/-- Identification of the lower middle cut.

The cut `i₁` equals `core.i₁ (p, q)`, which is the integer `p - 1` in `EInt`. -/
  hi₁ : i₁ = (core).i₁ (p, q)
/-- Identification of the upper middle cut.

The cut `i₂` equals `core.i₂ (p, q)`, which is the integer `p` in `EInt`. -/
  hi₂ : i₂ = (core).i₂ (p, q)
/-- Identification of the page-one upper outer cut.

The cut `i₃` equals `core.i₃ 1 (p, q) χ.pageOneBound`, which is the integer `p` in `EInt`. -/
  hi₃ : i₃ = (core).i₃ 1 (p, q) χ.pageOneBound
/-- Identification of the page-two upper outer cut.

The cut `i₃'` equals `core.i₃ 2 (p, q) χ.pageTwoBound`, which is the integer `p + 1` in
`EInt`. -/
  hi₃' : i₃' = (core).i₃ 2 (p, q) χ.pageTwoBound
/-- Identification of the page-transition middle degree.

The stored middle degree satisfies `n₁ = core.deg (p, q) = -p - q`. -/
  hn : n₁ = (core).deg (p, q)
/-- Consecutiveness of the lower and middle transition degrees.

The lower and middle cochain degrees satisfy `n₀ + 1 = n₁`. -/
  hn₁ : n₀ + 1 = n₁
/-- Consecutiveness of the middle and upper transition degrees.

The middle and upper cochain degrees satisfy `n₁ + 1 = n₂`. -/
  hn₂ : n₁ + 1 = n₂
/-- Bottom bound for the page-two lower outer cut.

The bottom extended-integer index satisfies `⊥ ≤ i₀'`. -/
  hiBot₀' : (⊥ : EInt) ≤ i₀'
/-- Page-two lower outer cut precedes the lower middle cut.

The page-transition cuts satisfy `i₀' ≤ i₁`, giving the interval from integer `p - 2` to `p -
1`. -/
  hi₀'₁ : i₀' ≤ i₁
/-- Lower outer cut expands from page one to page two.

The lower outer cuts satisfy `i₀' ≤ i₀`, comparing the page-two cut `p - 2` with the page-one
cut `p - 1`. -/
  hi₀'₀ : i₀' ≤ i₀
/-- Page-one lower outer cut precedes its middle cut.

The page-transition cuts satisfy `i₀ ≤ i₁`; both are identified with integer `p - 1`. -/
  hi₀₁ : i₀ ≤ i₁
/-- Ordering of the shared middle cuts.

The shared middle cuts satisfy `i₁ ≤ i₂`, giving the interval from integer `p - 1` to `p`. -/
  hi₁₂ : i₁ ≤ i₂
/-- Page-one upper middle cut precedes its outer cut.

The page-transition cuts satisfy `i₂ ≤ i₃`; both are identified with integer `p`. -/
  hi₂₃ : i₂ ≤ i₃
/-- Upper middle cut precedes the page-two outer cut.

The page-transition cuts satisfy `i₂ ≤ i₃'`, giving the interval from integer `p` to `p + 1`. -/
  hi₂₃' : i₂ ≤ i₃'
/-- Upper outer cut expands from page one to page two.

The upper outer cuts satisfy `i₃ ≤ i₃'`, comparing the page-one cut `p` with the page-two cut
`p + 1`. -/
  hi₃₃' : i₃ ≤ i₃'
/-- Bottom bound for the lower middle cut.

The bottom extended-integer index satisfies `⊥ ≤ i₁`. -/
  hiBot₁ : (⊥ : EInt) ≤ i₁
/-- Top bound for the page-two upper outer cut.

The page-two upper outer cut satisfies `i₃' ≤ ⊤`. -/
  hi₃'Top : i₃' ≤ (⊤ : EInt)

/-- Canonical integer cuts for the first-page transition.

For natural `p` and `q`, choose the neighboring bidegrees from the first-page shape, the six
cuts `p - 2`, `p - 1`, `p - 1`, `p`, `p`, `p + 1` in `EInt`, and degrees `-p - q - 1`, `-p -
q`, `-p - q + 1`. Their ordering and core identities give `χ.PageTransitionIndex p q`. -/
noncomputable def pageTransitionIndex
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.PageTransitionIndex p q := by
  let c₁ := ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩
  let pq : ℕ × ℕ := (p, q)
  let i₀' : EInt := (((p : ℤ) - 2 : ℤ) : EInt)
  let i₀ : EInt := (((p : ℤ) - 1 : ℤ) : EInt)
  let i₁ : EInt := (((p : ℤ) - 1 : ℤ) : EInt)
  let i₂ : EInt := ((p : ℤ) : EInt)
  let i₃ : EInt := ((p : ℤ) : EInt)
  let i₃' : EInt := (((p : ℤ) + 1 : ℤ) : EInt)
  let n₀ : ℤ := -(p : ℤ) - (q : ℤ) - 1
  let n₁ : ℤ := -(p : ℤ) - (q : ℤ)
  let n₂ : ℤ := -(p : ℤ) - (q : ℤ) + 1
  refine
    { pqPrev := c₁.prev pq
      pqNext := c₁.next pq
      hpq := rfl
      hpq' := rfl
      i₀' := i₀'
      i₀ := i₀
      i₁ := i₁
      i₂ := i₂
      i₃ := i₃
      i₃' := i₃'
      n₀ := n₀
      n₁ := n₁
      n₂ := n₂
      hi₀' := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₀]
      hi₀ := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₀]
      hi₁ := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₁]
      hi₂ := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₂]
      hi₃ := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₃]
        dsimp only [i₃, pq]
        congr 1
        omega
      hi₃' := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₃]
        dsimp only [i₃', pq]
        congr 1
        omega
      hn := by
        rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
      hn₁ := by omega
      hn₂ := by omega
      hiBot₀' := bot_le
      hi₀'₁ := by
        dsimp only [i₀', i₁]
        simp only [WithBotTop.coe_le_coe]
        omega
      hi₀'₀ := by
        dsimp only [i₀', i₀]
        simp only [WithBotTop.coe_le_coe]
        omega
      hi₀₁ := by
        dsimp only [i₀, i₁]
        simp only [WithBotTop.coe_le_coe]
        rfl
      hi₁₂ := by
        dsimp only [i₁, i₂]
        simp only [WithBotTop.coe_le_coe]
        omega
      hi₂₃ := by
        dsimp only [i₂, i₃]
        simp only [WithBotTop.coe_le_coe]
        rfl
      hi₂₃' := by
        dsimp only [i₂, i₃']
        simp only [WithBotTop.coe_le_coe]
        omega
      hi₃₃' := by
        dsimp only [i₃, i₃']
        simp only [WithBotTop.coe_le_coe]
        omega
      hiBot₁ := bot_le
      hi₃'Top := le_top }

/-- Homology data for the chosen first-page differential.

Using the neighboring bidegrees and integer cuts in `χ.pageTransitionIndex p q`, the spectral
object supplies homology data for the short complex of first-page objects around `(p, q)`. Its
homology coordinate is shared with page two. -/
noncomputable def pageOneHomologyData
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    (χ.pageOne.sc' η.pqPrev (p, q) η.pqNext).HomologyData := by
  let Y := B.partialTotalSpectralObject
  let η := χ.pageTransitionIndex p q
  exact Y.spectralSequenceHomologyData core
    1 2 χ.pageOneToTwo χ.pageOneBound
    η.pqPrev (p, q) η.pqNext η.hpq η.hpq'
    η.i₀' η.i₀ η.i₁ η.i₂ η.i₃ η.i₃'
    η.hi₀' η.hi₀ η.hi₁ η.hi₂ η.hi₃ η.hi₃'
    η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Cycle inclusion in the chosen page-transition homology data.

For `η = χ.pageTransitionIndex p q`, the left inclusion in the homology data is the spectral
object's `mapFourδ₁Toδ₀'` on the lower five cuts, followed by the inverse page-one interval
coordinate. The three degrees are `η.n₀`, `η.n₁`, and `η.n₂`. -/
@[reassoc]
theorem pageOneHomologyData_left_i
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    (χ.pageOneHomologyData p q).left.i =
      B.partialTotalSpectralObject.mapFourδ₁Toδ₀'
          η.i₀' η.i₀ η.i₁ η.i₂ η.i₃
          η.hi₀'₀ η.hi₀₁ η.hi₁₂ η.hi₂₃
          η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂ ≫
        (CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
          B.partialTotalSpectralObject core 1 χ.pageOneBound (p, q)
          η.i₀ η.i₁ η.i₂ η.i₃
          η.hi₀ η.hi₁ η.hi₂ η.hi₃
          η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂).inv := by
  let Y := B.partialTotalSpectralObject
  let η := χ.pageTransitionIndex p q
  exact
    CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologyData_left_i
      Y core 1 2 χ.pageOneToTwo χ.pageOneBound
      η.pqPrev (p, q) η.pqNext η.hpq η.hpq'
      η.i₀' η.i₀ η.i₁ η.i₂ η.i₃ η.i₃'
      η.hi₀' η.hi₀ η.hi₁ η.hi₂ η.hi₃ η.hi₃'
      η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Homology projection in the chosen page-transition data.

For `η = χ.pageTransitionIndex p q`, the left projection in the homology data is the spectral
object's `mapFourδ₄Toδ₃'` on cuts `η.i₀'`, `η.i₁`, `η.i₂`, `η.i₃`, and `η.i₃'`, in the three
consecutive cochain degrees. -/
@[reassoc]
theorem pageOneHomologyData_left_π
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    (χ.pageOneHomologyData p q).left.π =
      B.partialTotalSpectralObject.mapFourδ₄Toδ₃'
        η.i₀' η.i₁ η.i₂ η.i₃ η.i₃'
        η.hi₀'₁ η.hi₁₂ η.hi₂₃ η.hi₃₃'
        η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂ := by
  let Y := B.partialTotalSpectralObject
  let η := χ.pageTransitionIndex p q
  exact
    CategoryTheory.Abelian.SpectralObject.spectralSequenceHomologyData_left_π
      Y core 1 2 χ.pageOneToTwo χ.pageOneBound
      η.pqPrev (p, q) η.pqNext η.hpq η.hpq'
      η.i₀' η.i₀ η.i₁ η.i₂ η.i₃ η.i₃'
      η.hi₀' η.hi₀ η.hi₁ η.hi₂ η.hi₃ η.hi₃'
      η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂

/- Common page-one and page-two coordinates -/


/-- Common homology object for the chosen first two pages.

For natural `p` and `q`, this is the homology object `(χ.pageOneHomologyData p q).left.H`. It
is the common coordinate for first-page homology and the second-page object at `(p, q)`. -/
noncomputable abbrev pageTwoCoordinate
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) : C :=
  (χ.pageOneHomologyData p q).left.H

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Chosen second-page object as the common homology coordinate.

The second-page object `χ.pageTwo.X (p, q)` is isomorphic to `χ.pageTwoCoordinate p q`. Its
spectral interval uses the lower outer cut `i₀'`, middle cuts `i₁` and `i₂`, and upper outer
cut `i₃'` from the transition data. -/
noncomputable def pageTwoCoordinateIso
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.pageTwo.X (p, q) ≅ χ.pageTwoCoordinate p q := by
  let η := χ.pageTransitionIndex p q
  exact
    CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
      B.partialTotalSpectralObject core 2 χ.pageTwoBound (p, q)
      η.i₀' η.i₁ η.i₂ η.i₃'
      η.hi₀' η.hi₁ η.hi₂ η.hi₃'
      η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Four-cut second-page interval as the chosen homology coordinate.

With `η = χ.pageTransitionIndex p q`, the spectral object's `E` on intervals `η.i₀' ⟶ η.i₁ ⟶
η.i₂ ⟶ η.i₃'` and degrees `η.n₀`, `η.n₁`, `η.n₂` is isomorphic to `χ.pageTwoCoordinate p q`. -/
noncomputable def pageTwoRawCoordinateIso
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    let η := χ.pageTransitionIndex p q
    B.partialTotalSpectralObject.E
        (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃')
        η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂ ≅
      χ.pageTwoCoordinate p q := by
  let η := χ.pageTransitionIndex p q
  let ePage₂ :
      χ.pageTwo.X (p, q) ≅
        B.partialTotalSpectralObject.E
          (homOfLE η.hi₀'₁) (homOfLE η.hi₁₂) (homOfLE η.hi₂₃')
          η.n₀ η.n₁ η.n₂ η.hn₁ η.hn₂ :=
    CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
      B.partialTotalSpectralObject core 2 χ.pageTwoBound (p, q)
      η.i₀' η.i₁ η.i₂ η.i₃'
      η.hi₀' η.hi₁ η.hi₂ η.hi₃'
      η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂
  exact ePage₂.symm ≪≫ χ.pageTwoCoordinateIso p q

/-- Chosen first-page homology as the common coordinate.

The homology of `χ.pageOne` at `(p, q)` is isomorphic to `χ.pageTwoCoordinate p q`. First
identify it with homology of the neighboring short complex, then use the spectral-object
homology data. -/
noncomputable def pageOneHomologyCoordinateIso
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.pageOne.homology (p, q) ≅ χ.pageTwoCoordinate p q := by
  let η := χ.pageTransitionIndex p q
  exact
    χ.pageOne.homologyIsoSc'
        η.pqPrev (p, q) η.pqNext η.hpq η.hpq' ≪≫
      (χ.pageOneHomologyData p q).left.homologyIso

/-- Chosen first-page homology identifies with page two.

For natural `p` and `q`, the isomorphism `χ.pageOne.homology (p, q) ≅ χ.pageTwo.X (p, q)` is
obtained by composing the first-page homology coordinate with the inverse second-page
coordinate. -/
noncomputable def pageOneTwoIso
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.pageOne.homology (p, q) ≅ χ.pageTwo.X (p, q) :=
  χ.pageOneHomologyCoordinateIso p q ≪≫
    (χ.pageTwoCoordinateIso p q).symm

/-- Chosen zero-column transition respects its common homology object.

At `(0, q)`, the chosen first-page-to-second-page map followed by `χ.pageTwoCoordinateIso 0 q`
equals `χ.pageOneHomologyCoordinateIso 0 q` on forward morphisms. -/
@[reassoc]
theorem pageOneTwoIso_zero_hom_comp_pageTwoCoordinateIso_hom
    (χ : PartialTotalFirstPageChoice B) (q : ℕ) :
    (χ.pageOneTwoIso 0 q).hom ≫
        (χ.pageTwoCoordinateIso 0 q).hom =
      (χ.pageOneHomologyCoordinateIso 0 q).hom := by
  change
    ((χ.pageOneHomologyCoordinateIso 0 q).hom ≫
        (χ.pageTwoCoordinateIso 0 q).inv) ≫
          (χ.pageTwoCoordinateIso 0 q).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/- Page-two vertical-homology identification and representative -/


/-- Chosen second page as iterated vertical and horizontal homology.

For natural `p` and `q`, the chosen second-page object `χ.pageTwo.X (p, q)` is isomorphic to
`H_p(B.verticalHomologyComplex q)`. The isomorphism uses the inverse page transition, inverse
row-restriction homology coordinate, and the homology map of `χ.verticalHomologyIso q`. -/
noncomputable def secondPageVerticalHomologyIso
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.pageTwo.X (p, q) ≅
      (B.verticalHomologyComplex q).homology p :=
  (χ.pageOneTwoIso p q).symm ≪≫
    (χ.restrictionHomologyIso (χ.restrictionIndex p q)).symm ≪≫
    HomologicalComplex.homologyMapIso (χ.verticalHomologyIso q) p

/-- Zero-column representative of the inverse iterated-homology coordinate.

In horizontal degree zero, project `B.verticalHomologyComplex q` to its zeroth homology
through opcycles, then apply the inverse second-page coordinate. The same map is obtained by
the inverse component `χ.componentIso q 0`, the corresponding row-restriction projection to
zeroth homology, its homology coordinate in the first page, and the page-one-to-page-two map. -/
theorem secondPageVerticalHomologyIso_inv_representation_zero
    (χ : PartialTotalFirstPageChoice B) (q : ℕ) :
    (B.verticalHomologyComplex q).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀
          (B.verticalHomologyComplex q)).inv ≫
        (χ.secondPageVerticalHomologyIso 0 q).inv =
      (χ.componentIso q 0).inv ≫
        (χ.rowRestriction q).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀
          (χ.rowRestriction q)).inv ≫
        (χ.restrictionHomologyIso
          (χ.restrictionIndex 0 q)).hom ≫
        (χ.pageOneTwoIso 0 q).hom := by
  have hData :
      χ.secondPageVerticalHomologyIso 0 q =
        (χ.pageOneTwoIso 0 q).symm ≪≫
          (χ.restrictionHomologyIso
            (χ.restrictionIndex 0 q)).symm ≪≫
          HomologicalComplex.homologyMapIso
            (χ.verticalHomologyIso q) 0 := by
    rfl
  rw [hData]
  simp only [Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMapIso_inv, Category.assoc]
  rw [ChainComplex.isoHomologyι₀_inv_naturality_assoc]
  rw [HomologicalComplex.p_opcyclesMap_assoc]
  rw [χ.verticalHomologyIso_inv_f_zero q]
  rfl


end PartialTotalFirstPageChoice

end HomologicalComplex₂

end
