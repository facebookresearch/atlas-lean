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


public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.Coordinates

/-!
# First-page restrictions and representatives

Restrict a partial-total first page to a fixed vertical degree. The restriction maps,
cycle and homology projections, and signed-row comparison determine its vertical-homology
coordinate and its degree-zero representative.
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

/-- Lower-bound data for the first two spectral pages.

For a first-quadrant bicomplex `B`, this proposition records the integer bound `1 ≤ 1` used to
define its first page. The bound for page two and the transition equality `1 + 1 = 2` are
derived from this data. -/
structure PartialTotalFirstPageChoice
    (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) : Prop where
/-- Integer lower bound for page one.

The first-page choice contains the inequality `(1 : ℤ) ≤ 1`, which supplies the lower bound in
the spectral-sequence page construction. -/
  pageOneBound : (1 : ℤ) ≤ 1

/-- Canonical lower-bound data for page one.

Every first-quadrant bicomplex has a first-page choice, since `(1 : ℤ) ≤ 1`. -/
theorem partialTotalFirstPageChoice :
    PartialTotalFirstPageChoice B :=
  { pageOneBound := by omega }

namespace PartialTotalFirstPageChoice

variable {B}

/-- Successor equality for the first two pages.

For a first-page choice `χ`, the page indices satisfy `(1 : ℤ) + 1 = 2`. This equality is used
in the homology data for the transition. -/
theorem pageOneToTwo (χ : PartialTotalFirstPageChoice B) :
    (1 : ℤ) + 1 = 2 := by
  have hχ := χ.pageOneBound
  omega

/-- Integer lower bound for page two.

The first-page lower-bound data gives `(1 : ℤ) ≤ 2`, the bound used to define the second page. -/
theorem pageTwoBound (χ : PartialTotalFirstPageChoice B) : (1 : ℤ) ≤ 2 :=
  χ.pageOneBound.trans (by omega)

/-- First page with differential of bidegree minus one zero.

For a first-page choice `χ`, this is the page-one complex of the partial-total spectral
sequence, with shape `(-1, 0)` and lower bound `χ.pageOneBound`. -/
noncomputable abbrev pageOne (χ : PartialTotalFirstPageChoice B) :
    HomologicalComplex C
      (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩) :=
  (B.partialTotalSpectralObject.spectralSequence core).page
    1 χ.pageOneBound

/-- Second page with differential of bidegree minus two one.

For a first-page choice `χ`, this is the page-two complex of the partial-total spectral
sequence, with shape `(-2, 1)` and lower bound `χ.pageTwoBound`. -/
noncomputable abbrev pageTwo (χ : PartialTotalFirstPageChoice B) :
    HomologicalComplex C
      (ComplexShape.spectralSequenceNat ⟨(-2 : ℤ), 1⟩) :=
  (B.partialTotalSpectralObject.spectralSequence core).page
    2 χ.pageTwoBound

/-- Horizontal chain complex at fixed first-page vertical degree.

Restrict `χ.pageOne` along the embedding `p ↦ (p, q)`. This gives a natural-index chain
complex containing the first-page objects and horizontal differentials at vertical degree `q`. -/
noncomputable abbrev rowRestriction
    (χ : PartialTotalFirstPageChoice B) (q : ℕ) : ChainComplex C ℕ :=
  χ.pageOne.restriction (partialTotalFirstPageRowEmbedding q)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- First-page core coordinate with a specified lower cut.

Let `k = core.i₁ (p, q)` and let `n₀ + 1 = core.deg (p, q)` and `core.deg (p, q) + 1 = n₂`.
These indices give an isomorphism from `χ.pageOne.X (p, q)` to the spectral homology of `k ⟶
core.i₂ (p, q)` in the core degree. -/
noncomputable def firstPageCoreIsoAtOfCut
    (χ : PartialTotalFirstPageChoice B)
    (p q : ℕ) (k : EInt)
    (hk : k = (core).i₁ (p, q))
    (n₀ n₂ : ℤ)
    (hn₀ : n₀ + 1 = (core).deg (p, q))
    (hn₂ : (core).deg (p, q) + 1 = n₂) :
    χ.pageOne.X (p, q) ≅
      (B.partialTotalSpectralObject.H ((core).deg (p, q))).obj
        (ComposableArrows.mk₁
          (homOfLE ((core).le₁₂' (p, q) hk rfl))) :=
  let Y := B.partialTotalSpectralObject
  CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
      Y core 1 χ.pageOneBound (p, q)
      k k ((core).i₂ (p, q)) ((core).i₂ (p, q))
      (by rw [hk, ← (core).hi₀₁]) hk rfl
      (by rw [(core).hi₂₃])
      n₀ ((core).deg (p, q)) n₂ rfl hn₀ hn₂ ≪≫
    Y.EIsoH
      (homOfLE ((core).le₁₂' (p, q) hk rfl))
      n₀ ((core).deg (p, q)) n₂ hn₀ hn₂

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Specified-cut core coordinate factors through spectral homology.

With the lower cut and neighboring cochain degrees specified, `χ.firstPageCoreIsoAtOfCut` is
the page interval-coordinate isomorphism followed by the spectral object's `EIsoH` for the
coincident outer and middle cuts on page one. -/
theorem firstPageCoreIsoAtOfCut_eq
    (χ : PartialTotalFirstPageChoice B)
    (p q : ℕ) (k : EInt)
    (hk : k = (core).i₁ (p, q))
    (n₀ n₂ : ℤ)
    (hn₀ : n₀ + 1 = (core).deg (p, q))
    (hn₂ : (core).deg (p, q) + 1 = n₂) :
    let Y := B.partialTotalSpectralObject
    χ.firstPageCoreIsoAtOfCut p q k hk n₀ n₂ hn₀ hn₂ =
      (CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
          Y core 1 χ.pageOneBound (p, q)
          k k ((core).i₂ (p, q)) ((core).i₂ (p, q))
          (by rw [hk, ← (core).hi₀₁]) hk rfl
          (by rw [(core).hi₂₃])
          n₀ ((core).deg (p, q)) n₂ rfl hn₀ hn₂ ≪≫
        Y.EIsoH
          (homOfLE ((core).le₁₂' (p, q) hk rfl))
          n₀ ((core).deg (p, q)) n₂ hn₀ hn₂) :=
  rfl

/-- First-page coordinate in its adjacent core interval.

For natural `p` and `q`, the first-page object `χ.pageOne.X (p, q)` is isomorphic to spectral
homology of `core.i₁ (p, q) ⟶ core.i₂ (p, q)` in degree `core.deg (p, q) = -p - q`. The
neighboring degrees are chosen as this degree minus and plus one. -/
noncomputable def firstPageCoreIsoAt
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.pageOne.X (p, q) ≅
      (B.partialTotalSpectralObject.H ((core).deg (p, q))).obj
        (ComposableArrows.mk₁ (homOfLE ((core).le₁₂ (p, q)))) :=
  χ.firstPageCoreIsoAtOfCut p q
    ((core).i₁ (p, q)) rfl
    ((core).deg (p, q) - 1)
    ((core).deg (p, q) + 1)
    (by omega) rfl

/-- Chosen first-page object in a specified total-row homology degree.

For `p + q = n`, the first-page object `χ.pageOne.X (p, q)` is isomorphic to `H_n(B.totalRow
p)`. This is the core interval-coordinate isomorphism followed by the partial-total step and
signed-row homology isomorphisms. -/
noncomputable def firstPageRowIsoAt
    (χ : PartialTotalFirstPageChoice B)
    (p q n : ℕ) (h : p + q = n) :
    χ.pageOne.X (p, q) ≅ (B.totalRow p).homology n :=
  χ.firstPageCoreIsoAt p q ≪≫
    B.partialTotalSpectralObjectHStepIso p q ≪≫
    B.partialTotalStepE₁HomologyIsoAt p q n h

/-- Neighbor identities for restriction of the first page.

At `(p, q)`, this proposition records the equality of the restricted middle index with `(p,
q)` and the compatibility of predecessor and successor indices under the row embedding. These
identities determine restriction coordinates for objects, cycles, and homology. -/
structure RestrictionIndex
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) : Prop where
/-- Middle-index identity for first-page row restriction.

For natural `p` and `q`, the row embedding in vertical degree `q` sends `p` to `(p, q)`. -/
  hMid : (partialTotalFirstPageRowEmbedding q).f p = (p, q)
/-- Incoming-neighbor identity for first-page row restriction.

The predecessor of `(p, q)` in the first-page shape `(-1, 0)` equals the row embedding of the
predecessor of `p` in the natural homological chain shape. Both represent the incoming
horizontal degree `p + 1`. -/
  hPrev :
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).prev (p, q) =
      (partialTotalFirstPageRowEmbedding q).f
        ((ComplexShape.down ℕ).prev p)
/-- Outgoing-neighbor identity for first-page row restriction.

The successor of `(p, q)` in the first-page shape `(-1, 0)` equals the row embedding of the
successor of `p` in the natural homological chain shape. At `p = 0`, both successor indices
stay at the same index because there is no outgoing horizontal arrow. -/
  hNext :
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).next (p, q) =
      (partialTotalFirstPageRowEmbedding q).f
        ((ComplexShape.down ℕ).next p)

/-- Canonical neighbor identities for first-page row restriction.

The fixed-row embedding satisfies the middle, predecessor, and successor identities at every
natural bidegree `(p, q)`. These give `χ.RestrictionIndex p q`. -/
theorem restrictionIndex
    (χ : PartialTotalFirstPageChoice B) (p q : ℕ) :
    χ.RestrictionIndex p q := by
  refine ⟨partialTotalFirstPageRowEmbedding_f p q, ?_, ?_⟩
  · apply (ComplexShape.spectralSequenceNat
      ⟨(-1 : ℤ), 0⟩).prev_eq'
    exact (partialTotalFirstPageRowEmbedding q).rel (by
      change p + 1 = (ComplexShape.down ℕ).prev p
      simp)
  · rcases p with _ | p
    · simp only [ChainComplex.next_nat_zero]
      apply (ComplexShape.spectralSequenceNat
        ⟨(-1 : ℤ), 0⟩).next_eq_self'
      intro z hz
      have hfst : (0 : ℤ) + (-1 : ℤ) = z.1 :=
        ((ComplexShape.spectralSequenceNat_rel_iff
          ⟨(-1 : ℤ), 0⟩ (0, q) z).mp hz).1
      omega
    · exact (ComplexShape.spectralSequenceNat
        ⟨(-1 : ℤ), 0⟩).next_eq'
          ((partialTotalFirstPageRowEmbedding q).rel (by
            simp only [ChainComplex.next_nat_succ]
            rfl))

/-- Object coordinate of the chosen first-page row restriction.

For restriction-index data `ρ` at `(p, q)`, the degree-`p` object of `χ.rowRestriction q` is
isomorphic to `χ.pageOne.X (p, q)`, using the middle-index equality. -/
noncomputable def restrictionXIso
    (χ : PartialTotalFirstPageChoice B) {p q : ℕ}
    (ρ : χ.RestrictionIndex p q) :
    (χ.rowRestriction q).X p ≅ χ.pageOne.X (p, q) :=
  χ.pageOne.restrictionXIso
    (partialTotalFirstPageRowEmbedding q) ρ.hMid

/-- Cycles coordinate of the chosen first-page row restriction.

For restriction-index data `ρ` at `(p, q)`, the degree-`p` cycles of `χ.rowRestriction q` are
isomorphic to the first-page cycles at `(p, q)`, using the successor-index equality. -/
noncomputable def restrictionCyclesIso
    (χ : PartialTotalFirstPageChoice B) {p q : ℕ}
    (ρ : χ.RestrictionIndex p q) :
    (χ.rowRestriction q).cycles p ≅ χ.pageOne.cycles (p, q) :=
  χ.pageOne.restrictionCyclesIsoAt
    (partialTotalFirstPageRowEmbedding q) p ρ.hNext

/-- Homology coordinate of the chosen first-page row restriction.

For restriction-index data `ρ` at `(p, q)`, `H_p(χ.rowRestriction q)` is isomorphic to
`χ.pageOne.homology (p, q)`. The coordinate uses both neighboring-index identities. -/
noncomputable def restrictionHomologyIso
    (χ : PartialTotalFirstPageChoice B) {p q : ℕ}
    (ρ : χ.RestrictionIndex p q) :
    (χ.rowRestriction q).homology p ≅
      χ.pageOne.homology (p, q) :=
  χ.pageOne.restrictionHomologyIsoAt
    (partialTotalFirstPageRowEmbedding q) p ρ.hPrev ρ.hNext

/-- Chosen restriction cycles coordinate respects cycle inclusion.

The forward cycles coordinate followed by the first-page cycle inclusion equals the row-
restriction cycle inclusion followed by its object coordinate at `(p, q)`. -/
@[reassoc]
theorem restrictionCyclesIso_hom_iCycles
    (χ : PartialTotalFirstPageChoice B) {p q : ℕ}
    (ρ : χ.RestrictionIndex p q) :
    (χ.restrictionCyclesIso ρ).hom ≫
        χ.pageOne.iCycles (p, q) =
      (χ.rowRestriction q).iCycles p ≫
        (χ.restrictionXIso ρ).hom := by
  exact HomologicalComplex.restrictionCyclesIsoAt_hom_iCycles
    χ.pageOne (partialTotalFirstPageRowEmbedding q) p ρ.hNext

/-- Chosen restriction homology coordinate respects projection from cycles.

Project the cycles of `χ.rowRestriction q` to its degree-`p` homology and apply the
restriction homology coordinate. This equals the cycles coordinate followed by the first-page
projection to homology at `(p, q)`. -/
@[reassoc]
theorem homologyπ_restrictionHomologyIso_hom
    (χ : PartialTotalFirstPageChoice B) {p q : ℕ}
    (ρ : χ.RestrictionIndex p q) :
    (χ.rowRestriction q).homologyπ p ≫
        (χ.restrictionHomologyIso ρ).hom =
      (χ.restrictionCyclesIso ρ).hom ≫
        χ.pageOne.homologyπ (p, q) := by
  exact HomologicalComplex.homologyπ_restrictionHomologyIsoAt_hom
    χ.pageOne (partialTotalFirstPageRowEmbedding q) p ρ.hPrev ρ.hNext

/-- Chosen first-page row term as vertical homology.

For natural `q` and `p`, the degree-`p` object of `χ.rowRestriction q` is isomorphic to
`H_q(B.X p)`. The isomorphism combines the restriction object coordinate, the first-page row
homology coordinate in total degree `q + p`, and the signed-row homology comparison. -/
noncomputable def componentIso
    (χ : PartialTotalFirstPageChoice B) (q p : ℕ) :
    (χ.rowRestriction q).X p ≅ (B.X p).homology q :=
  χ.restrictionXIso (χ.restrictionIndex p q) ≪≫
    χ.firstPageRowIsoAt p q (q + p) (Nat.add_comm p q) ≪≫
    B.totalRowHomologyIsoAt p q (q + p) (Nat.add_comm p q)

/- Compatibility of the fixed-row comparison with differentials -/

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Chosen first-page row components respect the signed horizontal differential.

For a horizontal chain-shape arrow `i ⟶ j`, the component at `i` followed by the differential
of `B.signedVerticalHomologyComplex q` equals the row-restriction differential followed by the
component at `j`. The target differential contains the factor `ε(q)`. -/
theorem component_comm
    (χ : PartialTotalFirstPageChoice B)
    (q i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (χ.componentIso q i).hom ≫
        (B.signedVerticalHomologyComplex q).d i j =
      (χ.rowRestriction q).d i j ≫
        (χ.componentIso q j).hom := by
  change j + 1 = i at hij
  subst i
  let Y := B.partialTotalSpectralObject
  let P₁ := χ.pageOne
  let K := χ.rowRestriction q
  let m := j
  let NZero := q + m
  let NPlus := NZero + 1
  have hPlus : (m + 1) + q = NPlus := by
    dsimp only [NPlus, NZero, m]
    omega
  have hZero : m + q = NZero := Nat.add_comm m q
  let ePagePlus := χ.firstPageRowIsoAt (m + 1) q NPlus hPlus
  let ePageZero := χ.firstPageRowIsoAt m q NZero hZero
  let eRowPlus :
      (B.totalRow (m + 1)).homology NPlus ≅
        (B.signedVerticalHomologyComplex q).X (m + 1) :=
    B.totalRowHomologyIsoAt (m + 1) q NPlus hPlus
  let eRowZero :
      (B.totalRow m).homology NZero ≅
        (B.signedVerticalHomologyComplex q).X m :=
    B.totalRowHomologyIsoAt m q NZero hZero
  let dAt :
      (B.totalRow (m + 1)).homology NPlus ⟶
        (B.totalRow m).homology NZero :=
    ePagePlus.inv ≫ P₁.d (m + 1, q) (m, q) ≫ ePageZero.hom
  let eNat := ComplexShape.embeddingDownNat
  let νPlus : ℤ := -((NPlus : ℕ) : ℤ)
  let νZero : ℤ := -((NZero : ℕ) : ℤ)
  let S := B.partialTotalStepCochainShortComplex (m + 1)
  let T := B.partialTotalStepCochainShortComplex m
  let hS : S.ShortExact :=
    B.partialTotalStepCochainShortExact (m + 1)
  have hν : νPlus + 1 = νZero := by
    change -((NPlus : ℕ) : ℤ) + 1 = -((NZero : ℕ) : ℤ)
    omega
  let cAt :
      (B.totalRow (m + 1)).homology NPlus ⟶
        (B.totalRow m).homology NZero :=
    ((B.totalRow (m + 1)).extendHomologyIso eNat rfl).inv ≫
      (HomologicalComplex.homologyMapIso
        (B.partialTotalStepCochainX₃Iso (m + 1)) νPlus).inv ≫
      hS.δ νPlus νZero hν ≫
      (HomologicalComplex.homologyMapIso
        (B.partialTotalAdjacentStepCochainIso m) νZero).hom ≫
      HomologicalComplex.homologyMap T.g νZero ≫
      (HomologicalComplex.homologyMapIso
        (B.partialTotalStepCochainX₃Iso m) νZero).hom ≫
      ((B.totalRow m).extendHomologyIso eNat rfl).hom
  let rAtNat :
      (B.totalRow (m + 1)).homology NPlus ⟶
        (B.totalRow m).homology NZero :=
    ((B.totalRow (m + 1)).extendHomologyIso eNat rfl).inv ≫
      (HomologicalComplex.homologyFunctor C
        (ComplexShape.up ℤ) 0).shiftMap
          (B.partialTotalHorizontalRowShift m) νPlus νZero (by
            change 1 + -((NPlus : ℕ) : ℤ) = -((NZero : ℕ) : ℤ)
            omega) ≫
      ((B.totalRow m).extendHomologyIso eNat rfl).hom
  let rAt :
      (B.totalRow (m + 1)).homology NPlus ⟶
        (B.totalRow m).homology NZero :=
    ((B.totalRow (m + 1)).extendHomologyIso eNat rfl).inv ≫
      (HomologicalComplex.homologyFunctor C
        (ComplexShape.up ℤ) 0).shiftMap
          (B.partialTotalHorizontalRowShift m)
          (eNat.f NPlus) (eNat.f NZero) (by
            change 1 + -((NPlus : ℕ) : ℤ) = -((NZero : ℕ) : ℤ)
            omega) ≫
      ((B.totalRow m).extendHomologyIso eNat rfl).hom
  let n : ℤ := (core).deg (m + 1, q)
  let n' : ℤ := (core).deg (m, q)
  have hnn' : n + 1 = n' := by
    dsimp only [n, n',
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
    omega
  have hmid : (core).i₂ (m, q) = (core).i₁ (m + 1, q) := by
    change ((m : ℤ) : EInt) =
      ((((m + 1 : ℕ) : ℤ) - 1 : ℤ) : EInt)
    congr 1
    omega
  let fLeft := homOfLE ((core).le₁₂ (m, q))
  let fRight := homOfLE ((core).le₁₂' (m + 1, q) hmid rfl)
  have hPrev : (n - 1) + 1 = n := by omega
  have hNext : n' + 1 = n' + 1 := rfl
  let ePageSource := χ.firstPageCoreIsoAt (m + 1) q
  let ePageSourceCore := χ.firstPageCoreIsoAtOfCut
    (m + 1) q ((core).i₂ (m, q)) hmid
    (n - 1) n' hPrev hnn'
  let ePageSourceCoreX :=
    CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
      Y core 1 χ.pageOneBound (m + 1, q)
      ((core).i₂ (m, q)) ((core).i₂ (m, q))
      ((core).i₂ (m + 1, q)) ((core).i₂ (m + 1, q))
      (by rw [hmid, ← (core).hi₀₁]) hmid rfl
      (by rw [(core).hi₂₃])
      (n - 1) n n' rfl hPrev hnn'
  let ePageSourceCoreH := Y.EIsoH fRight (n - 1) n n' hPrev hnn'
  have hSourceFactors :
      ePageSourceCore.hom =
        ePageSourceCoreX.hom ≫ ePageSourceCoreH.hom := by
    have h := congrArg Iso.hom
      (χ.firstPageCoreIsoAtOfCut_eq
        (m + 1) q ((core).i₂ (m, q)) hmid
        (n - 1) n' hPrev hnn')
    change ePageSourceCore.hom =
      ePageSourceCoreX.hom ≫ ePageSourceCoreH.hom at h
    exact h
  let γIdx :
      ComposableArrows.mk₁
          (homOfLE (show (core).i₂ (m, q) ≤ (core).i₂ (m + 1, q) by
            change (((m : ℤ) : EInt) ≤ (((m + 1 : ℕ) : ℤ) : EInt))
            simp)) ≅
        ComposableArrows.mk₁
          (homOfLE ((core).le₁₂ (m + 1, q))) :=
    ComposableArrows.isoMk₁ (eqToIso hmid) (Iso.refl _)
  have hPageSource :
      ePageSource.inv ≫ ePageSourceCore.hom =
        (Y.H n).map γIdx.inv := by
    have hAux
        (k : EInt) (hk : k = (core).i₁ (m + 1, q))
        (n₂ : ℤ) (hn₂ : n + 1 = n₂) :
        let fK := homOfLE ((core).le₁₂' (m + 1, q) hk rfl)
        let γk :
            ComposableArrows.mk₁ fK ≅
              ComposableArrows.mk₁
                (homOfLE ((core).le₁₂ (m + 1, q))) :=
          ComposableArrows.isoMk₁ (eqToIso hk) (Iso.refl _)
        let ePageK := χ.firstPageCoreIsoAtOfCut
          (m + 1) q k hk (n - 1) n₂ hPrev hn₂
        ePageSource.inv ≫ ePageK.hom = (Y.H n).map γk.inv := by
      dsimp only
      subst k
      subst n₂
      dsimp only [ePageSource, firstPageCoreIsoAt]
      rw [Iso.inv_hom_id]
      rw [← (Y.H n).map_id]
      apply (Y.H n).congr_map
      subsingleton
    let γMid :
        ComposableArrows.mk₁
            (homOfLE ((core).le₁₂' (m + 1, q) hmid rfl)) ≅
          ComposableArrows.mk₁
            (homOfLE ((core).le₁₂ (m + 1, q))) :=
      ComposableArrows.isoMk₁ (eqToIso hmid) (Iso.refl _)
        (by subsingleton)
    calc
      _ = (Y.H n).map γMid.inv := by
        exact hAux ((core).i₂ (m, q)) hmid n' hnn'
      _ = (Y.H n).map γIdx.inv := by
        apply (Y.H n).congr_map
        apply ComposableArrows.hom_ext₁ <;> subsingleton
  let ePageTargetRaw := χ.firstPageCoreIsoAtOfCut
    m q ((core).i₁ (m, q)) rfl n (n' + 1) hnn' hNext
  let ePageTargetRawX :=
    CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageXIso
      Y core 1 χ.pageOneBound (m, q)
      ((core).i₁ (m, q)) ((core).i₁ (m, q))
      ((core).i₂ (m, q)) ((core).i₂ (m, q))
      (by rw [← (core).hi₀₁]) rfl rfl
      (by rw [(core).hi₂₃])
      n n' (n' + 1) rfl hnn' hNext
  let ePageTargetRawH := Y.EIsoH fLeft n n' (n' + 1) hnn' hNext
  have hTargetFactors :
      ePageTargetRaw.inv =
        ePageTargetRawH.inv ≫ ePageTargetRawX.inv := by
    have h := congrArg Iso.inv
      (χ.firstPageCoreIsoAtOfCut_eq
        m q ((core).i₁ (m, q)) rfl
        n (n' + 1) hnn' hNext)
    change ePageTargetRaw.inv =
      ePageTargetRawH.inv ≫ ePageTargetRawX.inv at h
    exact h
  let ePageTarget := χ.firstPageCoreIsoAt m q
  have hPageTarget :
      ePageTargetRaw.inv ≫ ePageTarget.hom = 𝟙 _ := by
    have hTargetCoordinate
        (n₀ : ℤ) (hn₀ : n₀ + 1 = n') :
        χ.firstPageCoreIsoAtOfCut
            m q ((core).i₁ (m, q)) rfl
            n₀ (n' + 1) hn₀ hNext =
          ePageTarget := by
      have h : n₀ = n' - 1 := by omega
      subst n₀
      dsimp only [ePageTarget, firstPageCoreIsoAt]
    have hTargetIso : ePageTargetRaw = ePageTarget :=
      hTargetCoordinate n hnn'
    have hInv : ePageTargetRaw.inv = ePageTarget.inv :=
      congrArg Iso.inv hTargetIso
    calc
      ePageTargetRaw.inv ≫ ePageTarget.hom =
          ePageTarget.inv ≫ ePageTarget.hom :=
        congrArg (fun f => f ≫ ePageTarget.hom) hInv
      _ = 𝟙 _ := ePageTarget.inv_hom_id
  let dRaw := Y.d (𝟙 _) fLeft (𝟙 _) fRight (𝟙 _)
    (n - 1) n n' (n' + 1) hPrev hnn' hNext
  have hpageRaw :=
    CategoryTheory.Abelian.SpectralObject.SpectralSequence.pageD_eq
      Y core 1 χ.pageOneBound (m + 1, q) (m, q)
      (coreE₁IncreasingHomologicalNat_rel_succ m q)
      (𝟙 _) fLeft (𝟙 _) fRight (𝟙 _)
      (by rw [← (core).hi₀₁]) rfl
      (by rw [hmid, ← (core).hi₀₁]) hmid rfl
      (by rw [(core).hi₂₃])
      (n - 1) n n' (n' + 1) rfl hPrev hnn' hNext
  change P₁.d (m + 1, q) (m, q) =
    ePageSourceCoreX.hom ≫ dRaw ≫ ePageTargetRawX.inv at hpageRaw
  have hD :
      dRaw = ePageSourceCoreH.hom ≫
        Y.δ fLeft fRight n n' hnn' ≫ ePageTargetRawH.inv := by
    apply (cancel_mono ePageTargetRawH.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Y.d_EIsoH_hom fLeft fRight
      (n - 1) n n' (n' + 1) hPrev hnn' hNext
  have hpage :
      P₁.d (m + 1, q) (m, q) =
        ePageSourceCore.hom ≫ Y.δ fLeft fRight n n' hnn' ≫
          ePageTargetRaw.inv := by
    rw [hpageRaw, hD]
    rw [hSourceFactors, hTargetFactors]
    simp only [Category.assoc]
    exact (Category.assoc
      ePageSourceCoreX.hom ePageSourceCoreH.hom
      (Y.δ fLeft fRight n n' hnn' ≫
        ePageTargetRawH.inv ≫ ePageTargetRawX.inv)).symm
  have hPagePresented :
      ePageSource.inv ≫ P₁.d (m + 1, q) (m, q) ≫ ePageTarget.hom =
        (Y.H n).map γIdx.inv ≫
          Y.δ fLeft fRight n n' hnn' := by
    have hpageAt :=
      congrArg
        (fun (k : P₁.X (m + 1, q) ⟶ P₁.X (m, q)) =>
          ePageSource.inv ≫ k ≫ ePageTarget.hom)
        hpage
    have hSourceAt :
        ((ePageSource.inv ≫ ePageSourceCore.hom) ≫
              Y.δ fLeft fRight n n' hnn') ≫
            (ePageTargetRaw.inv ≫ ePageTarget.hom) =
          (((Y.H n).map γIdx.inv ≫
              Y.δ fLeft fRight n n' hnn') ≫
            (ePageTargetRaw.inv ≫ ePageTarget.hom)) :=
      congrArg
        (fun f =>
          (f ≫ Y.δ fLeft fRight n n' hnn') ≫
            (ePageTargetRaw.inv ≫ ePageTarget.hom))
        hPageSource
    have hTargetAt :
        (((Y.H n).map γIdx.inv ≫
              Y.δ fLeft fRight n n' hnn') ≫
            (ePageTargetRaw.inv ≫ ePageTarget.hom)) =
          (((Y.H n).map γIdx.inv ≫
              Y.δ fLeft fRight n n' hnn') ≫ 𝟙 _) :=
      congrArg
        (fun f =>
          ((Y.H n).map γIdx.inv ≫
            Y.δ fLeft fRight n n' hnn') ≫ f)
        hPageTarget
    calc
      ePageSource.inv ≫ P₁.d (m + 1, q) (m, q) ≫ ePageTarget.hom =
          ePageSource.inv ≫
            (ePageSourceCore.hom ≫
              Y.δ fLeft fRight n n' hnn' ≫ ePageTargetRaw.inv) ≫
            ePageTarget.hom := hpageAt
      _ = (((ePageSource.inv ≫ ePageSourceCore.hom) ≫
              Y.δ fLeft fRight n n' hnn') ≫
            (ePageTargetRaw.inv ≫ ePageTarget.hom)) := by
          simp only [Category.assoc]
      _ = ((Y.H n).map γIdx.inv ≫
              Y.δ fLeft fRight n n' hnn') ≫
            (ePageTargetRaw.inv ≫ ePageTarget.hom) := hSourceAt
      _ = ((Y.H n).map γIdx.inv ≫
              Y.δ fLeft fRight n n' hnn') ≫ 𝟙 _ := hTargetAt
      _ = (Y.H n).map γIdx.inv ≫
            Y.δ fLeft fRight n n' hnn' := Category.comp_id _
  have hDeltaAt : dAt = cAt := by
    dsimp only [dAt, ePagePlus, ePageZero, firstPageRowIsoAt]
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    slice_lhs 3 5 => rw [hPagePresented]
    slice_lhs 2 5 => erw [B.partialTotalE₁_delta_conjugation m q]
    erw [B.partialTotalE₁_mappingConeDifferential_eq_connectingAt
      m q NPlus NZero hPlus hZero hS hν hnn']
  have hConnectingAtNat : cAt = rAtNat := by
    simpa only [cAt, rAtNat, eNat, νPlus, νZero, S, T, hS,
      Category.assoc] using
      B.partialTotalE₁Connecting_eq_horizontalRowAt
        m q NPlus NZero hPlus hZero
  have hRAt : rAtNat = rAt := by
    let D := { d : ℤ × ℤ //
      eNat.f NPlus = d.1 ∧ eNat.f NZero = d.2 }
    let dNat : D := ⟨(νPlus, νZero), rfl, rfl⟩
    let dEmbed : D :=
      ⟨(eNat.f NPlus, eNat.f NZero), rfl, rfl⟩
    have hRel (d : D) : 1 + d.1.1 = d.1.2 := by
      rw [← d.2.1, ← d.2.2]
      change 1 + -((NPlus : ℕ) : ℤ) = -((NZero : ℕ) : ℤ)
      omega
    let wholeAt (d : D) :
        (B.totalRow (m + 1)).homology NPlus ⟶
          (B.totalRow m).homology NZero :=
      ((B.totalRow (m + 1)).extendHomologyIso eNat d.2.1).inv ≫
        (HomologicalComplex.homologyFunctor C
          (ComplexShape.up ℤ) 0).shiftMap
            (B.partialTotalHorizontalRowShift m)
              d.1.1 d.1.2 (hRel d) ≫
        ((B.totalRow m).extendHomologyIso eNat d.2.2).hom
    have hd : dNat = dEmbed := by
      apply Subtype.ext
      apply Prod.ext <;> rfl
    have hRAtNatWhole : rAtNat = wholeAt dNat := by
      dsimp only [rAtNat, wholeAt, dNat, D]
      rfl
    have hWholeRAt : wholeAt dEmbed = rAt := by
      dsimp only [rAt, wholeAt, dEmbed, D]
    exact hRAtNatWhole.trans
      ((congrArg wholeAt hd).trans hWholeRAt)
  have hConnectingAt : cAt = rAt :=
    hConnectingAtNat.trans hRAt
  have hRowAt :
      rAt ≫ eRowZero.hom =
        eRowPlus.hom ≫
          (B.signedVerticalHomologyComplex q).d (m + 1) m := by
    dsimp only [rAt, eNat, νPlus, νZero, eRowZero, eRowPlus,
      NPlus, NZero]
    erw [B.partialTotalHorizontalRowHomology_totalRowHomologyIsoAt
      m q hPlus hZero]
    rfl
  have hRowD :
      dAt ≫ eRowZero.hom =
        eRowPlus.hom ≫
          (B.signedVerticalHomologyComplex q).d (m + 1) m := by
    rw [hDeltaAt, hConnectingAt, hRowAt]
  have hBase :
      (ePagePlus.hom ≫ eRowPlus.hom) ≫
          (B.signedVerticalHomologyComplex q).d (m + 1) m =
        P₁.d (m + 1, q) (m, q) ≫
          (ePageZero.hom ≫ eRowZero.hom) := by
    simp only [Category.assoc]
    rw [← hRowD]
    dsimp only [dAt]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change
    (χ.componentIso q (m + 1)).hom ≫
        (B.signedVerticalHomologyComplex q).d (m + 1) m =
      K.d (m + 1) m ≫ (χ.componentIso q m).hom
  let ρPlus : χ.RestrictionIndex (m + 1) q :=
    χ.restrictionIndex (m + 1) q
  let ρZero : χ.RestrictionIndex m q :=
    χ.restrictionIndex m q
  let eXPlus : K.X (m + 1) ≅ P₁.X (m + 1, q) :=
    χ.restrictionXIso ρPlus
  let eXZero : K.X m ≅ P₁.X (m, q) :=
    χ.restrictionXIso ρZero
  have hRestriction :
      K.d (m + 1) m =
        eXPlus.hom ≫ P₁.d (m + 1, q) (m, q) ≫ eXZero.inv := by
    exact P₁.restriction_d_eq
      (partialTotalFirstPageRowEmbedding q) ρPlus.hMid ρZero.hMid
  have hPre := congrArg (fun f => eXPlus.hom ≫ f) hBase
  change
    (eXPlus.hom ≫ ePagePlus.hom ≫ eRowPlus.hom) ≫
        (B.signedVerticalHomologyComplex q).d (m + 1) m =
      K.d (m + 1) m ≫
        (eXZero.hom ≫ ePageZero.hom ≫ eRowZero.hom)
  rw [hRestriction]
  simp only [Category.assoc]
  slice_rhs 3 4 => rw [eXZero.inv_hom_id]
  simp only [Category.id_comp]
  simpa only [Category.assoc] using hPre

/- Comparison with ordinary vertical homology -/


/-- Chosen first-page row as the ordinary vertical-homology complex.

The component isomorphisms identify `χ.rowRestriction q` with signed vertical homology.
Composing with multiplication by `ε(q)^p` in horizontal degree `p` gives an isomorphism to
`B.verticalHomologyComplex q`. -/
noncomputable def verticalHomologyIso
    (χ : PartialTotalFirstPageChoice B) (q : ℕ) :
    χ.rowRestriction q ≅ B.verticalHomologyComplex q :=
  HomologicalComplex.Hom.isoOfComponents
      (fun p => χ.componentIso q p)
      (fun i j hij => χ.component_comm q i j hij) ≪≫
    B.signedVerticalHomologyIso q

/-- Chosen vertical-homology comparison has its component inverse at zero.

In horizontal degree zero, the inverse of `χ.verticalHomologyIso q` is `(χ.componentIso q
0).inv`. The sign-removal factor is `ε(q)^0 = 1`. -/
theorem verticalHomologyIso_inv_f_zero
    (χ : PartialTotalFirstPageChoice B) (q : ℕ) :
    (χ.verticalHomologyIso q).inv.f 0 =
      (χ.componentIso q 0).inv := by
  let K := χ.rowRestriction q
  let components : ∀ p, K.X p ≅
      (B.signedVerticalHomologyComplex q).X p :=
    fun p => χ.componentIso q p
  let hcomm : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      (components i).hom ≫
          (B.signedVerticalHomologyComplex q).d i j =
        K.d i j ≫ (components j).hom :=
    fun i j hij => χ.component_comm q i j hij
  let eSigned : K ≅ B.signedVerticalHomologyComplex q :=
    HomologicalComplex.Hom.isoOfComponents components hcomm
  let eVertical : K ≅ B.verticalHomologyComplex q :=
    eSigned ≪≫ B.signedVerticalHomologyIso q
  change eVertical.inv.f 0 = _
  have hApp :=
    HomologicalComplex.Hom.isoOfComponents_app components hcomm 0
  have hSignedInv :
      eSigned.inv.f 0 = (χ.componentIso q 0).inv := by
    change (HomologicalComplex.Hom.isoApp eSigned 0).inv = _
    rw [hApp]
  change (B.signedVerticalHomologyIso q).inv.f 0 ≫
      eSigned.inv.f 0 = _
  rw [signedVerticalHomologyIso_inv_f, hSignedInv]
  simp only [pow_zero, inv_one, one_smul]
  exact Category.id_comp _


end PartialTotalFirstPageChoice

end HomologicalComplex₂

end
