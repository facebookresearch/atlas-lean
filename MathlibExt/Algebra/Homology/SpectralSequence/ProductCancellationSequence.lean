/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationIndices
public import MathlibExt.Algebra.Homology.SpectralSequence.InversePageTower

/-!
# The native product cancellation spectral sequence

The local homology charts give the actual successor isomorphisms of a
cohomological spectral sequence starting at page two. Its pages retain the
top product and precisely those incoming top coordinates whose page has not
yet been reached. Integer page indices are normalized to natural offsets
through an explicit equality of shapes and their native homology objects.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence.ProductCancellation

open CategoryTheory Limits

universe u v

variable (R : Type u) [CommRing R]
  (O T : Type (max u v)) [AddCommGroup O] [Module R O]
  [AddCommGroup T] [Module R T]

private def castPage {r s : ℤ} (h : r = s)
    (K : HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))) :
    HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)) := h ▸ K

private def castPageXIso {r s : ℤ} (h : r = s)
    (K : HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))) (i : ℤ × ℤ) :
    (castPage R h K).X i ≅ K.X i := by
  cases h
  exact Iso.refl _

private def castPageHomologyIso {r s : ℤ} (h : r = s)
    (K : HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))) (i : ℤ × ℤ) :
    (castPage R h K).homology i ≅ K.homology i := by
  cases h
  exact Iso.refl _

private def castPageCyclesIso {r s : ℤ} (h : r = s)
    (K : HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))) (i : ℤ × ℤ) :
    (castPage R h K).cycles i ≅ K.cycles i := by
  cases h
  exact Iso.refl _

private theorem castPageHomologyIso_π {r s : ℤ} (h : r = s)
    (K : HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))) (i : ℤ × ℤ) :
    (castPage R h K).homologyπ i ≫ (castPageHomologyIso R h K i).hom =
      (castPageCyclesIso R h K i).hom ≫ K.homologyπ i := by
  cases h
  simp [castPage, castPageHomologyIso, castPageCyclesIso]

private theorem castPageCyclesIso_i {r s : ℤ} (h : r = s)
    (K : HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))) (i : ℤ × ℤ) :
    (castPageCyclesIso R h K i).hom ≫ K.iCycles i =
      (castPage R h K).iCycles i ≫ (castPageXIso R h K i).hom := by
  cases h
  simp [castPage, castPageCyclesIso, castPageXIso]

/-- The cancellation page at an actual integer index `r≥2`, transported
along the proved equality `2+(r-2).toNat=r` of cohomological shapes. -/
def pageAt (r : ℤ) (hr : 2 ≤ r) :
    HomologicalComplex (ModuleCat.{max u v} R)
      (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) := by
  exact castPage R (show 2 + (((r - 2).toNat : ℕ) : ℤ) = r by omega)
    (page R O T (r - 2).toNat)

/-- The integer-indexed page term is the actual cancellation cell at its
natural page offset. -/
def pageAtXIso (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    (pageAt R O T r hr).X i ≅
      ModuleCat.of R (Cell O T (r - 2).toNat i.1 i.2) := by
  exact castPageXIso R (show 2 + (((r - 2).toNat : ℕ) : ℤ) = r by omega)
    (page R O T (r - 2).toNat) i

/-- The integer shape equality preserves the native page homology. -/
def pageAtHomologyIso (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    (pageAt R O T r hr).homology i ≅
      (page R O T (r - 2).toNat).homology i := by
  exact castPageHomologyIso R (show 2 + (((r - 2).toNat : ℕ) : ℤ) = r by omega)
    (page R O T (r - 2).toNat) i

/-- The integer shape comparison retains the actual native cycles. -/
def pageAtCyclesIso (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    (pageAt R O T r hr).cycles i ≅ (page R O T (r - 2).toNat).cycles i := by
  exact castPageCyclesIso R (show 2 + (((r - 2).toNat : ℕ) : ℤ) = r by omega)
    (page R O T (r - 2).toNat) i

/-- The integer shape comparison preserves the original homology projection. -/
@[reassoc]
theorem pageAtHomologyIso_π (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    (pageAt R O T r hr).homologyπ i ≫ (pageAtHomologyIso R O T r hr i).hom =
      (pageAtCyclesIso R O T r hr i).hom ≫ (page R O T (r - 2).toNat).homologyπ i :=
  castPageHomologyIso_π R (show 2 + (((r - 2).toNat : ℕ) : ℤ) = r by omega)
    (page R O T (r - 2).toNat) i

/-- The integer shape comparison preserves the original cycle inclusion. -/
@[reassoc]
theorem pageAtCyclesIso_i (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    (pageAtCyclesIso R O T r hr i).hom ≫ (page R O T (r - 2).toNat).iCycles i =
      (pageAt R O T r hr).iCycles i ≫ (pageAtXIso R O T r hr i).hom :=
  castPageCyclesIso_i R (show 2 + (((r - 2).toNat : ℕ) : ℤ) = r by omega)
    (page R O T (r - 2).toNat) i

/-- The actual successor homology chart, including the integer-to-natural
page-index equality and the native target term comparison. -/
def stepIso (r r' : ℤ) (i : ℤ × ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) :
    (pageAt R O T r hr).homology i ≅ (pageAt R O T r' (by omega)).X i :=
  pageAtHomologyIso R O T r hr i ≪≫
    pageHomologyIso R O T (r - 2).toNat i.1 i.2 ≪≫
      eqToIso (congrArg (fun k : ℕ => ModuleCat.of R (Cell O T k i.1 i.2))
        (show (r - 2).toNat + 1 = (r' - 2).toNat by omega)) ≪≫
        (pageAtXIso R O T r' (by omega) i).symm

/-- The native cohomological spectral sequence of the product cancellation
pages. Its successor comparisons are the earned homology charts. -/
def sequence : CohomologicalSpectralSequence (ModuleCat.{max u v} R) 2 where
  page r hr := pageAt R O T r hr
  iso r r' i hrr' hr := stepIso R O T r r' i hrr' hr

/-- Its actual second page is the four-coordinate cancellation module. -/
def sequencePageTwoIso (p q : ℤ) :
    ((sequence R O T).page 2 le_rfl).X (p, q) ≅ ModuleCat.of R (Cell O T 0 p q) :=
  pageAtXIso R O T 2 le_rfl (p, q)

/-- The actual sequence cycles identify with the original coordinate kernel
at their natural page offset. -/
def sequenceCyclesIso (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((sequence R O T).page r hr).cycles (p, q) ≅
      ModuleCat.of R (Cycles R O T (r - 2).toNat p q) :=
  pageAtCyclesIso R O T r hr (p, q) ≪≫ pageCyclesIso R O T (r - 2).toNat p q

/-- The actual sequence-cycle chart preserves the original inclusion into
the integer-indexed page through its native term comparison. -/
@[reassoc]
theorem sequenceCyclesIso_i (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (sequenceCyclesIso R O T r hr p q).hom ≫
      ModuleCat.ofHom (LinearMap.ker (differential R O T (r - 2).toNat p q)).subtype =
        ((sequence R O T).page r hr).iCycles (p, q) ≫
          (pageAtXIso R O T r hr (p, q)).hom := by
  dsimp only [sequenceCyclesIso, Iso.trans_hom]
  rw [Category.assoc, pageCyclesIso_i, pageAtCyclesIso_i]

/-- The actual sequence homology chart before reindexing the successor. -/
def sequenceHomologyChart (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((sequence R O T).page r hr).homology (p, q) ≅
      ModuleCat.of R (Cell O T ((r - 2).toNat + 1) p q) :=
  pageAtHomologyIso R O T r hr (p, q) ≪≫ pageHomologyIso R O T (r - 2).toNat p q

/-- The actual sequence homology projection is the original coordinate
cycle readout through the native sequence-cycle comparison. -/
@[reassoc]
theorem sequenceHomologyChart_π (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((sequence R O T).page r hr).homologyπ (p, q) ≫
      (sequenceHomologyChart R O T r hr p q).hom =
        (sequenceCyclesIso R O T r hr p q).hom ≫
          ModuleCat.ofHom (cyclesReadout R O T (r - 2).toNat p q) := by
  dsimp only [sequenceHomologyChart, sequenceCyclesIso, Iso.trans_hom]
  rw [← Category.assoc, pageAtHomologyIso_π, Category.assoc, pageHomologyIso_π_model]
  simp only [Category.assoc]

/-- The explicit cycle section of an actual native successor page,
including its original integer-to-natural term comparison. -/
def sequenceCyclesSection (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) (p q : ℤ) :
    ((sequence R O T).page r' (by omega)).X (p, q) ⟶
      ((sequence R O T).page r hr).cycles (p, q) :=
  (pageAtXIso R O T r' (by omega) (p, q)).hom ≫
    eqToHom (congrArg (fun k : ℕ => ModuleCat.of R (Cell O T k p q))
      (show (r' - 2).toNat = (r - 2).toNat + 1 by omega)) ≫
    ModuleCat.ofHom (cyclesSection R O T (r - 2).toNat p q) ≫
      (sequenceCyclesIso R O T r hr p q).inv

/-- The explicit cycle section is a section of the native homology
projection followed by the actual successor isomorphism. -/
theorem sequenceCyclesSection_π (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) (p q : ℤ) :
    sequenceCyclesSection R O T r r' hrr' hr p q ≫
      ((sequence R O T).page r hr).homologyπ (p, q) ≫
        ((sequence R O T).iso r r' (p, q) hrr' hr).hom = 𝟙 _ := by
  let k := (r - 2).toNat
  let e := eqToIso (congrArg (fun l : ℕ => ModuleCat.of R (Cell O T l p q))
    (show k + 1 = (r' - 2).toNat by omega))
  let eX := pageAtXIso R O T r' (by omega) (p, q)
  let eC := sequenceCyclesIso R O T r hr p q
  let eH := sequenceHomologyChart R O T r hr p q
  have hs : ModuleCat.ofHom (cyclesSection R O T k p q) ≫
      ModuleCat.ofHom (cyclesReadout R O T k p q) = 𝟙 _ := by
    ext x
    exact cyclesReadout_cyclesSection R O T k p q x
  have hs_assoc {Z : ModuleCat.{max u v} R}
      (f : ModuleCat.of R (Cell O T (k + 1) p q) ⟶ Z) :
      ModuleCat.ofHom (cyclesSection R O T k p q) ≫
        ModuleCat.ofHom (cyclesReadout R O T k p q) ≫ f = f := by
    rw [← Category.assoc, hs, Category.id_comp]
  calc
    _ = eX.hom ≫ e.inv ≫ ModuleCat.ofHom (cyclesSection R O T k p q) ≫ eC.inv ≫
        (((sequence R O T).page r hr).homologyπ (p, q) ≫ eH.hom) ≫ e.hom ≫ eX.inv := by
      simp only [sequenceCyclesSection, sequence, stepIso, sequenceHomologyChart,
        Iso.trans_hom, Category.assoc, k, e, eX, eC, eH]
    _ = eX.hom ≫ e.inv ≫ ModuleCat.ofHom (cyclesSection R O T k p q) ≫ eC.inv ≫
        (eC.hom ≫ ModuleCat.ofHom (cyclesReadout R O T k p q)) ≫ e.hom ≫ eX.inv := by
      rw [sequenceHomologyChart_π]
    _ = 𝟙 _ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hs_assoc]
      simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- Whenever the actual incoming differential is zero, the native inverse
page map is the original cycle section followed by its cycle inclusion. -/
theorem inversePage_eq_sequenceCyclesSection (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : 2 ≤ r) (p q : ℤ)
    (hin : (((sequence R O T).page r hr).sc (p, q)).f = 0) :
    (sequence R O T).inversePageOfIncomingZero r r' (p, q) hrr' hr hin =
      sequenceCyclesSection R O T r r' hrr' hr p q ≫
        ((sequence R O T).page r hr).iCycles (p, q) := by
  calc
    _ = (sequenceCyclesSection R O T r r' hrr' hr p q ≫
          ((sequence R O T).page r hr).homologyπ (p, q) ≫
          ((sequence R O T).iso r r' (p, q) hrr' hr).hom) ≫
        (sequence R O T).inversePageOfIncomingZero r r' (p, q) hrr' hr hin := by
      rw [sequenceCyclesSection_π, Category.id_comp]
    _ = _ := by
      rw [Category.assoc, Category.assoc,
        (sequence R O T).homologyπ_iso_inversePageOfIncomingZero r r' (p, q) hrr' hr hin]

/-- In the actual integer page coordinates, the native inverse page map
is the original zero-insertion map, with the successor offset equality. -/
@[reassoc]
theorem inversePage_model (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) (p q : ℤ)
    (hin : (((sequence R O T).page r hr).sc (p, q)).f = 0) :
    (sequence R O T).inversePageOfIncomingZero r r' (p, q) hrr' hr hin ≫
      (pageAtXIso R O T r hr (p, q)).hom =
        (pageAtXIso R O T r' (by omega) (p, q)).hom ≫
          eqToHom (congrArg (fun k : ℕ => ModuleCat.of R (Cell O T k p q))
            (show (r' - 2).toNat = (r - 2).toNat + 1 by omega)) ≫
          ModuleCat.ofHom (zeroInsertion R O T (r - 2).toNat p q) := by
  let eC := sequenceCyclesIso R O T r hr p q
  have hi : eC.inv ≫ ((sequence R O T).page r hr).iCycles (p, q) ≫
      (pageAtXIso R O T r hr (p, q)).hom =
        ModuleCat.ofHom (LinearMap.ker (differential R O T (r - 2).toNat p q)).subtype := by
    rw [← sequenceCyclesIso_i, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hs : ModuleCat.ofHom (cyclesSection R O T (r - 2).toNat p q) ≫
      ModuleCat.ofHom (LinearMap.ker (differential R O T (r - 2).toNat p q)).subtype =
        ModuleCat.ofHom (zeroInsertion R O T (r - 2).toNat p q) := by
    ext x
    rfl
  rw [inversePage_eq_sequenceCyclesSection]
  calc
    _ = (pageAtXIso R O T r' (by omega) (p, q)).hom ≫
        eqToHom (congrArg (fun k : ℕ => ModuleCat.of R (Cell O T k p q))
          (show (r' - 2).toNat = (r - 2).toNat + 1 by omega)) ≫
        ModuleCat.ofHom (cyclesSection R O T (r - 2).toNat p q) ≫
        (eC.inv ≫ ((sequence R O T).page r hr).iCycles (p, q) ≫
          (pageAtXIso R O T r hr (p, q)).hom) := by
      simp only [sequenceCyclesSection, Category.assoc]
    _ = _ := by rw [hi, hs]

end CategoryTheory.SpectralSequence.ProductCancellation
