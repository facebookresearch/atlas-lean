/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.ProductCancellationInfinity
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.NormNum

/-!
# Integer and residue clients for product cancellation

Use `O=ℤ` and `T=ℤ/8`. A raw coordinate-two top cochain is closed on
page two. Its homology classes give the coordinate-one cochain on
page three and the coordinate-zero cochain on page four. The fourth
differential reads one, so this represented class dies there. Native scalar
maps by two and three commute with the page comparisons and have
nonzero residue readouts. An outgoing integer coordinate exercises the
other cancellation. The genuine infinity objects satisfy the zero
criterion and identify with the zero quotients of a constant zero target.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.ProductCancellationInteger

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.SpectralSequence.ProductCancellation
open scoped ZeroObject

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "K2" => S.page 2 le_rfl
local notation "K3" => S.page 3 (by omega)
local notation "K4" => S.page 4 (by omega)

/-- The independent initial product vector supported at coordinate two. -/
def coefficients2 : ℕ → ZMod 8 := Pi.single 2 1
/-- The independent page-three vector supported at coordinate one. -/
def coefficients3 : ℕ → ZMod 8 := Pi.single 1 1
/-- The independent page-four vector supported at coordinate zero. -/
def coefficients4 : ℕ → ZMod 8 := Pi.single 0 1

/-- The raw page-two cochain, defined before any homology reader. -/
def raw2 : K2.X (0, 0) := topGenerator ℤ ℤ (ZMod 8) 0 0 0 coefficients2
/-- The independent raw cochain of the third page. -/
def raw3 : K3.X (0, 0) := topGenerator ℤ ℤ (ZMod 8) 1 0 0 coefficients3
/-- The independent raw cochain of the fourth page. -/
def raw4 : K4.X (0, 0) := topGenerator ℤ ℤ (ZMod 8) 2 0 0 coefficients4

/-- A direct matrix-entry detector on the initial product. -/
def read2 (x : K2.X (0, 0)) : ZMod 8 :=
  (show Cell ℤ (ZMod 8) 0 0 0 from x).1 (PLift.up (by omega)) (PLift.up rfl) 2
/-- A direct matrix-entry detector on the third page. -/
def read3 (x : K3.X (0, 0)) : ZMod 8 :=
  (show Cell ℤ (ZMod 8) 1 0 0 from x).1 (PLift.up (by omega)) (PLift.up rfl) 1
/-- The direct detector on the target of the fourth differential. -/
def readFourthImage (x : K4.X (4, -3)) : ZMod 8 :=
  (show Cell ℤ (ZMod 8) 2 4 (-3) from x).2.2.2
    (PLift.up (by omega)) (PLift.up (by omega))

example : read2 raw2 = 1 := by simp [read2, raw2, coefficients2, topGenerator]
example : raw2 ≠ 0 := by
  intro h
  have e := congrArg read2 h
  norm_num [read2, raw2, coefficients2, topGenerator] at e

/-- The initial cochain is closed, because its current coordinate is zero. -/
theorem raw2_closed : K2.d (0, 0) (2, -1) raw2 = 0 := by
  change (page ℤ ℤ (ZMod 8) 0).d (0, 0) (2, -1) raw2 = 0
  rw [page_d_next]
  rw [differential_topGenerator]
  simp [coefficients2, incomingTopGenerator]

/-- The independently specified third-page cochain is also closed. -/
theorem raw3_closed : K3.d (0, 0) (3, -2) raw3 = 0 := by
  change (page ℤ ℤ (ZMod 8) 1).d (0, 0) (3, -2) raw3 = 0
  rw [page_d_next]
  rw [differential_topGenerator]
  simp [coefficients3, incomingTopGenerator]

private def unitMap {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat ℤ) c) (i : ι) (x : K.X i) :
    ModuleCat.of ℤ ℤ ⟶ K.X i := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ x)

private theorem unitMap_closed {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat ℤ) c) (i j : ι) (x : K.X i)
    (hx : K.d i j x = 0) : unitMap K i x ≫ K.d i j = 0 := by
  ext n
  simp [unitMap, LinearMap.toSpanSingleton_apply, hx]

/-- The cycles lift of the raw initial cochain. -/
def cycle2 : K2.cycles (0, 0) := by
  exact (K2.liftCycles (i := (0, 0)) (unitMap K2 (0, 0) raw2) (2, -1)
    (page_next 0 0 0) (unitMap_closed K2 (0, 0) (2, -1) raw2 raw2_closed)) 1
/-- Its class in the page-two homology. -/
def class2 : K2.homology (0, 0) := K2.homologyπ (0, 0) cycle2
/-- The successor-page image of that class. -/
def third : K3.X (0, 0) := (S.iso 2 3 (0, 0) rfl le_rfl).hom class2

/-- The cycles lift of the independent third-page cochain. -/
def cycle3 : K3.cycles (0, 0) := by
  exact (K3.liftCycles (i := (0, 0)) (unitMap K3 (0, 0) raw3) (3, -2)
    (page_next 1 0 0) (unitMap_closed K3 (0, 0) (3, -2) raw3 raw3_closed)) 1
/-- Its homology class. -/
def class3 : K3.homology (0, 0) := K3.homologyπ (0, 0) cycle3
/-- The fourth-page image of the third-page homology class. -/
def fourth : K4.X (0, 0) := (S.iso 3 4 (0, 0) rfl (by omega)).hom class3

private theorem cycle2_i : K2.iCycles (0, 0) cycle2 = raw2 := by
  have h := congrArg (fun f => f (1 : ℤ))
    (K2.liftCycles_i (i := (0, 0)) (unitMap K2 (0, 0) raw2) (2, -1)
      (page_next 0 0 0) (unitMap_closed K2 (0, 0) (2, -1) raw2 raw2_closed))
  simpa [cycle2, unitMap, ModuleCat.comp_apply] using h

private theorem cycle3_i : K3.iCycles (0, 0) cycle3 = raw3 := by
  have h := congrArg (fun f => f (1 : ℤ))
    (K3.liftCycles_i (i := (0, 0)) (unitMap K3 (0, 0) raw3) (3, -2)
      (page_next 1 0 0) (unitMap_closed K3 (0, 0) (3, -2) raw3 raw3_closed))
  simpa [cycle3, unitMap, ModuleCat.comp_apply] using h

private theorem cycle2_section :
    cycle2 = sequenceCyclesSection ℤ ℤ (ZMod 8) 2 3 rfl le_rfl 0 0 raw3 := by
  apply (ModuleCat.mono_iff_injective (K2.iCycles (0, 0))).mp inferInstance
  apply (ModuleCat.mono_iff_injective (pageAtXIso ℤ ℤ (ZMod 8) 2 le_rfl (0, 0)).hom).mp
    inferInstance
  rw [cycle2_i]
  have h := congrArg (fun f => f raw3)
    (inversePage_model ℤ ℤ (ZMod 8) 2 3 rfl le_rfl 0 0
      (top_incoming_eq_zero ℤ ℤ (ZMod 8) 2 le_rfl 0))
  rw [inversePage_eq_sequenceCyclesSection] at h
  simp only [ModuleCat.comp_apply, eqToHom_refl, Category.id_comp] at h
  rw [h]
  change raw2 = zeroInsertion ℤ ℤ (ZMod 8) 0 0 0 raw3
  apply Prod.ext
  · funext hp hq j
    cases j <;> simp [raw2, raw3, coefficients2, coefficients3, zeroInsertion, topGenerator]
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext hs
        have := hs.down
        exfalso
        omega

private theorem cycle3_section :
    cycle3 = sequenceCyclesSection ℤ ℤ (ZMod 8) 3 4 rfl (by omega) 0 0 raw4 := by
  apply (ModuleCat.mono_iff_injective (K3.iCycles (0, 0))).mp inferInstance
  apply (ModuleCat.mono_iff_injective (pageAtXIso ℤ ℤ (ZMod 8) 3 (by omega) (0, 0)).hom).mp
    inferInstance
  rw [cycle3_i]
  have h := congrArg (fun f => f raw4)
    (inversePage_model ℤ ℤ (ZMod 8) 3 4 rfl (by omega) 0 0
      (top_incoming_eq_zero ℤ ℤ (ZMod 8) 3 (by omega) 0))
  rw [inversePage_eq_sequenceCyclesSection] at h
  simp only [ModuleCat.comp_apply, eqToHom_refl, Category.id_comp] at h
  rw [h]
  change raw3 = zeroInsertion ℤ ℤ (ZMod 8) 1 0 0 raw4
  apply Prod.ext
  · funext hp hq j
    cases j <;> simp [raw3, raw4, coefficients3, coefficients4, zeroInsertion, topGenerator]
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext hs
        have := hs.down
        exfalso
        omega

/-- The class has the independently specified coordinate-one successor. -/
theorem third_eq_raw3 : third = raw3 := by
  have h := congrArg (fun f => f raw3)
    (sequenceCyclesSection_π ℤ ℤ (ZMod 8) 2 3 rfl le_rfl 0 0)
  simpa only [third, class2, cycle2_section, ModuleCat.comp_apply, ModuleCat.id_apply] using h

/-- The next class has the independently specified coordinate-zero successor. -/
theorem fourth_eq_raw4 : fourth = raw4 := by
  have h := congrArg (fun f => f raw4)
    (sequenceCyclesSection_π ℤ ℤ (ZMod 8) 3 4 rfl (by omega) 0 0)
  simpa only [fourth, class3, cycle3_section, ModuleCat.comp_apply, ModuleCat.id_apply] using h

example : read3 third = 1 := by simp [third_eq_raw3, read3, raw3, coefficients3, topGenerator]
example : class2 ≠ 0 := by
  intro h
  have e : read3 third = 0 := by simp [third, h, read3]
  norm_num [third_eq_raw3, read3, raw3, coefficients3, topGenerator] at e

/-- The fourth differential has the nonzero residue readout one. -/
theorem fourth_d_read : readFourthImage (K4.d (0, 0) (4, -3) fourth) = 1 := by
  rw [fourth_eq_raw4]
  change readFourthImage ((page ℤ ℤ (ZMod 8) 2).d (0, 0) (4, -3) raw4) = 1
  rw [page_d_next, differential_topGenerator]
  simp [readFourthImage, coefficients4, incomingTopGenerator]

example : K4.d (0, 0) (4, -3) fourth ≠ 0 := by
  intro h
  have e := fourth_d_read
  rw [h] at e
  norm_num [readFourthImage] at e
example : class3 ≠ 0 := by
  intro h
  have e := fourth_d_read
  norm_num [fourth, h, readFourthImage] at e
example : readFourthImage (K4.d (0, 0) (4, -3) 0) = 0 := by simp [readFourthImage]

private theorem scalar_homology (c : ℤ) (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    HomologicalComplex.homologyMap (c • 𝟙 (S.page r hr)) i =
      c • 𝟙 ((S.page r hr).homology i) := by
  change (HomologicalComplex.homologyFunctor _ _ i).map (c • 𝟙 _) = _
  rw [Functor.map_zsmul, Functor.map_id]

/-- Integer multiplication gives an morphism of the full spectral sequence. -/
def scalarHom (c : ℤ) : S ⟶ S where
  hom r hr := c • 𝟙 (S.page r hr)
  comm r r' i hrr' hr := by
    rw [scalar_homology]
    simp only [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

/-- The page component of the full scalar morphism is multiplication by `c`. -/
theorem scalarHom_apply (c : ℤ) (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) (x : (S.page r hr).X i) :
    ((scalarHom c).hom r hr).f i x = c • x := by
  change (c • (𝟙 ((S.page r hr).X i))).hom x = c • x
  simp

/-- Full scalar morphisms preserve identity. -/
theorem scalarHom_one : scalarHom 1 = 𝟙 S := by
  apply SpectralSequence.hom_ext
  intro r hr
  simp [scalarHom]

/-- Full scalar morphisms compose by the product of integer coefficients. -/
theorem scalarHom_comp (c d : ℤ) : scalarHom c ≫ scalarHom d = scalarHom (c * d) := by
  apply SpectralSequence.hom_ext
  intro r hr
  change (c • 𝟙 (S.page r hr)) ≫ (d • 𝟙 (S.page r hr)) = (c * d) • 𝟙 _
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul]

private theorem scalar_read3 (c : ℤ) : read3 (((scalarHom c).hom 3 (by omega)).f (0, 0) raw3) =
    (c : ZMod 8) := by
  rw [scalarHom_apply]
  simp [read3, raw3, coefficients3, topGenerator, zsmul_eq_mul]

/-- Native homology functoriality and the full spectral-sequence square retain
the independent scalar readout on the successor of the raw class. -/
theorem mapped_class2_read (c : ℤ) :
    read3 ((S.iso 2 3 (0, 0) rfl le_rfl).hom
      (HomologicalComplex.homologyMap ((scalarHom c).hom 2 le_rfl) (0, 0) class2)) =
        (c : ZMod 8) := by
  have h := congrArg (fun f => f class2) ((scalarHom c).comm 2 3 (0, 0) rfl le_rfl)
  have e : (S.iso 2 3 (0, 0) rfl le_rfl).hom
      (HomologicalComplex.homologyMap ((scalarHom c).hom 2 le_rfl) (0, 0) class2) =
        ((scalarHom c).hom 3 (by omega)).f (0, 0) third := by
    simpa only [ModuleCat.comp_apply, third] using h
  rw [e, third_eq_raw3]
  exact scalar_read3 c

example : scalarHom 2 ≫ scalarHom 3 = scalarHom 6 := by simpa using scalarHom_comp 2 3
example : scalarHom 3 ≫ scalarHom 2 = scalarHom 6 := by simpa using scalarHom_comp 3 2
example : read3 ((S.iso 2 3 (0, 0)).hom
    (HomologicalComplex.homologyMap ((scalarHom 2).hom 2) (0, 0) class2)) = 2 :=
  mapped_class2_read 2
example : read3 ((S.iso 2 3 (0, 0)).hom
    (HomologicalComplex.homologyMap ((scalarHom 3).hom 2) (0, 0) class2)) = 3 :=
  mapped_class2_read 3
example : read3 ((S.iso 2 3 (0, 0)).hom
    (HomologicalComplex.homologyMap ((scalarHom 6).hom 2) (0, 0) class2)) ≠ 0 := by
  rw [mapped_class2_read]
  norm_num
example : read3 (((scalarHom 0).hom 3).f (0, 0) raw3) = 0 := by simpa using scalar_read3 0
example : HomologicalComplex.homologyMap ((scalarHom 2).hom 2) (0, 0) class2 ≠ class2 := by
  intro h
  have e := mapped_class2_read 2
  rw [h] at e
  change read3 third = 2 at e
  norm_num [third_eq_raw3, read3, raw3, coefficients3, topGenerator] at e
example : read3 ((S.iso 2 3 (0, 0)).hom
    (HomologicalComplex.homologyMap ((scalarHom 2 ≫ scalarHom 3).hom 2) (0, 0) class2)) = 6 := by
  rw [scalarHom_comp]
  exact mapped_class2_read 6
example : read3 ((S.iso 2 3 (0, 0)).hom
    (HomologicalComplex.homologyMap ((scalarHom 3 ≫ scalarHom 2).hom 2) (0, 0) class2)) = 6 := by
  rw [scalarHom_comp]
  exact mapped_class2_read 6
example : read3 ((S.iso 2 3 (0, 0)).hom
    (HomologicalComplex.homologyMap ((scalarHom (-1)).hom 2) (0, 0) class2)) = 7 := by
  rw [mapped_class2_read]
  norm_num

/-- The independent outgoing integer coordinate. -/
def rawLower : K2.X (0, -1) := outgoingGenerator ℤ ℤ (ZMod 8) 0 0 (-1) 7
/-- Its direct integer detector after the second differential. -/
def readLowerImage (x : K2.X (2, -2)) : ℤ :=
  (show Cell ℤ (ZMod 8) 0 2 (-2) from x).2.2.1
    (PLift.up (by omega)) (PLift.up (by omega)) (PLift.up rfl)

example : readLowerImage (K2.d (0, -1) (2, -2) rawLower) = 7 := by
  change readLowerImage ((page ℤ ℤ (ZMod 8) 0).d (0, -1) (2, -2) rawLower) = 7
  rw [page_d_next, differential_outgoingGenerator]
  rfl
example : K2.d (2, -2) (4, -3) (K2.d (0, -1) (2, -2) rawLower) = 0 := by
  exact congrArg (fun f => f rawLower) (K2.d_comp_d (0, -1) (2, -2) (4, -3))

/-- The zero-infinity predicate for every cancellation position. -/
theorem genuineInfinity_zero (i : ℤ × ℤ) : IsZero (SpectralSequence.initialPageInfinity S i) :=
  isZero_infinity ℤ ℤ (ZMod 8) i

/-- The genuine infinity objects identify with the cokernels
of identity steps in the constant zero graded target. -/
def zeroGradeIso (i : ℤ × ℤ) : SpectralSequence.initialPageInfinity S i ≅
    cokernel (𝟙 (0 : ModuleCat ℤ)) :=
  (genuineInfinity_zero i).isoZero ≪≫ (isZero_cokernel_of_epi (𝟙 (0 : ModuleCat ℤ))).isoZero.symm

example (i : ℤ × ℤ) : Nonempty (SpectralSequence.initialPageInfinity S i ≅
    cokernel (𝟙 (0 : ModuleCat ℤ))) := ⟨zeroGradeIso i⟩

end MathlibExtTest.ProductCancellationInteger
