/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection

/-!
# Selected cospan morphisms and higher infinitesimal tuples

A map between wide cospans can select a source factor for each target factor and
then map that factor to the target, compatibly with a map on the base. Applying
higher infinitesimal tuples commutes with the resulting wide pullback map.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj MonObj CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w w'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {P Q A B : CommRingObjCat C}
  {R : I → CommRingObjCat C} {S : J → CommRingObjCat C}
  (f : ∀ i, R i ⟶ A) (g : ∀ j, S j ⟶ B) (choose : J → I)
  (b : P ⟶ A) (p : ∀ i, P ⟶ R i) (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (c : Q ⟶ B) (q : ∀ j, Q ⟶ S j) (hz : ∀ j, (q j).hom ≫ (g j).hom = c.hom)
  (hq : IsLimit (WidePullbackCone.mk c.hom (fun j ↦ (q j).hom) hz))
  (a : A ⟶ B) (r : ∀ j, R (choose j) ⟶ S j) (compat : ∀ j, f (choose j) ≫ a = r j ≫ g j)

include hw compat in
/-- The ring map is the native lift through the supplied target carrier limit of the legs
`b ≫ a` and `p (choose j) ≫ r j`. Those projections detect the ring equations. -/
@[expose]
def widePullbackSelectedCospanRingMap : P ⟶ Q := by
  let m : P.X ⟶ Q.X := WidePullbackCone.IsLimit.lift hq (b.hom ≫ a.hom)
    (fun j ↦ (p (choose j)).hom ≫ (r j).hom) (fun j ↦ by
      have h : (f (choose j)).hom ≫ a.hom = (r j).hom ≫ (g j).hom :=
        congrArg CommRingObjCat.Hom.hom (compat j)
      rw [Category.assoc, ← h, ← Category.assoc, hw])
  refine { hom := m, isRingHom := ?_ }
  have hb : m ≫ c.hom = b.hom ≫ a.hom := WidePullbackCone.IsLimit.lift_base hq _ _ _
  have hp (j : J) : m ≫ (q j).hom = (p (choose j)).hom ≫ (r j).hom :=
    WidePullbackCone.IsLimit.lift_π hq _ _ _ j
  let : IsRingHom (m ≫ c.hom) := hb.symm ▸ (by infer_instance : IsRingHom (b.hom ≫ a.hom))
  let (j : J) : IsRingHom (m ≫ (q j).hom) :=
    (hp j).symm ▸ (by infer_instance : IsRingHom ((p (choose j)).hom ≫ (r j).hom))
  have zero_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
      [IsRingHom (m ≫ e)] : (ζ ≫ m) ≫ e = ζ ≫ e := by
    rw [Category.assoc, IsAddMonHom.zero_hom (m ≫ e), IsAddMonHom.zero_hom e]
  have one_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
      [IsRingHom (m ≫ e)] : (η ≫ m) ≫ e = η ≫ e := by
    rw [Category.assoc, IsMonHom.one_hom (m ≫ e), IsMonHom.one_hom e]
  have add_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
      [IsRingHom (m ≫ e)] : (σ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ σ) ≫ e := by
    simp only [Category.assoc]
    rw [IsAddMonHom.add_hom (m ≫ e), IsAddMonHom.add_hom e, ← Category.assoc,
      tensorHom_comp_tensorHom]
  have mul_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
      [IsRingHom (m ≫ e)] : (μ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ μ) ≫ e := by
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom (m ≫ e), IsMonHom.mul_hom e, ← Category.assoc,
      tensorHom_comp_tensorHom]
  exact
    { zero_hom := WidePullbackCone.IsLimit.hom_ext hq (zero_after c.hom)
        (fun j ↦ zero_after (q j).hom)
      one_hom := WidePullbackCone.IsLimit.hom_ext hq (one_after c.hom)
        (fun j ↦ one_after (q j).hom)
      add_hom := WidePullbackCone.IsLimit.hom_ext hq (add_after c.hom)
        (fun j ↦ add_after (q j).hom)
      mul_hom := WidePullbackCone.IsLimit.hom_ext hq (mul_after c.hom)
        (fun j ↦ mul_after (q j).hom) }

/-- The target base projection is the source base projection followed by `a`. -/
@[reassoc]
theorem widePullbackSelectedCospanRingMap_base :
    widePullbackSelectedCospanRingMap f g choose b p hw c q hz hq a r compat ≫ c = b ≫ a :=
  CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_base hq _ _ _)

/-- The target factor leg `j` is the selected source leg followed by `r j`. -/
@[reassoc]
theorem widePullbackSelectedCospanRingMap_π (j : J) :
    widePullbackSelectedCospanRingMap f g choose b p hw c q hz hq a r compat ≫ q j =
      p (choose j) ≫ r j :=
  CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_π hq _ _ _ j)

/-- Identity maps on the base and selected factors give the original fixed-base selector. -/
theorem widePullbackSelectedCospanRingMap_identity
    (c' : Q ⟶ A) (q' : ∀ j, Q ⟶ R (choose j))
    (hz' : ∀ j, (q' j).hom ≫ (f (choose j)).hom = c'.hom)
    (hq' : IsLimit (WidePullbackCone.mk c'.hom (fun j ↦ (q' j).hom) hz')) :
    widePullbackSelectedCospanRingMap f (fun j ↦ f (choose j)) choose b p hw c' q' hz' hq'
      (𝟙 A) (fun _ ↦ 𝟙 _) (fun _ ↦ by simp) =
      widePullbackFactorRingMap f choose b p hw c' q' hz' hq' := by
  let m := widePullbackSelectedCospanRingMap f (fun j ↦ f (choose j)) choose b p hw c' q' hz' hq'
    (𝟙 A) (fun _ ↦ 𝟙 _) (fun _ ↦ by simp)
  let m' := widePullbackFactorRingMap f choose b p hw c' q' hz' hq'
  change m = m'
  apply CommRingObjCat.hom_ext
  apply WidePullbackCone.IsLimit.hom_ext hq'
  · have h : m ≫ c' = m' ≫ c' := by
      dsimp only [m, m']
      rw [widePullbackSelectedCospanRingMap_base, widePullbackFactorRingMap_base, Category.comp_id]
    exact congrArg CommRingObjCat.Hom.hom h
  · intro j
    have h : m ≫ q' j = m' ≫ q' j := by
      dsimp only [m, m']
      rw [widePullbackSelectedCospanRingMap_π, widePullbackFactorRingMap_π, Category.comp_id]
    exact congrArg CommRingObjCat.Hom.hom h

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTupleEqualizer[(S j).X,k,n]]

variable (s : WidePullbackCone (fun i ↦ map k n (f i)))
  (t : WidePullbackCone (fun j ↦ map k n (g j))) (ht : IsLimit t)

include compat in
/-- The map of tuple cones is the native lift with base leg `s.base ≫ map k n a` and factor
legs `s.π (choose j) ≫ map k n (r j)`. -/
@[expose]
def widePullbackSelectedCospanTupleMap : s.pt ⟶ t.pt :=
  WidePullbackCone.IsLimit.lift ht (s.base ≫ map k n a)
    (fun j ↦ s.π (choose j) ≫ map k n (r j)) (fun j ↦ by
      rw [Category.assoc, ← map_comp, ← compat j, map_comp, ← Category.assoc, s.condition])

/-- The tuple map reads the changed base even when there are no target factors. -/
@[reassoc]
theorem widePullbackSelectedCospanTupleMap_base :
    widePullbackSelectedCospanTupleMap f g choose a r compat k n s t ht ≫ t.base =
      s.base ≫ map k n a := WidePullbackCone.IsLimit.lift_base ht _ _ _

/-- The tuple map reads each selected source factor through its own ring map. -/
@[reassoc]
theorem widePullbackSelectedCospanTupleMap_π (j : J) :
    widePullbackSelectedCospanTupleMap f g choose a r compat k n s t ht ≫ t.π j =
      s.π (choose j) ≫ map k n (r j) := WidePullbackCone.IsLimit.lift_π ht _ _ _ j

variable
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)]
  [HasTupleEqualizer[Q.X,k,n]]

/-- The wide pullback comparison for higher tuples is natural under a selected cospan
morphism, with no limit beyond the ones supplied for the source and target. -/
theorem widePullbackRingIso_selectedCospanNaturality
    (hp : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw)) (hs : IsLimit s) :
    map k n (widePullbackSelectedCospanRingMap f g choose b p hw c q hz hq a r compat) ≫
        (widePullbackRingIso k n g c q hz hq t ht).hom =
      (widePullbackRingIso k n f b p hw hp s hs).hom ≫
        widePullbackSelectedCospanTupleMap f g choose a r compat k n s t ht := by
  apply WidePullbackCone.IsLimit.hom_ext ht
  · simp only [Category.assoc, widePullbackRingIso_hom_base,
      widePullbackSelectedCospanTupleMap_base]
    rw [← Category.assoc, widePullbackRingIso_hom_base, ← map_comp, ← map_comp,
      widePullbackSelectedCospanRingMap_base]
  · intro j
    simp only [Category.assoc, widePullbackRingIso_hom_π, widePullbackSelectedCospanTupleMap_π]
    rw [← Category.assoc, widePullbackRingIso_hom_π, ← map_comp, ← map_comp,
      widePullbackSelectedCospanRingMap_π]

end CategoryTheory.higherInfinitesimalsTuple
