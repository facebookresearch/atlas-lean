/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackRing

/-!
# Flattening dependent blocks of wide pullbacks

For wide cospans over a fixed base, one can first take a wide pullback within each block
and then a wide pullback of the block base legs. Flattening gives a limit over all the
factors indexed by the dependent sum. The same comparison for ring objects commutes
with the maps on square-zero disks.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj MonObj RingObj

namespace CategoryTheory.Limits.WidePullbackCone

universe u v w x

variable {C : Type u} [Category.{v} C] {I : Type w} {J : I → Type x} {B : C}
  {R : ∀ i, J i → C} (f : ∀ i j, R i j ⟶ B)
  (inner : ∀ i, WidePullbackCone (f i)) (outer : WidePullbackCone (fun i ↦ (inner i).base))

/-- Flatten a cone of block tips, keeping its original base leg. -/
abbrev flattenBlocks : WidePullbackCone (fun j : Σ i, J i ↦ f j.1 j.2) :=
  WidePullbackCone.mk outer.base (fun j ↦ outer.π j.1 ≫ (inner j.1).π j.2) (fun j ↦ by
    rw [Category.assoc, (inner j.1).condition, outer.condition])

variable (hi : ∀ i, IsLimit (inner i)) (ho : IsLimit outer)

private def groupCone (s : WidePullbackCone (fun j : Σ i, J i ↦ f j.1 j.2)) :
    WidePullbackCone (fun i ↦ (inner i).base) :=
  WidePullbackCone.mk s.base (fun i ↦ WidePullbackCone.IsLimit.lift (hi i) s.base
    (fun j ↦ s.π ⟨i, j⟩) (fun j ↦ s.condition ⟨i, j⟩))
    (fun i ↦ WidePullbackCone.IsLimit.lift_base (hi i) _ _ _)

/-- A wide pullback of limiting blocks is limiting after flattening. In particular an empty
block uses the given base leg, with no factor conditions. -/
def flattenBlocksIsLimit : IsLimit (flattenBlocks f inner outer) := by
  let lift (s : WidePullbackCone (fun j : Σ i, J i ↦ f j.1 j.2)) : s.pt ⟶ outer.pt :=
    ho.lift (groupCone f inner hi s)
  have hb (s : WidePullbackCone (fun j : Σ i, J i ↦ f j.1 j.2)) :
      lift s ≫ outer.base = s.base := ho.fac _ none
  have hf (s : WidePullbackCone (fun j : Σ i, J i ↦ f j.1 j.2)) (j : Σ i, J i) :
      lift s ≫ (flattenBlocks f inner outer).π j = s.π j := by
    change lift s ≫ outer.π j.1 ≫ (inner j.1).π j.2 = _
    rw [← Category.assoc, show lift s ≫ outer.π j.1 = (groupCone f inner hi s).π j.1 from
      ho.fac _ (some j.1)]
    exact WidePullbackCone.IsLimit.lift_π (hi j.1) _ _ _ j.2
  refine WidePullbackCone.IsLimit.mk _ lift hb hf ?_
  intro s m hbase hfactor
  change s.pt ⟶ outer.pt at m
  change m ≫ outer.base = s.base at hbase
  change ∀ j : Σ i, J i, m ≫ outer.π j.1 ≫ (inner j.1).π j.2 = s.π j at hfactor
  apply WidePullbackCone.IsLimit.hom_ext ho
  · exact hbase.trans (hb s).symm
  · intro i
    apply WidePullbackCone.IsLimit.hom_ext (hi i)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (m ≫ ·) (outer.condition i)).trans
          (hbase.trans ((hb s).symm.trans
            ((congrArg (lift s ≫ ·) (outer.condition i)).symm.trans
              (Category.assoc _ _ _).symm))))
    · intro j
      have h : lift s ≫ outer.π i ≫ (inner i).π j = s.π ⟨i, j⟩ := hf s ⟨i, j⟩
      exact (Category.assoc _ _ _).trans
        ((hfactor ⟨i, j⟩).trans (h.symm.trans (Category.assoc _ _ _).symm))

end CategoryTheory.Limits.WidePullbackCone

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w x

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

private theorem isRingHom_of_wide_legs {J : Type*} {P Q B : RingObjCat C}
    {R : J → RingObjCat C} {f : ∀ j, R j ⟶ B} (b : Q ⟶ B) (p : ∀ j, Q ⟶ R j)
    {w : ∀ j, (p j).hom ≫ (f j).hom = b.hom}
    (h : IsLimit (WidePullbackCone.mk b.hom (fun j ↦ (p j).hom) w)) (m : P.X ⟶ Q.X)
    (hb : IsRingHom (m ≫ b.hom)) (hp : ∀ j, IsRingHom (m ≫ (p j).hom)) : IsRingHom m := by
  let _ := hb
  let (j : J) := hp j
  have hzero {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
      (ζ ≫ m) ≫ e = ζ ≫ e := by
    rw [Category.assoc, IsAddMonHom.zero_hom (m ≫ e), IsAddMonHom.zero_hom e]
  have hone {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
      (η ≫ m) ≫ e = η ≫ e := by
    rw [Category.assoc, IsMonHom.one_hom (m ≫ e), IsMonHom.one_hom e]
  have hadd {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
      (σ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ σ) ≫ e := by
    simp only [Category.assoc]
    rw [IsAddMonHom.add_hom (m ≫ e), IsAddMonHom.add_hom e, ← Category.assoc,
      tensorHom_comp_tensorHom]
  have hmul {E : C} [RingObj E] (e : Q.X ⟶ E) [IsRingHom e] [IsRingHom (m ≫ e)] :
      (μ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ μ) ≫ e := by
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom (m ≫ e), IsMonHom.mul_hom e, ← Category.assoc,
      tensorHom_comp_tensorHom]
  exact
    { zero_hom := WidePullbackCone.IsLimit.hom_ext h (hzero b.hom) (fun j ↦ hzero (p j).hom)
      one_hom := WidePullbackCone.IsLimit.hom_ext h (hone b.hom) (fun j ↦ hone (p j).hom)
      add_hom := WidePullbackCone.IsLimit.hom_ext h (hadd b.hom) (fun j ↦ hadd (p j).hom)
      mul_hom := WidePullbackCone.IsLimit.hom_ext h (hmul b.hom) (fun j ↦ hmul (p j).hom) }

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A

section DiskCone

variable {J : Type*} {P B : RingObjCat C} {R : J → RingObjCat C}
  (f : ∀ j, R j ⟶ B) (b : P ⟶ B) (p : ∀ j, P ⟶ R j)
  (w : ∀ j, (p j).hom ≫ (f j).hom = b.hom)
  [HasDisk[B.X]] [HasDisk[P.X]] [∀ j, HasDisk[(R j).X]]

/-- The cone on the original base and factor disk maps induced by a cone of ring maps. -/
def wideRingDiskCone : WidePullbackCone (fun j ↦ map (f j).hom) :=
  WidePullbackCone.mk (map b.hom) (fun j ↦ map (p j).hom) (fun j ↦ by
    refine (map_comp (p j).hom (f j).hom).symm.trans ?_
    have h : p j ≫ f j = b := RingObjCat.hom_ext (w j)
    exact congrArg (fun g : P ⟶ B ↦ map g.hom) h)

/-- The induced cone on disks of the ring objects is limiting by the native disk comparison. -/
def wideRingDiskConeIsLimit
    [HasWidePullback D[B.X] (fun j ↦ D[(R j).X]) (fun j ↦ map (f j).hom)]
    (h : IsLimit (WidePullbackCone.mk b.hom (fun j ↦ (p j).hom) w)) :
    IsLimit (wideRingDiskCone f b p w) :=
  IsLimit.ofIsoLimit (limit.isLimit _) (WidePullbackCone.ext (diskWidePullbackIso w h)
    (diskWidePullbackIso_hom_base w h) (diskWidePullbackIso_hom_π w h)).symm

end DiskCone

section Blocks

variable {I : Type w} {J : I → Type x} {B P Q : RingObjCat C}
  {U : I → RingObjCat C} {R : ∀ i, J i → RingObjCat C}
  (f : ∀ i j, R i j ⟶ B) (b : ∀ i, U i ⟶ B) (p : ∀ i j, U i ⟶ R i j)
  (w : ∀ i j, (p i j).hom ≫ (f i j).hom = (b i).hom)
  (c : P ⟶ B) (q : ∀ i, P ⟶ U i) (z : ∀ i, (q i).hom ≫ (b i).hom = c.hom)
  (d : Q ⟶ B) (r : ∀ j : Σ i, J i, Q ⟶ R j.1 j.2)
  (y : ∀ j, (r j).hom ≫ (f j.1 j.2).hom = d.hom)

private abbrev inner (i : I) : WidePullbackCone (fun j ↦ (f i j).hom) :=
  WidePullbackCone.mk (b i).hom (fun j ↦ (p i j).hom) (w i)
private abbrev outer : WidePullbackCone (fun i ↦ (b i).hom) :=
  WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) z
private abbrev flat : WidePullbackCone (fun j : Σ i, J i ↦ (f j.1 j.2).hom) :=
  WidePullbackCone.mk d.hom (fun j ↦ (r j).hom) y

variable (hi : ∀ i, IsLimit (WidePullbackCone.mk (b i).hom (fun j ↦ (p i j).hom) (w i)))
  (ho : IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) z))
  (hf : IsLimit (WidePullbackCone.mk d.hom (fun j ↦ (r j).hom) y))

private abbrev groupedCarrier : WidePullbackCone (fun j : Σ i, J i ↦ (f j.1 j.2).hom) :=
  WidePullbackCone.flattenBlocks (I := I) (J := J) (R := fun i j ↦ (R i j).X)
    (fun i j ↦ (f i j).hom) (inner f b p w) (outer b c q z)

private def carrierIso (d : Q ⟶ B) (r : ∀ j : Σ i, J i, Q ⟶ R j.1 j.2)
    (y : ∀ j, (r j).hom ≫ (f j.1 j.2).hom = d.hom)
    (hi : ∀ i, IsLimit (inner f b p w i)) (ho : IsLimit (outer b c q z))
    (hf : IsLimit (flat f d r y)) : P.X ≅ Q.X :=
  CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso
    (s := groupedCarrier f b p w c q z) (t := flat f d r y)
    (WidePullbackCone.flattenBlocksIsLimit (I := I) (J := J) (R := fun i j ↦ (R i j).X)
      (fun i j ↦ (f i j).hom) (inner f b p w) (outer b c q z) hi ho) hf

private def groupedCarrierLimit (hi : ∀ i, IsLimit (inner f b p w i))
    (ho : IsLimit (outer b c q z)) : IsLimit (groupedCarrier f b p w c q z) :=
  WidePullbackCone.flattenBlocksIsLimit (I := I) (J := J) (R := fun i j ↦ (R i j).X)
    (fun i j ↦ (f i j).hom) (inner f b p w) (outer b c q z) hi ho

/-- The two-stage and flattened supplied limits are isomorphic as ring objects.
The maps are the underlying limit comparisons on the same base and original factors. -/
def wideRingBlockIso (f : ∀ i j, R i j ⟶ B) (b : ∀ i, U i ⟶ B) (p : ∀ i j, U i ⟶ R i j)
    (w : ∀ i j, (p i j).hom ≫ (f i j).hom = (b i).hom)
    (c : P ⟶ B) (q : ∀ i, P ⟶ U i) (z : ∀ i, (q i).hom ≫ (b i).hom = c.hom)
    (d : Q ⟶ B) (r : ∀ j : Σ i, J i, Q ⟶ R j.1 j.2)
    (y : ∀ j, (r j).hom ≫ (f j.1 j.2).hom = d.hom)
    (hi : ∀ i, IsLimit (WidePullbackCone.mk (b i).hom (fun j ↦ (p i j).hom) (w i)))
    (ho : IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) z))
    (hf : IsLimit (WidePullbackCone.mk d.hom (fun j ↦ (r j).hom) y)) : P ≅ Q := by
  let hg := groupedCarrierLimit f b p w c q z hi ho
  let e := carrierIso f b p w c q z d r y hi ho hf
  have hb : e.hom ≫ d.hom = c.hom := IsLimit.conePointUniqueUpToIso_hom_comp hg hf none
  have hp (j : Σ i, J i) : e.hom ≫ (r j).hom = (q j.1 ≫ p j.1 j.2).hom :=
    IsLimit.conePointUniqueUpToIso_hom_comp hg hf (some j)
  have hb' : e.inv ≫ c.hom = d.hom := IsLimit.conePointUniqueUpToIso_inv_comp hg hf none
  have hp' (j : Σ i, J i) : e.inv ≫ (q j.1 ≫ p j.1 j.2).hom = (r j).hom :=
    IsLimit.conePointUniqueUpToIso_inv_comp hg hf (some j)
  let forward : P ⟶ Q :=
    { hom := e.hom
      isRingHom := isRingHom_of_wide_legs d r hf e.hom (hb.symm ▸ c.isRingHom)
        (fun j ↦ (hp j).symm ▸ (q j.1 ≫ p j.1 j.2).isRingHom) }
  let backward : Q ⟶ P :=
    { hom := e.inv
      isRingHom := isRingHom_of_wide_legs (f := fun j : Σ i, J i ↦ f j.1 j.2) c
        (fun j ↦ q j.1 ≫ p j.1 j.2) hg e.inv (hb'.symm ▸ d.isRingHom)
        (fun j ↦ (hp' j).symm ▸ (r j).isRingHom) }
  exact ({ hom := forward
           inv := backward
           hom_inv_id := RingObjCat.hom_ext e.hom_inv_id
           inv_hom_id := RingObjCat.hom_ext e.inv_hom_id } : P ≅ Q)

local notation "er" => (wideRingBlockIso f b p w c q z d r y hi ho hf)

private theorem carrier_hom_base (hf : IsLimit (flat f d r y)) :
    (carrierIso f b p w c q z d r y hi ho hf).hom ≫ d.hom = c.hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp (groupedCarrierLimit f b p w c q z hi ho) hf none

/-- The ring comparison retains the original base leg. -/
theorem wideRingBlockIso_hom_base : (er).hom ≫ d = c := by
  apply RingObjCat.hom_ext
  exact carrier_hom_base f b p w c q z d r y hi ho hf

/-- The flattened factor leg of the ring comparison is the corresponding composite leg. -/
theorem wideRingBlockIso_hom_π (j : Σ i, J i) : (er).hom ≫ r j = q j.1 ≫ p j.1 j.2 :=
  RingObjCat.hom_ext (IsLimit.conePointUniqueUpToIso_hom_comp
    (groupedCarrierLimit f b p w c q z hi ho) hf (some j))

variable [HasDisk[B.X]] [HasDisk[P.X]] [HasDisk[Q.X]]
  [∀ i, HasDisk[(U i).X]] [∀ i j, HasDisk[(R i j).X]]

private abbrev innerDisk (i : I) : WidePullbackCone (fun j ↦ map (f i j).hom) :=
  wideRingDiskCone (f i) (b i) (p i) (w i)
private abbrev outerDisk : WidePullbackCone (fun i ↦ map (b i).hom) := wideRingDiskCone b c q z
private abbrev flatDisk : WidePullbackCone (fun j : Σ i, J i ↦ map (f j.1 j.2).hom) :=
  wideRingDiskCone (fun j : Σ i, J i ↦ f j.1 j.2) d r y

variable (hiD : ∀ i, IsLimit (wideRingDiskCone (f i) (b i) (p i) (w i)))
  (hoD : IsLimit (wideRingDiskCone b c q z))
  (hfD : IsLimit (wideRingDiskCone (fun j : Σ i, J i ↦ f j.1 j.2) d r y))

private def groupedDiskLimit (hiD : ∀ i, IsLimit (innerDisk f b p w i))
    (hoD : IsLimit (outerDisk b c q z)) : IsLimit
      (WidePullbackCone.flattenBlocks (I := I) (J := J) (R := fun i j ↦ D[(R i j).X])
        (fun i j ↦ map (f i j).hom) (innerDisk f b p w) (outerDisk b c q z)) :=
  WidePullbackCone.flattenBlocksIsLimit (I := I) (J := J) (R := fun i j ↦ D[(R i j).X])
    (fun i j ↦ map (f i j).hom) (innerDisk f b p w) (outerDisk b c q z) hiD hoD

/-- The native disk comparison between the two-stage and flattened disk cones. -/
def wideDiskBlockIso (d : Q ⟶ B) (r : ∀ j : Σ i, J i, Q ⟶ R j.1 j.2)
    (y : ∀ j, (r j).hom ≫ (f j.1 j.2).hom = d.hom)
    (hiD : ∀ i, IsLimit (wideRingDiskCone (f i) (b i) (p i) (w i)))
    (hoD : IsLimit (wideRingDiskCone b c q z))
    (hfD : IsLimit (wideRingDiskCone (fun j : Σ i, J i ↦ f j.1 j.2) d r y)) : D[P.X] ≅ D[Q.X] :=
  CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso (groupedDiskLimit f b p w c q z hiD hoD) hfD

/-- Mapping the actual ring comparison on disks gives the native disk comparison. -/
theorem wideRingBlockIso_disk_hom :
    map (er).hom.hom = (wideDiskBlockIso f b p w c q z d r y hiD hoD hfD).hom := by
  let hg := groupedDiskLimit f b p w c q z hiD hoD
  apply WidePullbackCone.IsLimit.hom_ext hfD
  · change map (er).hom.hom ≫ map d.hom = _
    exact (map_comp (er).hom.hom d.hom).symm.trans
      ((congrArg (fun g : P ⟶ B ↦ map g.hom)
        (wideRingBlockIso_hom_base f b p w c q z d r y hi ho hf)).trans
          (IsLimit.conePointUniqueUpToIso_hom_comp hg hfD none).symm)
  · intro j
    change map (er).hom.hom ≫ map (r j).hom = _
    exact (map_comp (er).hom.hom (r j).hom).symm.trans
      ((congrArg (fun g : P ⟶ R j.1 j.2 ↦ map g.hom)
        (wideRingBlockIso_hom_π f b p w c q z d r y hi ho hf j)).trans
          ((map_comp (q j.1).hom (p j.1 j.2).hom).trans
            (IsLimit.conePointUniqueUpToIso_hom_comp hg hfD (some j)).symm))

/-- The inverse comparisons also agree as actual disk maps. -/
theorem wideRingBlockIso_disk_inv :
    map (er).inv.hom = (wideDiskBlockIso f b p w c q z d r y hiD hoD hfD).inv := by
  let disk := wideDiskBlockIso f b p w c q z d r y hiD hoD hfD
  apply (cancel_mono disk.hom).mp
  change map (er).inv.hom ≫ disk.hom = disk.inv ≫ disk.hom
  have hd : map (er).hom.hom = disk.hom :=
    wideRingBlockIso_disk_hom f b p w c q z d r y hi ho hf hiD hoD hfD
  rw [← hd, ← map_comp]
  have h : (er).inv ≫ (er).hom = 𝟙 Q := (er).inv_hom_id
  exact (congrArg (fun g : Q ⟶ Q ↦ map g.hom) h).trans
    ((map_id (R := Q.X)).trans (disk.inv_hom_id.symm.trans
      (congrArg (disk.inv ≫ ·) hd).symm))

end Blocks

end CategoryTheory.firstOrderInfinitesimals
