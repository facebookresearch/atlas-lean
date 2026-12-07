/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackBaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Iterated base change of wide limits of square-zero disks

The two changed diagrams may have different carrier objects. The original factor and
base projections specify the identifications given by vertical pullback pasting.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj MonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A
local notation "disk[" f "]" => map (RingObjCat.Hom.hom f)
local notation "U[" f "]" => RingObjCat.Hom.hom f

private theorem isRingHom_of_binary_legs {P Q X Y Z : RingObjCat C}
    {f : X ⟶ Z} {g : Y ⟶ Z} (l : Q ⟶ X) (r : Q ⟶ Y)
    {comm : U[l] ≫ U[f] = U[r] ≫ U[g]}
    (lim : IsLimit (PullbackCone.mk U[l] U[r] comm)) (m : P.X ⟶ Q.X)
    [IsRingHom (m ≫ U[l])] [IsRingHom (m ≫ U[r])] : IsRingHom m := by
  have hz {A : RingObjCat C} (e : Q ⟶ A) [IsRingHom (m ≫ U[e])] :
      (ζ ≫ m) ≫ U[e] = ζ ≫ U[e] := by
    rw [Category.assoc, IsAddMonHom.zero_hom (m ≫ U[e]), IsAddMonHom.zero_hom U[e]]
  have ho {A : RingObjCat C} (e : Q ⟶ A) [IsRingHom (m ≫ U[e])] :
      (η ≫ m) ≫ U[e] = η ≫ U[e] := by
    rw [Category.assoc, IsMonHom.one_hom (m ≫ U[e]), IsMonHom.one_hom U[e]]
  have ha {A : RingObjCat C} (e : Q ⟶ A) [IsRingHom (m ≫ U[e])] :
      (σ ≫ m) ≫ U[e] = ((m ⊗ₘ m) ≫ σ) ≫ U[e] := by
    simp only [Category.assoc]
    rw [IsAddMonHom.add_hom (m ≫ U[e]), IsAddMonHom.add_hom U[e], ← Category.assoc,
      tensorHom_comp_tensorHom]
  have hm {A : RingObjCat C} (e : Q ⟶ A) [IsRingHom (m ≫ U[e])] :
      (μ ≫ m) ≫ U[e] = ((m ⊗ₘ m) ≫ μ) ≫ U[e] := by
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom (m ≫ U[e]), IsMonHom.mul_hom U[e], ← Category.assoc,
      tensorHom_comp_tensorHom]
  exact
    { zero_hom := PullbackCone.IsLimit.hom_ext lim (hz l) (hz r)
      one_hom := PullbackCone.IsLimit.hom_ext lim (ho l) (ho r)
      add_hom := PullbackCone.IsLimit.hom_ext lim (ha l) (ha r)
      mul_hom := PullbackCone.IsLimit.hom_ext lim (hm l) (hm r) }

section Supplied

variable {J : Type w} {B B' : RingObjCat C} {R S : J → RingObjCat C}
  {f : ∀ j, R j ⟶ B} {d : ∀ j, S j ⟶ B'}

/-- The carrier cone with exactly the projections of the supplied ring cone. -/
abbrev wideRingCarrierCone (s : WidePullbackCone f) : WidePullbackCone (fun j ↦ U[f j]) :=
  WidePullbackCone.mk U[s.base] (fun j ↦ U[s.π j])
    (fun j ↦ congrArg RingObjCat.Hom.hom (s.condition j))

/-- The supplied binary pullback cones on the wide cone point and each factor, with
commuting maps between the two wide ring cones. Limit witnesses refer to the carrier cones. -/
structure WideRingBaseChange (s : WidePullbackCone f) (t : WidePullbackCone d) (g : B' ⟶ B) where
  /-- The map from the changed cone point to the original cone point. -/
  total : t.pt ⟶ s.pt
  /-- The maps from changed factors to the original factors. -/
  factor : ∀ j, S j ⟶ R j
  /-- Commutativity of the binary cone on the wide cone point. -/
  totalComm : U[total] ≫ U[s.base] = U[t.base] ≫ U[g]
  /-- Commutativity of each binary cone on a factor. -/
  factorComm : ∀ j, U[factor j] ≫ U[f j] = U[d j] ≫ U[g]
  /-- The cone on the wide cone point is a carrier pullback. -/
  totalLimit : IsLimit (PullbackCone.mk U[total] U[t.base] totalComm)
  /-- Each factor cone is a carrier pullback. -/
  factorLimit : ∀ j, IsLimit (PullbackCone.mk U[factor j] U[d j] (factorComm j))
  /-- Projection to an old factor commutes with the supplied comparison legs. -/
  compatible : ∀ j, t.π j ≫ factor j = total ≫ s.π j

variable {s : WidePullbackCone f} {t : WidePullbackCone d} {g : B' ⟶ B}
  (z : WideRingBaseChange s t g)
  [HasDisk[B.X]] [HasDisk[B'.X]] [HasDisk[t.pt.X]]
  [∀ j, HasDisk[(R j).X]] [∀ j, HasDisk[(S j).X]]
  [HasWidePullback D[B.X] (fun j ↦ D[(R j).X]) (fun j ↦ disk[f j])]
  [HasWidePullback D[B'.X] (fun j ↦ D[(S j).X]) (fun j ↦ disk[d j])]
  [HasPullback (WidePullback.base (fun j ↦ disk[f j])) (disk[g])]

/-- The one-step disk base-change comparison on the supplied ring cones. -/
abbrev WideRingBaseChange.diskIso (lim : IsLimit (wideRingCarrierCone s)) :
    widePullback D[B'.X] (fun j ↦ D[(S j).X]) (fun j ↦ disk[d j]) ≅
    pullback (WidePullback.base (fun j ↦ disk[f j])) (disk[g]) :=
  diskWideBaseChangeIso (fun j ↦ congrArg RingObjCat.Hom.hom (s.condition j)) lim
    z.totalComm z.totalLimit z.factorComm z.factorLimit
    (fun j ↦ congrArg RingObjCat.Hom.hom (t.condition j))
    (fun j ↦ congrArg RingObjCat.Hom.hom (z.compatible j))

end Supplied

private def pasteRingIso {X Y Z Z' P Q V : RingObjCat C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (g' : Z' ⟶ Y)
    (left : P ⟶ X) (right : P ⟶ Y) (left' : Q ⟶ P) (right' : Q ⟶ Z')
    (directLeft : V ⟶ X) (directRight : V ⟶ Z')
    (w : U[left] ≫ U[f] = U[right] ≫ U[g])
    (w' : U[left'] ≫ U[right] = U[right'] ≫ U[g'])
    (wv : U[directLeft] ≫ U[f] = U[directRight] ≫ (U[g'] ≫ U[g]))
    (h : IsLimit (PullbackCone.mk U[left] U[right] w))
    (h' : IsLimit (PullbackCone.mk U[left'] U[right'] w'))
    (hv : IsLimit (PullbackCone.mk U[directLeft] U[directRight] wv)) :
    {e : Q ≅ V // e.hom ≫ directLeft = left' ≫ left ∧ e.hom ≫ directRight = right'} := by
  let pasted := pasteVertIsPullback rfl h h'
  let e : Q.X ≅ V.X := IsLimit.conePointUniqueUpToIso pasted hv
  have ef : e.hom ≫ U[directLeft] = U[left'] ≫ U[left] :=
    IsLimit.conePointUniqueUpToIso_hom_comp pasted hv WalkingCospan.left
  have es : e.hom ≫ U[directRight] = U[right'] :=
    IsLimit.conePointUniqueUpToIso_hom_comp pasted hv WalkingCospan.right
  have ebf : e.inv ≫ (U[left'] ≫ U[left]) = U[directLeft] :=
    IsLimit.conePointUniqueUpToIso_inv_comp pasted hv WalkingCospan.left
  have ebs : e.inv ≫ U[right'] = U[directRight] :=
    IsLimit.conePointUniqueUpToIso_inv_comp pasted hv WalkingCospan.right
  let : IsRingHom (e.hom ≫ U[directLeft]) := ef.symm ▸ (left' ≫ left).isRingHom
  let : IsRingHom (e.hom ≫ U[directRight]) := es.symm ▸ right'.isRingHom
  let : IsRingHom (e.inv ≫ U[left' ≫ left]) := ebf.symm ▸ directLeft.isRingHom
  let : IsRingHom (e.inv ≫ U[right']) := ebs.symm ▸ directRight.isRingHom
  let eh : Q ⟶ V :=
    { hom := e.hom
      isRingHom := isRingHom_of_binary_legs (f := f) (g := g' ≫ g) directLeft directRight
        (comm := wv) hv e.hom }
  let ei : V ⟶ Q :=
    { hom := e.inv
      isRingHom := isRingHom_of_binary_legs (f := f) (g := g' ≫ g) (left' ≫ left) right'
        pasted e.inv }
  let iso : Q ≅ V :=
    { hom := eh
      inv := ei
      hom_inv_id := RingObjCat.hom_ext e.hom_inv_id
      inv_hom_id := RingObjCat.hom_ext e.inv_hom_id }
  exact ⟨iso, RingObjCat.hom_ext ef, RingObjCat.hom_ext es⟩

section NativeDiskPasting

variable {A A' X Y Z : C} (b : A ⟶ Z) (g : X ⟶ Z) (g' : Y ⟶ X) (composite : Y ⟶ Z)
  (d : A' ⟶ X) [HasPullback b g] [HasPullback d g']
  [HasPullback (pullback.snd b g) g'] [HasPullback b (g' ≫ g)] [HasPullback b composite]
  (e : A' ⟶ pullback b g) (over : e ≫ pullback.snd b g = d) (agree : g' ≫ g = composite)

private def nativeDiskPaste : pullback d g' ⟶ pullback b composite :=
  pullback.map d g' (pullback.snd b g) g' e (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, over]) (by simp) ≫
  (pullbackLeftPullbackSndIso b g g').hom ≫ (pullback.congrHom rfl agree).hom

omit [CartesianMonoidalCategory C] [BraidedCategory C] [HasPullback b (g' ≫ g)] in
@[reassoc]
private theorem nativeDiskPaste_fst : nativeDiskPaste b g g' composite d e over agree ≫
    pullback.fst b composite = pullback.fst d g' ≫ e ≫ pullback.fst b g := by
  simp [nativeDiskPaste, pullback.map]

omit [CartesianMonoidalCategory C] [BraidedCategory C] [HasPullback b (g' ≫ g)] in
private theorem nativeDiskPaste_snd : nativeDiskPaste b g g' composite d e over agree ≫
    pullback.snd b composite = pullback.snd d g' := by
  simp [nativeDiskPaste, pullback.map]

end NativeDiskPasting

section Iterated

variable {J : Type w} {B₀ B₁ B₂ : RingObjCat C} {R₀ R₁ R₂ R₃ : J → RingObjCat C}
  {f₀ : ∀ j, R₀ j ⟶ B₀} {f₁ : ∀ j, R₁ j ⟶ B₁}
  {f₂ : ∀ j, R₂ j ⟶ B₂} {f₃ : ∀ j, R₃ j ⟶ B₂}
  {s₀ : WidePullbackCone f₀} {s₁ : WidePullbackCone f₁}
  {s₂ : WidePullbackCone f₂} {s₃ : WidePullbackCone f₃}
  {g₁ : B₁ ⟶ B₀} {g₂ : B₂ ⟶ B₁}
  (z₁ : WideRingBaseChange s₀ s₁ g₁) (z₂ : WideRingBaseChange s₁ s₂ g₂)
  (z₃ : WideRingBaseChange s₀ s₃ (g₂ ≫ g₁))

/-- Native carrier pasting identifies the successive and direct wide cone points,
retaining the composite projection to the old point and the projection to the final base. -/
def wideRingBaseChangeTotalPaste : {e : s₂.pt ≅ s₃.pt //
    e.hom ≫ z₃.total = z₂.total ≫ z₁.total ∧ e.hom ≫ s₃.base = s₂.base} :=
  pasteRingIso s₀.base g₁ g₂ z₁.total s₁.base z₂.total s₂.base z₃.total s₃.base
    z₁.totalComm z₂.totalComm z₃.totalComm z₁.totalLimit z₂.totalLimit z₃.totalLimit

/-- Native carrier pasting identifies each successive factor with its independently
chosen direct pullback, preserving both pasted projections. -/
def wideRingBaseChangeFactorPaste (j : J) : {e : R₂ j ≅ R₃ j //
    e.hom ≫ z₃.factor j = z₂.factor j ≫ z₁.factor j ∧ e.hom ≫ f₃ j = f₂ j} :=
  pasteRingIso (f₀ j) g₁ g₂ (z₁.factor j) (f₁ j) (z₂.factor j) (f₂ j) (z₃.factor j) (f₃ j)
    (z₁.factorComm j) (z₂.factorComm j) (z₃.factorComm j)
    (z₁.factorLimit j) (z₂.factorLimit j) (z₃.factorLimit j)

/-- Pasting transports the actual wide cone factor legs as well as the binary ones. -/
theorem wideRingBaseChangePaste_π (j : J) :
    (wideRingBaseChangeTotalPaste z₁ z₂ z₃).val.hom ≫ s₃.π j =
      s₂.π j ≫ (wideRingBaseChangeFactorPaste z₁ z₂ z₃ j).val.hom := by
  let total := wideRingBaseChangeTotalPaste z₁ z₂ z₃
  let factor := wideRingBaseChangeFactorPaste z₁ z₂ z₃ j
  have l₁ : (total.val.hom ≫ s₃.π j) ≫ z₃.factor j =
      z₂.total ≫ z₁.total ≫ s₀.π j := by
    rw [Category.assoc, z₃.compatible, ← Category.assoc, total.property.1, Category.assoc]
  have l₂ : (s₂.π j ≫ factor.val.hom) ≫ z₃.factor j =
      z₂.total ≫ z₁.total ≫ s₀.π j := by
    rw [Category.assoc, factor.property.1, ← Category.assoc, z₂.compatible,
      Category.assoc, z₁.compatible]
  have r₁ : (total.val.hom ≫ s₃.π j) ≫ f₃ j = s₂.base := by
    rw [Category.assoc, s₃.condition, total.property.2]
  have r₂ : (s₂.π j ≫ factor.val.hom) ≫ f₃ j = s₂.base := by
    rw [Category.assoc, factor.property.2, s₂.condition]
  apply RingObjCat.hom_ext
  exact PullbackCone.IsLimit.hom_ext (z₃.factorLimit j)
    (congrArg RingObjCat.Hom.hom (l₁.trans l₂.symm))
    (congrArg RingObjCat.Hom.hom (r₁.trans r₂.symm))

variable [HasDisk[B₀.X]] [HasDisk[B₁.X]] [HasDisk[B₂.X]]
  [HasDisk[s₁.pt.X]] [HasDisk[s₂.pt.X]] [HasDisk[s₃.pt.X]]
  [∀ j, HasDisk[(R₀ j).X]] [∀ j, HasDisk[(R₁ j).X]]
  [∀ j, HasDisk[(R₂ j).X]] [∀ j, HasDisk[(R₃ j).X]]

private abbrev diskArrows {J : Type w} {B : RingObjCat C} {R : J → RingObjCat C}
    [HasDisk[B.X]] [∀ j, HasDisk[(R j).X]] (f : ∀ j, R j ⟶ B) (j : J) := disk[f j]

private abbrev wideDiskOf {J : Type w} {B : RingObjCat C} {R : J → RingObjCat C}
    [HasDisk[B.X]] [∀ j, HasDisk[(R j).X]] (f : ∀ j, R j ⟶ B)
    [h : HasWidePullback D[B.X] (fun j ↦ D[(R j).X]) (diskArrows f)] : C :=
  @widePullback J C _ D[B.X] (fun j ↦ D[(R j).X]) (diskArrows f) h

private abbrev wideBaseOf {J : Type w} {B : RingObjCat C} {R : J → RingObjCat C}
    [HasDisk[B.X]] [∀ j, HasDisk[(R j).X]] (f : ∀ j, R j ⟶ B)
    [h : HasWidePullback D[B.X] (fun j ↦ D[(R j).X]) (diskArrows f)] : wideDiskOf f ⟶ D[B.X] :=
  @WidePullback.base J C _ D[B.X] (fun j ↦ D[(R j).X]) (diskArrows f) h

private abbrev wideFactorOf {J : Type w} {B : RingObjCat C} {R : J → RingObjCat C}
    [HasDisk[B.X]] [∀ j, HasDisk[(R j).X]] (f : ∀ j, R j ⟶ B)
    [h : HasWidePullback D[B.X] (fun j ↦ D[(R j).X]) (diskArrows f)] (j : J) :
    wideDiskOf f ⟶ D[(R j).X] :=
  @WidePullback.π J C _ D[B.X] (fun j ↦ D[(R j).X]) (diskArrows f) h j

variable [wide₀ : HasWidePullback D[B₀.X] (fun j : J ↦ D[(R₀ j).X]) (fun j ↦ disk[f₀ j])]
  [wide₁ : HasWidePullback D[B₁.X] (fun j : J ↦ D[(R₁ j).X]) (fun j ↦ disk[f₁ j])]
  [wide₂ : HasWidePullback D[B₂.X] (fun j : J ↦ D[(R₂ j).X]) (fun j ↦ disk[f₂ j])]
  [wide₃ : HasWidePullback D[B₂.X] (fun j : J ↦ D[(R₃ j).X]) (fun j ↦ disk[f₃ j])]

local notation "b₀" => (wideBaseOf f₀)
local notation "b₁" => (wideBaseOf f₁)
local notation "b₂" => (wideBaseOf f₂)
local notation "b₃" => (wideBaseOf f₃)
local notation "k" j => (Iso.hom (Subtype.val (wideRingBaseChangeFactorPaste z₁ z₂ z₃ j)))

private theorem disk_ringHom_comp_eq {A X Y E : RingObjCat C}
    [HasDisk[A.X]] [HasDisk[X.X]] [HasDisk[Y.X]] [HasDisk[E.X]]
    {p : A ⟶ X} {q : X ⟶ E} {p' : A ⟶ Y} {q' : Y ⟶ E} (h : p ≫ q = p' ≫ q') :
    disk[p] ≫ disk[q] = disk[p'] ≫ disk[q'] :=
  (map_comp U[p] U[q]).symm.trans
    ((congrArg (fun f : A ⟶ E ↦ disk[f]) h).trans (map_comp U[p'] U[q']))

/-- The native wide limit map transporting each final disk factor through the actual
carrier pasting isomorphism and retaining the final base. -/
def diskWideBaseChangePasteMap :
    @widePullback J C _ D[B₂.X] (fun j ↦ D[(R₂ j).X]) (fun j ↦ disk[f₂ j]) wide₂ ⟶
      @widePullback J C _ D[B₂.X] (fun j ↦ D[(R₃ j).X]) (fun j ↦ disk[f₃ j]) wide₃ :=
  WidePullback.lift (arrows := diskArrows f₃) b₂
    (fun j ↦ wideFactorOf f₂ j ≫ disk[k j]) (by
    intro j
    have he : disk[k j] ≫ disk[f₃ j] = disk[f₂ j] :=
      (map_comp U[k j] U[f₃ j]).symm.trans
        (congrArg (fun f : R₂ j ⟶ B₂ ↦ disk[f])
          (wideRingBaseChangeFactorPaste z₁ z₂ z₃ j).property.2)
    rw [Category.assoc, he, WidePullback.π_arrow])

variable [HasPullback (WidePullback.base (fun j : J ↦ disk[f₀ j])) (disk[g₁])]
  [HasPullback (WidePullback.base (fun j : J ↦ disk[f₁ j])) (disk[g₂])]
  [HasPullback (pullback.snd (WidePullback.base (fun j : J ↦ disk[f₀ j])) (disk[g₁]))
    (disk[g₂])]
  [HasPullback (WidePullback.base (fun j : J ↦ disk[f₀ j])) (disk[g₂ ≫ g₁])]
  (lim₀ : IsLimit (wideRingCarrierCone s₀)) (lim₁ : IsLimit (wideRingCarrierCone s₁))

private theorem comparison_snd (z : WideRingBaseChange s₀ s₁ g₁) :
    (z.diskIso lim₀).hom ≫ pullback.snd b₀ (disk[g₁]) = b₁ :=
  diskWideBaseChangeIso_hom_snd _ _ _ _ _ _ _ _

/-- The successive one-step comparisons followed by the native binary pullback
pasting map and the transport along functoriality of the disk maps. -/
def diskWideIteratedBaseChangeHom :
    @widePullback J C _ D[B₂.X] (fun j ↦ D[(R₂ j).X]) (fun j ↦ disk[f₂ j]) wide₂ ⟶
      pullback (WidePullback.base (fun j : J ↦ disk[f₀ j])) (disk[g₂ ≫ g₁]) :=
  (z₂.diskIso lim₁).hom ≫ nativeDiskPaste b₀ (disk[g₁]) (disk[g₂]) (disk[g₂ ≫ g₁])
    b₁ (z₁.diskIso lim₀).hom (comparison_snd lim₀ z₁) (map_comp U[g₂] U[g₁]).symm

/-- Successive and direct disk base change agree after transport by the original
pasted factor maps. The final base projection is retained even for an empty family. -/
theorem diskWideBaseChange_paste :
    diskWideBaseChangePasteMap z₁ z₂ z₃ ≫ (z₃.diskIso lim₀).hom =
      diskWideIteratedBaseChangeHom z₁ z₂ lim₀ lim₁ := by
  let a := diskWideBaseChangePasteMap z₁ z₂ z₃
  let left := a ≫ (z₃.diskIso lim₀).hom
  let right := diskWideIteratedBaseChangeHom z₁ z₂ lim₀ lim₁
  let fst := pullback.fst b₀ (disk[g₂ ≫ g₁])
  let snd := pullback.snd b₀ (disk[g₂ ≫ g₁])
  have hl : left ≫ snd = b₂ := by
    change (a ≫ (z₃.diskIso lim₀).hom) ≫ snd = b₂
    have hd : (z₃.diskIso lim₀).hom ≫ snd = b₃ :=
      diskWideBaseChangeIso_hom_snd _ _ _ _ _ _ _ _
    rw [Category.assoc, hd]
    exact WidePullback.lift_base _ _ _ _
  have hr : right ≫ snd = b₂ := by
    have hd : (z₂.diskIso lim₁).hom ≫ pullback.snd b₁ (disk[g₂]) = b₂ :=
      diskWideBaseChangeIso_hom_snd _ _ _ _ _ _ _ _
    change diskWideIteratedBaseChangeHom z₁ z₂ lim₀ lim₁ ≫
      pullback.snd b₀ (disk[g₂ ≫ g₁]) = b₂
    rw [diskWideIteratedBaseChangeHom, Category.assoc, nativeDiskPaste_snd]
    exact hd
  apply pullback.hom_ext
  · change left ≫ fst = right ≫ fst
    apply WidePullback.hom_ext (diskArrows f₀)
    · intro j
      have hd₃ : (z₃.diskIso lim₀).hom ≫ fst ≫ wideFactorOf f₀ j =
          wideFactorOf f₃ j ≫ disk[z₃.factor j] :=
        diskWideBaseChangeIso_hom_π _ _ _ _ _ _ _ _ j
      have hd₁ : (z₁.diskIso lim₀).hom ≫ pullback.fst b₀ (disk[g₁]) ≫ wideFactorOf f₀ j =
          wideFactorOf f₁ j ≫ disk[z₁.factor j] :=
        diskWideBaseChangeIso_hom_π _ _ _ _ _ _ _ _ j
      have hd₂ : (z₂.diskIso lim₁).hom ≫ pullback.fst b₁ (disk[g₂]) ≫ wideFactorOf f₁ j =
          wideFactorOf f₂ j ≫ disk[z₂.factor j] :=
        diskWideBaseChangeIso_hom_π _ _ _ _ _ _ _ _ j
      have he : disk[k j] ≫ disk[z₃.factor j] =
          disk[z₂.factor j] ≫ disk[z₁.factor j] :=
        disk_ringHom_comp_eq (wideRingBaseChangeFactorPaste z₁ z₂ z₃ j).property.1
      calc
        (left ≫ fst) ≫ wideFactorOf f₀ j =
            wideFactorOf f₂ j ≫ disk[z₂.factor j] ≫ disk[z₁.factor j] := by
          simp only [left, Category.assoc, hd₃]
          rw [← Category.assoc a, show a ≫ wideFactorOf f₃ j =
            wideFactorOf f₂ j ≫ disk[k j] from WidePullback.lift_π _ _ _ _ j,
            Category.assoc, he]
        _ = (right ≫ fst) ≫ wideFactorOf f₀ j := by
          have hd₂' := congrArg (· ≫ disk[z₁.factor j]) hd₂
          simp only [Category.assoc] at hd₂'
          change _ = (diskWideIteratedBaseChangeHom z₁ z₂ lim₀ lim₁ ≫
            pullback.fst b₀ (disk[g₂ ≫ g₁])) ≫ wideFactorOf f₀ j
          rw [diskWideIteratedBaseChangeHom, Category.assoc, Category.assoc,
            nativeDiskPaste_fst_assoc, hd₁]
          exact hd₂'.symm
    · change (left ≫ fst) ≫ b₀ = (right ≫ fst) ≫ b₀
      have hbase : fst ≫ b₀ = snd ≫ disk[g₂ ≫ g₁] := pullback.condition
      calc
        (left ≫ fst) ≫ b₀ = b₂ ≫ disk[g₂ ≫ g₁] := by
          rw [Category.assoc, hbase, ← Category.assoc, hl]
        _ = (right ≫ fst) ≫ b₀ := by
          rw [Category.assoc, hbase, ← Category.assoc, hr]
  · exact hl.trans hr.symm

end Iterated

end CategoryTheory.firstOrderInfinitesimals
