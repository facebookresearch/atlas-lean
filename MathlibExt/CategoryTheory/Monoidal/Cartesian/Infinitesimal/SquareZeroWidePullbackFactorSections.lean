/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection

/-!
# Sections of fixed-base maps of wide pullbacks of square-zero disks

For a map preserving the index of each factor, right inverses over the base assemble
through the original wide fiber equivalences. The converse uses actual maps over the
base which fill every other target factor, not a distinguished point at one stage.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {B P Q : RingObjCat C} {R S : I → RingObjCat C}

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A
local notation "disk[" m "]" => map (RingObjCat.Hom.hom m)

variable [HasDisk[B.X]] [HasDisk[P.X]] [HasDisk[Q.X]]
  [∀ i, HasDisk[(R i).X]] [∀ i, HasDisk[(S i).X]]
  {f : ∀ i, R i ⟶ B} {g : ∀ i, S i ⟶ B}
  [HasWidePullback D[B.X] (fun i : I ↦ D[(R i).X]) (fun i ↦ disk[f i])]
  [HasWidePullback D[B.X] (fun i : I ↦ D[(S i).X]) (fun i ↦ disk[g i])]
  {b : P ⟶ B} {c : Q ⟶ B} {p : ∀ i, P ⟶ R i} {q : ∀ i, Q ⟶ S i}
  (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (hq : ∀ i, (q i).hom ≫ (g i).hom = c.hom)
  (limP : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp))
  (limQ : IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) hq))
  (k : ∀ i, R i ⟶ S i) (comm : ∀ i, k i ≫ g i = f i)
  (m : P ⟶ Q) (hm : m ≫ c = b) (legs : ∀ i, m ≫ q i = p i ≫ k i)

local notation "factorSection[" i "]" =>
  {s : D[RingObjCat.X (S i)] ⟶ D[RingObjCat.X (R i)] //
    s ≫ disk[k i] = 𝟙 _ ∧ s ≫ disk[f i] = disk[g i]}
local notation "wideSection" =>
  {s : D[Q.X] ⟶ D[P.X] // s ≫ disk[m] = 𝟙 _ ∧ s ≫ disk[b] = disk[c]}

/-- Sections of the factor disk maps over the base assemble to a section of the original
wide disk map, by reconstruction from its target projections. -/
def diskWidePullbackSectionOfFactors (sections : ∀ i, factorSection[i]) : wideSection := by
  let a : D[Q.X] ⟶ D[B.X] := disk[c]
  let basePoint : {x : D[Q.X] ⟶ D[Q.X] // x ≫ disk[c] = a} :=
    ⟨𝟙 _, Category.id_comp _⟩
  let target := diskWidePullbackFiberEquiv hq limQ a
  let source := diskWidePullbackFiberEquiv hp limP a
  let family (i : I) : {x : D[Q.X] ⟶ D[(R i).X] // x ≫ disk[f i] = a} :=
    ⟨(target basePoint i).val ≫ (sections i).val,
      (Category.assoc _ _ _).trans
        ((congrArg ((target basePoint i).val ≫ ·) (sections i).property.2).trans
          (target basePoint i).property)⟩
  have chosen : (fun i ↦ diskFiberMap (k i) (comm i) (family i)) = target basePoint := by
    funext i
    apply Subtype.ext
    change ((target basePoint i).val ≫ (sections i).val) ≫ disk[k i] = _
    rw [Category.assoc, (sections i).property.1, Category.comp_id]
  have comparison := diskWidePullbackFiberEquiv_symm_selectedMap hp hq limP limQ
    (id : I → I) k comm m hm legs a family
  change target.symm (fun i ↦ diskFiberMap (k i) (comm i) (family i)) =
    diskFiberMap m hm (source.symm family) at comparison
  rw [chosen, Equiv.symm_apply_apply] at comparison
  exact ⟨(source.symm family).val, congrArg Subtype.val comparison.symm,
    (source.symm family).property⟩

private def paddedTargetFamily (i : I)
    (pad : ∀ j, i ≠ j → {v : D[(S i).X] ⟶ D[(S j).X] // v ≫ disk[g j] = disk[g i]})
    (j : I) : {v : D[(S i).X] ⟶ D[(S j).X] // v ≫ disk[g j] = disk[g i]} := by
  classical
  exact if equal : i = j then by
    cases equal
    exact ⟨𝟙 _, Category.id_comp _⟩
  else pad j equal

/-- A wide section gives a section on a factor when every other target leg can be filled
by a map from that factor over the fixed base. -/
def diskWidePullbackFactorSection (i : I)
    (pad : ∀ j, i ≠ j → {v : D[(S i).X] ⟶ D[(S j).X] // v ≫ disk[g j] = disk[g i]})
    (sectionMap : wideSection) : factorSection[i] := by
  let a : D[(S i).X] ⟶ D[B.X] := disk[g i]
  let target := diskWidePullbackFiberEquiv hq limQ a
  let source := diskWidePullbackFiberEquiv hp limP a
  let family := paddedTargetFamily (g := g) i pad
  let padded := target.symm family
  let liftPoint : {x : D[(S i).X] ⟶ D[P.X] // x ≫ disk[b] = a} :=
    ⟨padded.val ≫ sectionMap.val, (Category.assoc _ _ _).trans
      ((congrArg (padded.val ≫ ·) sectionMap.property.2).trans padded.property)⟩
  have retract : diskFiberMap m hm liftPoint = padded := by
    apply Subtype.ext
    change (padded.val ≫ sectionMap.val) ≫ disk[m] = padded.val
    rw [Category.assoc, sectionMap.property.1, Category.comp_id]
  have comparison := diskWidePullbackFiberEquiv_selectedMap hp hq limP limQ
    (id : I → I) k comm m hm legs a liftPoint
  change target (diskFiberMap m hm liftPoint) =
    (fun j ↦ diskFiberMap (k j) (comm j) (source liftPoint j)) at comparison
  rw [retract, Equiv.apply_symm_apply] at comparison
  have at_i : (family i).val = 𝟙 _ := by
    dsimp only [family, paddedTargetFamily]
    rw [dite_eq_left rfl]
  have agrees := congrArg (fun y ↦ (y i).val) comparison
  exact ⟨(source liftPoint i).val, agrees.symm.trans at_i, (source liftPoint i).property⟩

include hp hq limP limQ comm hm legs in
/-- With padding maps over the base, the original wide disk map has a section over the
base exactly when all of the individual factor disk maps do. -/
theorem nonempty_diskWidePullbackSection_iff
    (pad : ∀ i j, i ≠ j →
      {v : D[(S i).X] ⟶ D[(S j).X] // v ≫ disk[g j] = disk[g i]}) :
    Nonempty wideSection ↔ ∀ i, Nonempty factorSection[i] := by
  constructor
  · rintro ⟨s⟩ i
    exact ⟨diskWidePullbackFactorSection hp hq limP limQ k comm m hm legs i (pad i) s⟩
  · intro sections
    exact ⟨diskWidePullbackSectionOfFactors hp hq limP limQ k comm m hm legs
      (fun i ↦ Classical.choice (sections i))⟩

end CategoryTheory.firstOrderInfinitesimals
