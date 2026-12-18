/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordPeriodModel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoKernelModel
public meta import Mathlib.Tactic

/-!
# The general positive-period model specializes to the original period two

The two original word maps give a finite length-two word. Its cyclic extension
is the original parity word, and its finite fold relation is the original
\((1-t^2)m-(w_0+w_1t)c\) relation.

Identity middle components give an actual native tower isomorphism. The
chosen-limit and native-kernel models are therefore connected to the original
period-two tower, with no outcome-comparison premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **The actual length-two finite word.** Retain \(w_0\) at index zero
and \(w_1\) at the other actual finite index.

Source: derived here. -/
def twoWord {M N : ModuleCat.{vM} R} (w₀ w₁ : N ⟶ M) (i : Fin 2) : N ⟶ M :=
  if i.val = 0 then w₀ else w₁

/-- **The cyclic word is the original parity word.** For the two
original maps and every actual index, the finite cyclic extension agrees with
the public period-two tower's word.

Source: derived here. -/
theorem cyclicWord_two {M N : ModuleCat.{vM} R} (w₀ w₁ : N ⟶ M) (n : ℕ) :
    cyclicWord (by decide : 0 < 2) (twoWord w₀ w₁) n = PeriodTwo.word w₀ w₁ n := rfl

/-- **The original middle bonds agree.** The general finite-word
triangular bond at period two is the actual original period-two module map,
including both component maps.

Source: derived here. -/
theorem bond_two (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) (n : ℕ) :
    bond M N t (cyclicWord (by decide : 0 < 2) (twoWord w₀ w₁)) n =
      PeriodTwo.bond M N t w₀ w₁ n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (t.hom z.1 +
    (cyclicWord (by decide : 0 < 2) (twoWord w₀ w₁) n).hom z.2, z.2) =
      (t.hom z.1 + (PeriodTwo.word w₀ w₁ n).hom z.2, z.2)
  rw [cyclicWord_two]

/-- **Actual general-to-original period-two tower isomorphism.**
Identity component maps intertwine the proved equal original bonds. This
is an isomorphism of actual functors and yields the original chosen-limit map.

Source: derived here. -/
def finiteTwoTowerIso (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    finiteTower M N t 2 (by decide) (twoWord w₀ w₁) ≅ PeriodTwo.tower M N t w₀ w₁ where
  hom := NatTrans.ofOpSequence (fun _ => 𝟙 _) (fun n => by
    change (tower M N t _).map (homOfLE (Nat.le_succ n)).op ≫ _ = _
    rw [tower_step, PeriodTwo.tower_step, Category.comp_id, Category.id_comp, bond_two])
  inv := NatTrans.ofOpSequence (fun _ => 𝟙 _) (fun n => by
    rw [PeriodTwo.tower_step]
    change _ = _ ≫ (tower M N t _).map (homOfLE (Nat.le_succ n)).op
    rw [tower_step, Category.comp_id, Category.id_comp, bond_two])
  hom_inv_id := by
    apply NatTrans.ext
    intro j
    simp
  inv_hom_id := by
    apply NatTrans.ext
    intro j
    simp

/-- **The general finite relation is the original period-two relation.**
Compute the actual two-step backward fold and preserve the original ordering
of \(w_1\) followed by \(t\).

Source: derived here. -/
theorem finiteRelation_two (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    finiteRelation M N t 2 (twoWord w₀ w₁) = PeriodTwo.relation M N t w₀ w₁ := by
  rw [← relation_cyclic M N t 2 (by decide) (twoWord w₀ w₁), relation_eq_first_sub_fold]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z.1 - (t.hom (t.hom z.1 + w₁.hom z.2) + w₀.hom z.2) =
    z.1 - t.hom (t.hom z.1) - w₀.hom z.2 - t.hom (w₁.hom z.2)
  rw [map_add]
  abel

/-- **The original period-two chosen limit has the general finite kernel
model.** Map the actual general model through the native chosen-limit tower
isomorphism and the proved original relation equality.

Source: derived here. -/
def originalTwoNativeKernelIso (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) (hleft : IsZero (limit (PeriodTwo.leftTower M t))) :
    limit (PeriodTwo.tower M N t w₀ w₁) ≅ kernel (PeriodTwo.relation M N t w₀ w₁) := by
  have e := finiteLimitNativeKernelIso M N t 2 (by decide) (twoWord w₀ w₁) hleft
  have e' : limit (finiteTower M N t 2 (by decide) (twoWord w₀ w₁)) ≅
      kernel (PeriodTwo.relation M N t w₀ w₁) := by
    simpa only [finiteRelation_two] using e
  exact ((lim (J := ℕᵒᵖ) (C := ModuleCat.{vM} R)).mapIso
    (finiteTwoTowerIso M N t w₀ w₁)).symm ≪≫ e'

end CategoryTheory.Limits.PeriodicGeneral
