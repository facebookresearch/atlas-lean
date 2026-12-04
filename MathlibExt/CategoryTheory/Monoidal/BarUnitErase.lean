/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.FiniteCube
public import MathlibExt.CategoryTheory.Monad.BarCutPowerRecursion

/-!
# Erasing the actual unit slots of an ordered bar tensor cube

Every unselected cube slot is the original tensor unit; selected slots
are the original algebra object in their original order. Original unitors
and tensor maps remove those unit slots and produce the tensor power of
the number of actual retained cuts. This construction uses no symmetry
or commutativity of the coefficient object.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe u v

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory.BarUnitErase

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The original algebra letter occurs precisely in the retained-cut slots. -/
def letter (A : C) {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : C :=
  if i ∈ S then A else 𝟙_ C

/-- The original left-associated ordered tensor power keeps its empty unit. -/
def power (A : C) (n : ℕ) : C := OrderedTensor.obj (fun _ : Fin n => A)

private theorem card_lower {n : ℕ} (S : FiniteCube.Index n) :
    (FiniteCube.lower S).card = S.card := Finset.card_map _

private theorem card_upper {n : ℕ} (S : FiniteCube.Index n) :
    (FiniteCube.upper S).card = S.card + 1 := by
  rw [FiniteCube.upper, Finset.card_insert_of_notMem (FiniteCube.notMem_last_lower S), card_lower]

theorem card_of_last_mem {n : ℕ} (S : FiniteCube.Index (n + 1))
    (h : Fin.last n ∈ S) : S.card = (FiniteCube.«prefix» S).card + 1 :=
  (congrArg Finset.card (FiniteCube.eq_upper_prefix S h)).trans (card_upper _)

theorem card_of_last_not_mem {n : ℕ} (S : FiniteCube.Index (n + 1))
    (h : Fin.last n ∉ S) : S.card = (FiniteCube.«prefix» S).card :=
  (congrArg Finset.card (FiniteCube.eq_lower_prefix S h)).trans (card_lower _)

/-- Original unitors remove exactly the unselected slots, preserving the
order of every retained algebra letter and the original degree-zero unit. -/
def eraseIso (A : C) : {n : ℕ} → (S : Finset (Fin n)) →
    OrderedTensor.obj (letter A S) ≅ power A S.card
  | 0, S => by
      have hS : S = ∅ := Finset.ext fun i => i.elim0
      cases hS
      exact Iso.refl _
  | n + 1, S => by
      have hp : (fun i : Fin n => letter A S i.castSucc) =
          letter A (FiniteCube.«prefix» S) := by
        funext i
        simp only [letter, FiniteCube.mem_prefix]
      let ep : OrderedTensor.obj (fun i : Fin n => letter A S i.castSucc) ≅
          power A (FiniteCube.«prefix» S).card :=
        eqToIso (congrArg OrderedTensor.obj hp) ≪≫ eraseIso A (FiniteCube.«prefix» S)
      by_cases h : Fin.last n ∈ S
      · let el : letter A S (Fin.last n) ≅ A := eqToIso (by simp only [letter, ite_eq_left h])
        exact (tensorRight (letter A S (Fin.last n))).mapIso ep ≪≫
          (tensorLeft (power A (FiniteCube.«prefix» S).card)).mapIso el ≪≫
            eqToIso (congrArg (power A) (card_of_last_mem S h).symm)
      · let el : letter A S (Fin.last n) ≅ 𝟙_ C := eqToIso (by simp only [letter, ite_eq_right h])
        exact (tensorRight (letter A S (Fin.last n))).mapIso ep ≪≫
          (tensorLeft (power A (FiniteCube.«prefix» S).card)).mapIso el ≪≫
            (ρ_ (power A (FiniteCube.«prefix» S).card)) ≪≫
              eqToIso (congrArg (power A) (card_of_last_not_mem S h).symm)

/-- The complete retained-cut tensor cube has the same actual power and full original degree. -/
def topIso (A : C) (n : ℕ) :
    OrderedTensor.obj (letter A (Finset.univ : Finset (Fin n))) ≅ power A n :=
  eraseIso A Finset.univ ≪≫ eqToIso (congrArg (power A) (by simp))

end CategoryTheory.MonoidalCategory.BarUnitErase

namespace CategoryTheory.MonoidalCategory.BarUnitErase

open CategoryTheory.Monad.BarTensorPowerWords CategoryTheory.Monad.BarCutPowerRecursion
open scoped CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Each unselected original slot is filled by the literal monoid unit;
selected slots retain the original monoid identity. -/
def fillLetter (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    letter M S i ⟶ M :=
  if h : i ∈ S then eqToHom (by simp only [letter, ite_eq_left h])
  else eqToHom (by simp only [letter, ite_eq_right h]) ≫ η[M]

private theorem fillLetter_selected (M : C) [MonObj M] {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) (h : i ∈ S) :
    HEq (fillLetter M S i) (𝟙 M) := by
  simp only [fillLetter, dite_eq_left h]
  exact eqToHom_heq_id_cod _ _ _

private theorem fillLetter_unselected (M : C) [MonObj M] {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) (h : i ∉ S) :
    HEq (fillLetter M S i) η[M] := by
  simp only [fillLetter, dite_eq_right h, eqToHom_comp_heq_iff]
  rfl

/-- Tensor every original slot map into the original complete ordered power. -/
def fullMap (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin n)) :
    OrderedTensor.obj (letter M S) ⟶ power M n :=
  OrderedTensor.map (fillLetter M S)

private theorem map_source_cast {n : ℕ} {X Y : Fin n → C} {M : C} (h : X = Y)
    (f : ∀ i, X i ⟶ M) (g : ∀ i, Y i ⟶ M) (hg : ∀ i, HEq (f i) (g i)) :
    OrderedTensor.map f = eqToHom (congrArg OrderedTensor.obj h) ≫ OrderedTensor.map g := by
  cases h
  have hf : f = g := funext fun i => eq_of_heq (hg i)
  cases hf
  exact (Category.id_comp _).symm

theorem prefix_letter_eq (M : C) {n : ℕ} (S : Finset (Fin (n + 1))) :
    (fun i : Fin n => letter M S i.castSucc) = letter M (FiniteCube.«prefix» S) := by
  funext i
  simp only [letter, FiniteCube.mem_prefix]

private theorem fillLetter_prefix (M : C) [MonObj M] {n : ℕ}
    (S : Finset (Fin (n + 1))) (i : Fin n) :
    HEq (fillLetter M S i.castSucc) (fillLetter M (FiniteCube.«prefix» S) i) := by
  by_cases h : i.castSucc ∈ S
  · have hp := (FiniteCube.mem_prefix S i).mpr h
    exact (fillLetter_selected M S i.castSucc h).trans
      (fillLetter_selected M (FiniteCube.«prefix» S) i hp).symm
  · have hp : i ∉ FiniteCube.«prefix» S := fun hi => h ((FiniteCube.mem_prefix S i).mp hi)
    exact (fillLetter_unselected M S i.castSucc h).trans
      (fillLetter_unselected M (FiniteCube.«prefix» S) i hp).symm

/-- The successor full map keeps the original prefix maps and the actual last-slot map. -/
theorem fullMap_succ (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin (n + 1))) :
    fullMap M S =
      (eqToHom (congrArg OrderedTensor.obj (prefix_letter_eq M S)) ≫
        fullMap M (FiniteCube.«prefix» S)) ⊗ₘ fillLetter M S (Fin.last n) := by
  change OrderedTensor.map (fun i : Fin n => fillLetter M S i.castSucc) ⊗ₘ
      fillLetter M S (Fin.last n) = _
  rw [map_source_cast (prefix_letter_eq M S) _ _ (fillLetter_prefix M S)]
  rfl

private theorem selected_last_square (M : C) {V Q R L : C}
    (e : V ⟶ Q) (f : Q ⟶ R) (l : L ⟶ M) :
    (e ≫ f) ⊗ₘ l = (e ▷ L) ≫ (Q ◁ l) ≫ (f ▷ M) := by
  rw [tensorHom_def', comp_whiskerRight, ← Category.assoc, whisker_exchange, Category.assoc]

private theorem rho_fill_last (M : C) [MonObj M] {Q R : C} (f : Q ⟶ R) :
    (ρ_ Q).hom ≫ f ≫ lastInsertion M R = f ⊗ₘ η[M] := by
  rw [← Category.assoc, ← rightUnitor_naturality f, Category.assoc,
    lastInsertion, Iso.hom_inv_id_assoc, tensorHom_def]

private theorem unselected_last_square (M : C) [MonObj M] {V Q R L : C}
    (e : V ⟶ Q) (f : Q ⟶ R) (l : L ⟶ 𝟙_ C) :
    (e ≫ f) ⊗ₘ (l ≫ η[M]) =
      (e ▷ L) ≫ (Q ◁ l) ≫ (ρ_ Q).hom ≫ f ≫ lastInsertion M R := by
  rw [rho_fill_last, ← Category.assoc, ← tensorHom_def]
  exact (tensorHom_comp_tensorHom e l f η[M]).symm

/-- Original unitors and every original slot map identify the complete
unit-cube filling map with the canonical original cut word. This includes
the empty power and requires no unit cofibrancy or symmetry. -/
theorem eraseIso_fullMap (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin n)) :
    fullMap M S = (eraseIso M S).hom ≫ fill M S := by
  induction n with
  | zero =>
      have hS : S = ∅ := Finset.ext fun i => i.elim0
      cases hS
      change 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
      exact (Category.id_comp _).symm
  | succ n ih =>
      let P := FiniteCube.«prefix» S
      let Q : C := CategoryTheory.Monad.BarTensorPowerWords.power M P.card
      let R : C := power M n
      let f : Q ⟶ power M n := fill M P
      let L := letter M S (Fin.last n)
      let e : OrderedTensor.obj (fun i : Fin n => letter M S i.castSucc) ≅ Q :=
        eqToIso (congrArg OrderedTensor.obj (prefix_letter_eq M S)) ≪≫ eraseIso M P
      have hprefixMap :
          eqToHom (congrArg OrderedTensor.obj (prefix_letter_eq M S)) ≫ fullMap M P =
            e.hom ≫ f := by
        rw [ih P]
        exact (Category.assoc _ _ _).symm
      rw [fullMap_succ, hprefixMap]
      by_cases h : Fin.last n ∈ S
      · let l : L ≅ M := eqToIso (by simp only [L, letter, ite_eq_left h])
        let c : CategoryTheory.Monad.BarTensorPowerWords.power M S.card ≅ Q ⊗ M :=
          eqToIso (congrArg (CategoryTheory.Monad.BarTensorPowerWords.power M)
            (SimplexCategory.RezkSharpDegeneracy.CanonicalWord.card_of_last_mem S h))
        have hl : fillLetter M S (Fin.last n) = l.hom := by
          simp only [fillLetter, dite_eq_left h]
          rfl
        have he : (eraseIso M S).hom = (e.hom ▷ L) ≫ (Q ◁ l.hom) ≫ c.inv := by
          simp only [eraseIso, dite_eq_left h]
          rfl
        have hf : fill M S = c.hom ≫ (f ▷ M) := by
          have hfill := CategoryTheory.Monad.BarCutPowerRecursion.fill_of_last_mem M S h
          change fill M S = c.hom ≫ (f ▷ M) at hfill
          exact hfill
        rw [hl, he, hf]
        let ef : OrderedTensor.obj (fun i : Fin n => letter M S i.castSucc) ⟶ power M n :=
          e.hom ≫ f
        change ef ⊗ₘ l.hom =
          ((e.hom ▷ L) ≫ (Q ◁ l.hom) ≫ c.inv) ≫ c.hom ≫ (f ▷ M)
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact selected_last_square M e.hom f l.hom
      · let l : L ≅ 𝟙_ C := eqToIso (by simp only [L, letter, ite_eq_right h])
        let c : CategoryTheory.Monad.BarTensorPowerWords.power M S.card ≅ Q :=
          eqToIso (congrArg (CategoryTheory.Monad.BarTensorPowerWords.power M)
            (SimplexCategory.RezkSharpDegeneracy.CanonicalWord.card_of_last_notMem S h))
        have hl : fillLetter M S (Fin.last n) = l.hom ≫ η[M] := by
          simp only [fillLetter, dite_eq_right h]
          rfl
        have he : (eraseIso M S).hom =
            (e.hom ▷ L) ≫ (Q ◁ l.hom) ≫ (ρ_ Q).hom ≫ c.inv := by
          simp only [eraseIso, dite_eq_right h]
          rfl
        have hf : fill M S = c.hom ≫ (f ≫ lastInsertion M R) := by
          have hfill := CategoryTheory.Monad.BarCutPowerRecursion.fill_of_last_notMem M S h
          change fill M S = c.hom ≫ (f ≫ lastInsertion M R) at hfill
          exact hfill
        rw [hl, he, hf]
        let ef : OrderedTensor.obj (fun i : Fin n => letter M S i.castSucc) ⟶ power M n :=
          e.hom ≫ f
        change ef ⊗ₘ (l.hom ≫ η[M]) =
          ((e.hom ▷ L) ≫ (Q ◁ l.hom) ≫ (ρ_ Q).hom ≫ c.inv) ≫
            c.hom ≫ (f ≫ lastInsertion M R)
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact unselected_last_square M e.hom f l.hom

private theorem map_target_cast {n : ℕ} {X Y Z : Fin n → C} (h : Y = Z)
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, X i ⟶ Z i) (hg : ∀ i, HEq (f i) (g i)) :
    OrderedTensor.map f ≫ eqToHom (congrArg OrderedTensor.obj h) = OrderedTensor.map g := by
  cases h
  have hf : f = g := funext fun i => eq_of_heq (hg i)
  cases hf
  exact Category.comp_id _

/-- The actual original subset-cube map to its full vertex tensors exactly
the original slot identities and monoid units. The complete terminal cast
is retained in the equation. -/
theorem unitCubeTopMap_eq_fullMap (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin n)) :
    (FiniteCube.tensorCube (fun _ : Fin n => η[M])).map
        (homOfLE (Finset.subset_univ S)) ≫
      eqToHom (FiniteCube.tensorCube_obj_univ (fun _ : Fin n => η[M])) = fullMap M S := by
  let Y : Fin n → C :=
    FiniteCube.vertexFamily (fun _ : Fin n => 𝟙_ C) (fun _ => M) Finset.univ
  have hY : Y = (fun _ : Fin n => M) :=
    FiniteCube.vertexFamily_univ (fun _ : Fin n => 𝟙_ C) (fun _ : Fin n => M)
  let f : ∀ i : Fin n, letter M S i ⟶ Y i :=
    FiniteCube.familyMap (fun _ : Fin n => η[M]) (Finset.subset_univ S)
  have hf : ∀ i, HEq (f i) (fillLetter M S i) := by
    intro i
    by_cases h : i ∈ S
    · exact (FiniteCube.familyMap_selected (fun _ : Fin n => η[M])
          (Finset.subset_univ S) i h).trans (fillLetter_selected M S i h).symm
    · exact (FiniteCube.familyMap_added (fun _ : Fin n => η[M])
          (Finset.subset_univ S) i h (Finset.mem_univ i)).trans
        (fillLetter_unselected M S i h).symm
  change OrderedTensor.map f ≫ eqToHom (congrArg OrderedTensor.obj hY) =
    OrderedTensor.map (fillLetter M S)
  exact map_target_cast hY f (fillLetter M S) hf

/-- The original subset-cube top leg, under its actual unit erasure, is
the canonical original retained-cut word. This retains all slots and zero,
and does not assume a cube comparison or a homotopical output. -/
theorem unitCubeTopMap_eq_word (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin n)) :
    (FiniteCube.tensorCube (fun _ : Fin n => η[M])).map
        (homOfLE (Finset.subset_univ S)) ≫
      eqToHom (FiniteCube.tensorCube_obj_univ (fun _ : Fin n => η[M])) =
        (eraseIso M S).hom ≫ fill M S :=
  (unitCubeTopMap_eq_fullMap M S).trans (eraseIso_fullMap M S)

end CategoryTheory.MonoidalCategory.BarUnitErase
