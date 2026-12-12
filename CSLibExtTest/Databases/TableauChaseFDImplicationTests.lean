/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TableauChaseImplication

/-! Regression examples for the singleton-column test for FD implication. -/

namespace Cslib.Databases.TableauChaseFDImplicationTests

open TableauChase TableauChase.TableauQuery

private def labels : (Fin 2 ⊕ Fin 2) ↪ ℕ where
  toFun := Sum.elim Fin.val (fun i => i.val + 2)
  inj' := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl k => exact congrArg Sum.inl (Fin.ext h)
      | inr k =>
        change i.val = k.val + 2 at h
        have hi := i.isLt
        omega
    | inr i =>
      cases y with
      | inl k =>
        change i.val + 2 = k.val at h
        have hk := k.isLt
        omega
      | inr k =>
        change i.val + 2 = k.val + 2 at h
        exact congrArg Sum.inr (Fin.ext (by omega))

private def target : FD (Fin 2) := ⟨{0}, {1}⟩
private def initial : TableauQuery (Fin 2) ℕ (Fin 2) := fdTableau labels {0} 1
private def collapsed : TableauQuery (Fin 2) ℕ (Fin 2) := initial.map (subst 3 1)

-- With no dependencies the initial tableau is terminal, and column 1 is not a singleton.
example : ¬ ImpliesFD ℕ Finset.univ ∅ ∅ target := by
  have ht : IsTerminal ∅ ∅ initial :=
    (isTerminal_iff_satisfies (by simp) initial).mpr ⟨by simp, by simp⟩
  intro h
  have hc := (impliesFD_iff_column_card_eq_one labels {0} 1 (by simp)
    Relation.ReflTransGen.refl ht).mp h
  exact (by decide : ¬ (initial.rows.image (fun u => u 1)).card = 1) hc

-- One FD step identifies labels 1 and 3; the new terminal column is a singleton.
example : ImpliesFD ℕ Finset.univ {target} ∅ target := by
  let left : Fin 2 → ℕ := fun b => labels (Sum.inl b)
  let right : Fin 2 → ℕ := fun b =>
    if b ∈ ({0} : Finset (Fin 2)) then labels (Sum.inl b) else labels (Sum.inr b)
  have hstep : ChaseStep {target} ∅ initial collapsed := by
    change ChaseStep {target} ∅ initial
      (initial.map (subst (max (left 1) (right 1)) (min (left 1) (right 1))))
    refine ChaseStep.fd (f := target) (a := 1) (u := left) (v := right)
      (by decide) (by decide) ?_ ?_ ?_ (by decide)
    · change left ∈ ({left, right} : Finset (Fin 2 → ℕ))
      simp
    · change right ∈ ({left, right} : Finset (Fin 2 → ℕ))
      simp
    · intro b hb
      have h : b = 0 := Finset.mem_singleton.mp hb
      subst b
      rfl
  have hcol : collapsed.rows.image (fun u => u 1) = {1} := by decide
  have ht : IsTerminal {target} ∅ collapsed := by
    apply (isTerminal_iff_satisfies (by simp) collapsed).mpr
    refine ⟨?_, by simp⟩
    intro f hf t ht u hu _ b hb
    have h : f = target := Finset.mem_singleton.mp hf
    subst f
    have h : b = 1 := Finset.mem_singleton.mp hb
    subst b
    have ht' := Finset.mem_image_of_mem (fun w => w (1 : Fin 2)) (Finset.mem_coe.mp ht)
    have hu' := Finset.mem_image_of_mem (fun w => w (1 : Fin 2)) (Finset.mem_coe.mp hu)
    rw [hcol] at ht' hu'
    exact (Finset.mem_singleton.mp ht').trans (Finset.mem_singleton.mp hu').symm
  have hq : Relation.ReflTransGen (ChaseStep {target} ∅) initial collapsed :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl hstep
  exact (impliesFD_iff_column_card_eq_one labels {0} 1 (by simp) hq ht).mpr (by simp [hcol])

-- The extension with the target already in the determinant needs no chase step.
example : ImpliesFD ℕ Finset.univ ∅ ∅ (⟨{0}, {0}⟩ : FD (Fin 2)) := by
  let q := fdTableau labels {0} 0
  have ht : IsTerminal ∅ ∅ q :=
    (isTerminal_iff_satisfies (by simp) q).mpr ⟨by simp, by simp⟩
  exact (impliesFD_iff_column_card_eq_one labels {0} 0 (by simp)
    Relation.ReflTransGen.refl ht).mpr (by decide)

end Cslib.Databases.TableauChaseFDImplicationTests
