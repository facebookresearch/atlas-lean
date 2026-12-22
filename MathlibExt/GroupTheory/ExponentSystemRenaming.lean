/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack

/-!
# Renaming variables in systems of exponent equations

A solution of a renamed system pulls back along any renaming. Conversely, a solution of the
original system extends to the target names if the renaming is injective on the variables
that actually occur. There is no injectivity requirement outside that support.
-/

@[expose] public section

namespace GroupKnapsack

variable {G ι κ : Type*}

/-- Rename the variable of a powered factor, leaving its base and all constants unchanged. -/
def ExponentFactor.rename (f : ι → κ) : ExponentFactor G ι → ExponentFactor G κ
  | .const g => .const g
  | .pow g i => .pow g (f i)

/-- Rename the variables of every equation without changing the order of the factors. -/
def renameExponentSystem (f : ι → κ) (equations : List (List (ExponentFactor G ι))) :
    List (List (ExponentFactor G κ)) :=
  equations.map (List.map (ExponentFactor.rename f))

/-- A variable is used if it labels a powered factor in an equation of the system. -/
def ExponentSystemUses (equations : List (List (ExponentFactor G ι))) (i : ι) : Prop :=
  ∃ equation ∈ equations, ∃ g, ExponentFactor.pow g i ∈ equation

variable [Group G]

/-- Evaluation after renaming agrees with evaluation under the pulled-back assignment. -/
theorem ExponentFactor.eval_rename (f : ι → κ) (y : κ → ℕ) (factor : ExponentFactor G ι) :
    (factor.rename f).eval y = factor.eval (y ∘ f) := by
  cases factor <;> rfl

private theorem renamed_equation_prod (f : ι → κ) (y : κ → ℕ)
    (equation : List (ExponentFactor G ι)) :
    ((equation.map (ExponentFactor.rename f)).map (ExponentFactor.eval y)).prod =
      (equation.map (ExponentFactor.eval (y ∘ f))).prod := by
  simp only [List.map_map, Function.comp_def, ExponentFactor.eval_rename]

/-- Any solution after renaming gives an original solution by precomposition. -/
theorem exponentSystemSolvable_of_rename (f : ι → κ)
    {equations : List (List (ExponentFactor G ι))}
    (h : ExponentSystemSolvable (renameExponentSystem f equations)) :
    ExponentSystemSolvable equations := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y ∘ f, ?_⟩
  intro equation he
  exact (renamed_equation_prod f y equation).symm.trans
    (hy _ (List.mem_map_of_mem he))

/-- Renaming preserves solvability in both directions if it separates the variable names
that actually occur. Names outside their image may be assigned zero. -/
theorem exponentSystemSolvable_rename_iff_of_injectiveOn (f : ι → κ)
    (equations : List (List (ExponentFactor G ι)))
    (hf : ∀ ⦃i j⦄, ExponentSystemUses equations i → ExponentSystemUses equations j →
      f i = f j → i = j) :
    ExponentSystemSolvable (renameExponentSystem f equations) ↔
      ExponentSystemSolvable equations := by
  refine ⟨exponentSystemSolvable_of_rename f, ?_⟩
  classical
  rintro ⟨x, hx⟩
  let y (k : κ) := if hk : ∃ i, ExponentSystemUses equations i ∧ f i = k then x hk.choose else 0
  have hy (i : ι) (hi : ExponentSystemUses equations i) : y (f i) = x i := by
    have hk : ∃ j, ExponentSystemUses equations j ∧ f j = f i := ⟨i, hi, rfl⟩
    simp only [y, dite_eq_left hk]
    exact congrArg x (hf hk.choose_spec.1 hi hk.choose_spec.2)
  refine ⟨y, ?_⟩
  intro renamed he
  unfold renameExponentSystem at he
  obtain ⟨equation, heq, rfl⟩ := List.mem_map.mp he
  rw [renamed_equation_prod]
  have hmap : equation.map (ExponentFactor.eval (y ∘ f)) =
      equation.map (ExponentFactor.eval x) := by
    apply List.map_congr_left
    intro factor hm
    cases factor with
    | const => rfl
    | pow g i => exact congrArg (g ^ ·) (hy i ⟨equation, heq, g, hm⟩)
  rw [hmap]
  exact hx equation heq

/-- In particular, an injective change of variable names preserves solvability. -/
theorem exponentSystemSolvable_rename_iff (f : ι → κ) (hf : Function.Injective f)
    (equations : List (List (ExponentFactor G ι))) :
    ExponentSystemSolvable (renameExponentSystem f equations) ↔ ExponentSystemSolvable equations :=
  exponentSystemSolvable_rename_iff_of_injectiveOn f equations (fun ⦃_ _⦄ _ _ h => hf h)

end GroupKnapsack
