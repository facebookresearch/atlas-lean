/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Lean.Elab.Tactic.Omega

/-!
# Actual maps in a constant idempotent inverse sequence

The native `Functor.ofOpSequence` retains the chosen endomorphism on
every successor. If that actual endomorphism is idempotent, every strict
transition is that same map. Identity transitions remain identities.
The category and its morphism universe are independent.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.Functor

/-- In the native constant-step inverse sequence, idempotence computes
every actual transition without replacing the original functor. -/
theorem ofOpSequence_map_eq_of_idempotent {C : Type u} [Category.{v} C]
    {X : C} (p : X ⟶ X) (hp : p ≫ p = p) (i j : ℕ) (hij : i ≤ j) :
    (Functor.ofOpSequence (X := fun _ : ℕ => X) (fun _ => p)).map (homOfLE hij).op =
      if i = j then 𝟙 X else p := by
  let A := Functor.ofOpSequence (X := fun _ : ℕ => X) (fun _ => p)
  change A.map (homOfLE hij).op = _
  induction j generalizing i with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      simpa using A.map_id (Opposite.op 0)
  | succ j ih =>
      by_cases hi : i = j + 1
      · subst i
        simpa using A.map_id (Opposite.op (j + 1))
      · have hij' : i ≤ j := by omega
        have hfac : (homOfLE hij).op =
            (homOfLE (Nat.le_succ j)).op ≫ (homOfLE hij').op := Subsingleton.elim _ _
        rw [hfac, A.map_comp]
        have hs : A.map (homOfLE (Nat.le_succ j)).op = p :=
          Functor.ofOpSequence_map_homOfLE_succ (fun _ : ℕ => p) j
        rw [hs, ih i hij', if_neg hi]
        by_cases heq : i = j
        · rw [if_pos heq, Category.comp_id]
        · rw [if_neg heq, hp]

end CategoryTheory.Functor
