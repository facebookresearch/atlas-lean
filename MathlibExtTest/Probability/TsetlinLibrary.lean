/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TsetlinLibrary
import Mathlib.Tactic

/-! # Repeated eigenvalues, unrequested books, and signed weights -/

noncomputable section
open ProbabilityTheory.Tsetlin Matrix Polynomial Finset
namespace MathlibExtTest.Probability.TsetlinLibrary

-- Moving the third book does not reverse or sort those it passes.
example : ∃ d : Shelf (univ : Finset (Fin 4)),
    d.val = [2, 0, 3, 1] ∧ (move 3 d).val = [3, 2, 0, 1] := by
  let l : List (Fin 4) := [2, 0, 3, 1]
  have eq : l.Perm (univ : Finset (Fin 4)).toList :=
    (List.perm_ext_iff_of_nodup (by decide) univ.nodup_toList).2 (fun i ↦ by
      fin_cases i <;> simp [l, Fin.isValue])
  exact ⟨⟨l, eq⟩, rfl, (move_val 3 ⟨l, eq⟩).trans (by rfl)⟩

-- Weights 1/6, 1/3, 1/2 give gap 1/2. The maximum after deleting a single unit root
-- really is attained, not merely an upper bound from the diagonalization argument.
example : let w : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    IsGreatest {x : ℝ | x ∈ ((transition w).charpoly.roots.erase 1)} (1 / 2) := by
  intro w
  have hw (i) : 0 ≤ w i := by fin_cases i <;> norm_num [w, Fin.isValue]
  have sum : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_succ]
  have least (i j : Fin 3) (h : i ≠ j) : w 0 + w 1 ≤ w i + w j := by
    fin_cases i <;> fin_cases j <;> norm_num [w, Fin.isValue] at *
  convert largest_remaining_root w hw sum 0 1 (by decide) least using 1; norm_num [w]

-- If three of four books have zero request weight, six unit roots remain, not just one.
example : let w (i : Fin 4) : ℝ := if i = 0 then 1 else 0
    rootMultiplicity 1 (transition w).charpoly = 6 := by
  intro w
  rw [multiplicity_one_transition w (by intro i; dsimp [w]; split_ifs <;> norm_num) (by simp [w])]
  have eq : univ.filter (fun i ↦ w i = 0) = ({1, 2, 3} : Finset (Fin 4)) := by
    ext i; fin_cases i <;> norm_num [w, Fin.isValue]
  rw [eq]; decide

-- Removing just one copy of the unit root leaves the other when two labels have zero weight.
example : let w : Fin 3 → ℝ := ![1, 0, 0]
    IsGreatest {x : ℝ | x ∈ ((transition w).charpoly.roots.erase 1)} 1 := by
  intro w
  have hw (i) : 0 ≤ w i := by fin_cases i <;> norm_num [w, Fin.isValue]
  have total : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_succ]
  simpa [w] using largest_remaining_root w hw total 1 2 (by decide)
    (fun i j _ => by simpa [w] using add_nonneg (hw i) (hw j))

private lemma perms : (univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap true false} := by
  ext σ
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  cases h : σ true with
  | false => right; ext b; cases b
             · have ne := σ.injective.ne (show false ≠ true by decide)
               cases e : σ false <;> simp_all
             · simp [h]
  | true => left; ext b; cases b
            · have ne := σ.injective.ne (show false ≠ true by decide)
              cases e : σ false <;> simp_all
            · simp [h]

-- Nonnegativity is essential to the eigenspace theorem. Weights +1 and -1 produce a
-- nonzero nilpotent matrix, though the characteristic-polynomial formula still applies.
example : let w (b : Bool) : ℝ := if b then 1 else -1
    transition w ≠ 0 ∧ (transition w) ^ 2 = 0 := by
  intro w
  let d : Shelf (univ : Finset Bool) := ⟨univ.toList, List.Perm.refl _⟩
  have ne : move false d ≠ move true d := by
    intro e; have h := congrArg Subtype.val e; rw [move_val, move_val] at h; simp at h
  constructor
  · intro zero; have h := congrArg (fun M : Matrix _ _ ℝ ↦ M d (move true d)) zero
    norm_num [transition, Fintype.sum_bool, w, ne] at h
  · have e : (transition w).charpoly = X ^ 2 := by
      rw [charpoly_transition, perms]
      have diff : (1 : Equiv.Perm Bool) ≠ Equiv.swap true false := by
        intro h; have := congrArg (fun f : Equiv.Perm Bool ↦ f true) h; simp at this
      simp [diff, w, pow_two]
    simpa only [e, map_pow, aeval_X] using Matrix.aeval_self_charpoly (transition w)

-- The polynomial identity survives a characteristic-two collision: both linear factors
-- become X for two unit request weights, without dividing by 2 in this field.
example : (transition (fun _ : Bool ↦ (1 : ZMod 2))).charpoly = X ^ 2 := by
  rw [charpoly_transition, perms]
  have diff : (1 : Equiv.Perm Bool) ≠ Equiv.swap true false := by
    intro h; have := congrArg (fun f : Equiv.Perm Bool ↦ f true) h; simp at this
  rw [prod_insert (by simpa using diff), prod_singleton, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ite_true,
    reduceCtorEq, ite_false, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide, map_zero, sub_zero, pow_two]

end MathlibExtTest.Probability.TsetlinLibrary
