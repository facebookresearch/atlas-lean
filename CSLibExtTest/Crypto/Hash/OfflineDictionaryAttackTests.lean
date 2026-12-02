/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.OfflineDictionaryAttack

/-!
# Tests for the offline dictionary attack

The toy hash `toyHash x = x mod 3`, from `Fin 9` to `Fin 3`, and the dictionary `dict = [5, 2, 7]`:

* given `toyHash 2 = 2`, the attack stops at `5`, the first word of `dict` with hash `2`, after one
  query: it returns a password other than `2` with the same hash;
* given `toyHash 7 = 1`, it returns `7` itself, after querying all of `dict`;
* given `toyHash 0 = 0`, no word of `dict` has that hash: it returns `none` after `3` queries;
* given `toyHash 4 = 1`, it returns `7`, although `4` is not in `dict`;
* for the point mass at `2`, `μ(dict) = 1` and the attack succeeds with probability `1`; for the
  point mass at `0`, both are `0`; for the point mass at `4`, `μ(dict) = 0`, but the attack
  succeeds with probability `1`;
* for the uniform distribution on `Fin 9`, `μ(dict) = 3 / 9`, and the attack succeeds with
  probability `6 / 9`, on the six passwords whose hash is `1` or `2`.
-/

@[expose] public section

namespace Cslib.Crypto.OfflineDictionaryAttackTests

open Cslib.Crypto.Framework Cslib.Crypto.OfflineDictionaryAttack

open scoped ENNReal

-- A toy hash function with collisions.
def toyHash (x : Fin 9) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

-- A toy dictionary.
def dict : List (Fin 9) := [5, 2, 7]

-- The attack succeeds on `pw`: given `toyHash pw`, it returns a password with the same hash.
def Success (pw : Fin 9) : Prop :=
  ∃ w, (attack dict (toyHash pw)).run toyHash = some w ∧ toyHash w = toyHash pw

/-! ### Runs of the attack -/

example : (attack dict (toyHash 2)).run toyHash = some 5 := by decide
example : (attack dict (toyHash 2)).queries toyHash = [5] := by decide
example : (attack dict (toyHash 7)).run toyHash = some 7 := by decide
example : (attack dict (toyHash 7)).queries toyHash = [5, 2, 7] := by decide
example : (attack dict (toyHash 0)).run toyHash = none := by decide
example : (attack dict (toyHash 0)).queries toyHash = [5, 2, 7] := by decide
example : (attack dict (toyHash 4)).run toyHash = some 7 := by decide

-- The query bound of `attack_spec`: at most `|dict| = 3` queries, whatever the target.
example (v : Fin 3) : FreeM.IsQueryBounded 3 (attack dict v) := (attack_spec dict).2.1 v

-- At `2`, the attack returns `5`, a password other than `2` with the same hash.
example : ∃ w, (attack dict (toyHash 2)).run toyHash = some w ∧ toyHash w = toyHash 2 ∧ w ≠ 2 :=
  ⟨5, by decide, by decide, by decide⟩

-- The correctness clause of `attack_spec`, at `2`.
example : Success 2 := (attack_spec dict).2.2.1 toyHash 2 (by decide)

-- The attack succeeds on `4`, which is not in the dictionary.
example : Success 4 ∧ 4 ∉ dict := ⟨⟨7, by decide, by decide⟩, by decide⟩

example : ¬ Success 0 := fun h => by
  have : ¬ ∃ w ∈ dict, toyHash w = toyHash 0 := by decide
  exact this ((exists_run_attack_eq_some_iff toyHash dict 0).1 h)

-- The passwords on which the attack succeeds: those whose hash is `1` or `2`.
theorem setOf_success : {pw | Success pw} = ↑({1, 2, 4, 5, 7, 8} : Finset (Fin 9)) := by
  ext pw
  rw [Set.mem_ofPred_eq, Success, exists_run_attack_eq_some_iff, Finset.mem_coe]
  revert pw
  decide

theorem setOf_mem_dict : {pw | pw ∈ dict} = ↑({5, 2, 7} : Finset (Fin 9)) := by
  ext pw
  rw [Set.mem_ofPred_eq, Finset.mem_coe]
  revert pw
  decide

/-! ### Point masses -/

example : (PMF.pure (2 : Fin 9)).toOuterMeasure {pw | pw ∈ dict} = 1 := by
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (by decide)]

example : (PMF.pure (2 : Fin 9)).toOuterMeasure {pw | Success pw} = 1 := by
  rw [setOf_success, PMF.toOuterMeasure_pure_apply, ite_eq_left (by decide)]

-- The bound is attained at `0`: both probabilities are `0`.
example : (PMF.pure (0 : Fin 9)).toOuterMeasure {pw | pw ∈ dict} = 0 := by
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by decide)]

example : (PMF.pure (0 : Fin 9)).toOuterMeasure {pw | Success pw} = 0 := by
  rw [setOf_success, PMF.toOuterMeasure_pure_apply, ite_eq_right (by decide)]

-- The bound is strict at `4`: the attack succeeds with probability `1`, while `μ(dict) = 0`.
example : (PMF.pure (4 : Fin 9)).toOuterMeasure {pw | pw ∈ dict} = 0 := by
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by decide)]

example : (PMF.pure (4 : Fin 9)).toOuterMeasure {pw | Success pw} = 1 := by
  rw [setOf_success, PMF.toOuterMeasure_pure_apply, ite_eq_left (by decide)]

/-! ### The uniform distribution -/

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

example : (U (Fin 9)).toOuterMeasure {pw | pw ∈ dict} = 3 / 9 := by
  rw [setOf_mem_dict, PMF.toOuterMeasure_apply_finset]
  simp [div_eq_mul_inv]

example : (U (Fin 9)).toOuterMeasure {pw | Success pw} = 6 / 9 := by
  rw [setOf_success, PMF.toOuterMeasure_apply_finset]
  simp [div_eq_mul_inv]

-- The probability bound of `attack_spec` for the uniform distribution: `3 / 9 ≤ 6 / 9`.
example :
    (U (Fin 9)).toOuterMeasure {pw | pw ∈ dict} ≤ (U (Fin 9)).toOuterMeasure {pw | Success pw} :=
  (attack_spec dict).2.2.2 (U (Fin 9)) toyHash

example : (3 / 9 : ℝ≥0∞) < 6 / 9 :=
  ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

end Cslib.Crypto.OfflineDictionaryAttackTests
