/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClausePreparation

/-!
# Reserving auxiliary variable names in the input machine

Clause preparation shifts each input variable name by three to reserve names 0, 1 and 2.
The machine does this with three binary increments. It does not loop up to the numerical
value of the name, which can be much larger than its input word.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Computability Function
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Shift an input name above all three reserved names. -/
noncomputable def reserveName (a tmp : K) : Program K Unit :=
  bind (bump a tmp) fun _ => bind (bump a tmp) fun _ => bump a tmp

private theorem incBits_length_le (w : List Bool) :
    (BinarySucc.incBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [BinarySucc.incBits, ih]

/-- Shifting by three increases a canonical input name by at most three bits. -/
theorem reserveName_length_le (n : ℕ) : (encodeNat (n + 3)).length ≤ (encodeNat n).length + 3 := by
  have h₁ := incBits_length_le (encodeNat n)
  have h₂ := incBits_length_le (encodeNat (n + 1))
  have h₃ := incBits_length_le (encodeNat (n + 2))
  simp only [BinarySucc.incBits_encodeNat] at h₁ h₂ h₃
  change (encodeNat (n + 2)).length ≤ (encodeNat (n + 1)).length + 1 at h₂
  change (encodeNat (n + 3)).length ≤ (encodeNat (n + 2)).length + 1 at h₃
  omega

/-- The exact shift is realized by actual machine steps with a bound linear in the encoded
length of the input name; the scratch stack remains empty. -/
theorem reserveName_run (a tmp : K) (hat : a ≠ tmp) (S : Store K) (n : ℕ)
    (ha : S a = encodeNat n) (ht : S tmp = []) :
    Works (reserveName a tmp) (6 * (S a).length + 12) S
      (some ((), update S a (encodeNat (n + 3)))) := by
  let S₁ := update S a (BinarySucc.incBits (S a))
  let S₂ := update S₁ a (BinarySucc.incBits (S₁ a))
  have h₁ := bump_run a tmp hat S ht
  have h₂ := bump_run a tmp hat S₁ (by simp [S₁, hat.symm, ht])
  have h₃ := bump_run a tmp hat S₂ (by simp [S₂, S₁, hat.symm, ht])
  have h := bind_some (q := fun _ => bind (bump a tmp) (fun _ => bump a tmp)) h₁
    (bind_some (q := fun _ => bump a tmp) h₂ h₃)
  have hlen₁ : (S₁ a).length ≤ (S a).length + 1 := by
    simpa [S₁] using incBits_length_le (S a)
  have hlen₂ : (S₂ a).length ≤ (S₁ a).length + 1 := by
    simpa [S₂] using incBits_length_le (S₁ a)
  have hn : update S₂ a (BinarySucc.incBits (S₂ a)) = update S a (encodeNat (n + 3)) := by
    simp [S₂, S₁, ha, BinarySucc.incBits_encodeNat]
  rw [hn] at h
  refine h.mono ?_
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
