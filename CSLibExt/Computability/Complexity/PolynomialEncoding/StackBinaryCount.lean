/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Convert a physical count to canonical binary

Consume one bit of the physical count per iteration and increment an existing
canonical word. This uses the shared binary successor, with a bound in the two
raw word lengths, even if the initial binary number is large.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Consume one physical count bit and increment the binary stack.**

Source: derived here. -/
noncomputable def countBinaryStep (a b t : K) : Program K Bool :=
  bind (pop a) fun
    | none => pure false
    | some _ => bind (bump b t) fun _ => pure true

/-- **Convert the length of a physical word and add it into a canonical binary count.**

Source: derived here. -/
noncomputable def countIntoBinary (a b t : K) : Program K Unit :=
  iterate (countBinaryStep a b t)

private theorem inc_length (w : List Bool) : (BinarySucc.incBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => decide
  | cons bit w ih =>
    cases bit
    · simp [BinarySucc.incBits]
    · simp only [BinarySucc.incBits, List.length_cons]
      omega

private theorem countIntoBinary_run_aux (a b t : K) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (S : Store K) (m steps B : ℕ) (hsteps : (S a).length = steps)
    (hm : S b = encodeNat m) (ht : S t = []) (hB : (S a).length + (S b).length ≤ B) :
    Works (countIntoBinary a b t) ((steps + 1) * (2 * B + 4)) S
      (some ((), setTwo S a b [] (encodeNat (m + steps)))) := by
  induction steps generalizing S m with
  | zero =>
    have hnil : S a = [] := List.length_eq_zero_iff.mp hsteps
    have hs : update S a [] = S := by rw [← hnil, update_eq_self]
    have hb : update S b (encodeNat m) = S := by rw [← hm, update_eq_self]
    have hp : Works (pop a) 1 S (some (none, S)) := by
      simpa only [hnil, List.head?_nil, List.tail_nil, hs] using pop_run a S
    have h := bind_some (q := fun
      | none => pure false
      | some _ => bind (bump b t) fun _ => pure true) hp (pure_run false S)
    have hf := repeat_stop h
    simpa only [countIntoBinary, countBinaryStep, Nat.zero_add, Nat.one_mul, Nat.add_zero,
      setTwo, hs, hb] using hf.mono (by omega : 1 + 1 ≤ 2 * B + 4)
  | succ steps ih =>
    cases hword : S a with
    | nil => simp [hword] at hsteps
    | cons z zs =>
      let A := update S a zs
      let T := setTwo S a b zs (encodeNat (m + 1))
      have hAb : A b = S b := update_of_ne hab.symm _ _
      have hAt : A t = [] := (update_of_ne hat.symm _ _).trans ht
      have hbump := bump_run b t hbt A hAt
      rw [hAb, hm, BinarySucc.incBits_encodeNat] at hbump
      have hp : Works (pop a) 1 S (some (some z, A)) := by
        simpa only [hword, List.head?_cons, List.tail_cons] using pop_run a S
      have hrun : Works (bump b t) (2 * (S b).length + 2) A (some ((), T)) := by
        simpa only [hm, T, A, setTwo] using hbump
      have hf := bind_some (q := fun
        | none => pure false
        | some _ => bind (bump b t) fun _ => pure true) hp
          (bind_some (q := fun _ : Unit => pure true) hrun (pure_run true T))
      have hTa : T a = zs := by simp only [T, setTwo, update_of_ne hab, update_self]
      have hTb : T b = encodeNat (m + 1) := by simp only [T, setTwo, update_self]
      have hTt : T t = [] := by simp only [T, setTwo, update_of_ne hbt.symm,
        update_of_ne hat.symm, ht]
      have hlen : (T a).length = steps := by
        rw [hTa]
        simpa only [hword, List.length_cons, Nat.add_right_cancel_iff] using hsteps
      have hgrow : (T b).length ≤ (S b).length + 1 := by
        rw [hTb, ← BinarySucc.incBits_encodeNat, ← hm]
        exact inc_length _
      have hBound : (T a).length + (T b).length ≤ B := by omega
      have hrec := ih T (m + 1) hlen hTb hTt hBound
      have he : setTwo T a b [] (encodeNat (m + 1 + steps)) =
          setTwo S a b [] (encodeNat (m + (steps + 1))) := by
        have hidx : m + 1 + steps = m + (steps + 1) := by omega
        rw [hidx]
        funext j
        by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [T, setTwo]
      rw [he] at hrec
      have hf' : Works (countBinaryStep a b t) (2 * B + 4) S (some (true, T)) :=
        hf.mono (by omega)
      have htotal := repeat_more hf' hrec
      have htime : 2 * B + 4 + (steps + 1) * (2 * B + 4) =
          (steps.succ + 1) * (2 * B + 4) := by
        have hsum : steps.succ + 1 = 1 + (steps + 1) := by omega
        rw [hsum]
        simpa only [Nat.one_mul] using (Nat.add_mul 1 (steps + 1) (2 * B + 4)).symm
      simpa only [countIntoBinary, htime] using htotal

/-- **Actual time for binary accumulation of a physical count.** One physical bit represents
one increment; the size bound never counts up to the initial binary value.

Source: derived here. -/
theorem countIntoBinary_run (a b t : K) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (S : Store K) (m : ℕ) (hm : S b = encodeNat m) (ht : S t = []) :
    Works (countIntoBinary a b t)
      (((S a).length + 1) * (2 * ((S a).length + (S b).length) + 4)) S
      (some ((), setTwo S a b [] (encodeNat (m + (S a).length)))) :=
  countIntoBinary_run_aux a b t hab hat hbt S m _ _ rfl hm ht le_rfl

end Cslib.Complexity.PolynomialEncoding.StackWords
