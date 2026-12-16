/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.TuringMachine.BitOps

/-!
# Successor on a binary natural-number stack

A reusable counter consumes the low-order carry bits, then reverses the temporary zeros back
onto the target. The temporary stack must be empty on entry and is empty on exit. The machine
is the same counter originally used by the permutation-consensus development; its contract
here uses only the public bit-stack primitives.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.BinarySucc

open Turing Function Computability MetaMathlibExt.TM2Program

set_option autoImplicit false

/-- **Binary successor on little-endian words.**
Successor on little-endian words, extending the word if the carry reaches its end.

Adapted from
`Cslib.Complexity.ClosestBinarySucc.incBits`.

Source: introduced here. -/
def incBits : List Bool → List Bool
  | [] => [true]
  | false :: p => true :: p
  | true :: p => false :: incBits p

private theorem inc_pos (p : PosNum) : incBits (encodePosNum p) = encodePosNum p.succ := by
  induction p <;> simp [incBits, encodePosNum, PosNum.succ, *]

private theorem inc_num (p : Num) : incBits (encodeNum p) = encodeNum p.succ := by
  cases p with
  | zero => rfl
  | pos p => exact inc_pos p

/-- **Binary successor agrees with natural-number successor.**
The bit routine agrees with the standard Nat encoder.

Adapted from
`Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat`.

Source: derived here. -/
theorem incBits_encodeNat (n : ℕ) : incBits (encodeNat n) = encodeNat (n + 1) := by
  unfold encodeNat
  rw [inc_num]
  congr 1
  apply Num.to_nat_inj.mp
  simp [Num.cast_succ]

-- The number of leading one bits, each of which propagates the carry.
def carryLength : List Bool → ℕ
  | true :: p => carryLength p + 1
  | _ => 0

-- The suffix strictly after the first zero bit, or empty if the carry reaches the end.
def carryRest : List Bool → List Bool
  | true :: p => carryRest p
  | false :: p => p
  | [] => []

private theorem carryLength_le (p : List Bool) : carryLength p ≤ p.length := by
  induction p with
  | nil => decide
  | cons b p ih => cases b <;> simp [carryLength, ih]

private theorem incBits_eq (p : List Bool) :
    incBits p = List.replicate (carryLength p) false ++ true :: carryRest p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp [incBits, carryLength, carryRest, ih, List.replicate_succ]

variable {K L : Type} [DecidableEq K] {M : L → TM2.Stmt (fun _ : K => Bool) L Bool}

-- Consume a carry bit. A popped one becomes a pending zero; zero or blank stops the carry.
def carry (a t : K) (self back : L) : TM2.Stmt (fun _ : K => Bool) L Bool :=
  .pop a (fun _ b => b.getD false) <| .branch id
    (.push t (fun _ => false) (.goto fun _ => self))
    (.push a (fun _ => true) (.goto fun _ => back))

private theorem carry_run {a t : K} {self back : L} (hp : M self = carry a t self back)
    (hat : a ≠ t) (p : List Bool) (S : K → List Bool) (v : Bool) (hs : S a = p) :
    Run M (carryLength p + 1) ⟨some self, v, S⟩ ⟨some back, false,
      update (update S a (true :: carryRest p)) t
        (List.replicate (carryLength p) false ++ S t)⟩ := by
  induction p generalizing S v with
  | nil =>
    apply Run.single
    have ht : update (update S a [true]) t (S t) = update S a [true] := by
      have hv : (update S a [true]) t = S t := by simp [hat.symm]
      rw [← hv, update_eq_self]
    simp [hp, carry, TM2.stepAux, hs, carryLength, carryRest, ht, update_idem]
  | cons b p ih =>
    cases b with
    | false =>
      apply Run.single
      have ht : update (update S a (true :: p)) t (S t) = update S a (true :: p) := by
        have hv : (update S a (true :: p)) t = S t := by simp [hat.symm]
        rw [← hv, update_eq_self]
      simp [hp, carry, TM2.stepAux, hs, carryLength, carryRest, ht, update_idem]
    | true =>
      let T := update (update S a p) t (false :: S t)
      have h₁ : Run M 1 ⟨some self, v, S⟩ ⟨some self, true, T⟩ := by
        apply Run.single
        simp [hp, carry, TM2.stepAux, hs, T, hat.symm]
      have h₂ := ih T true (by simp [T, hat])
      have he : update (update T a (true :: carryRest p)) t
            (List.replicate (carryLength p) false ++ T t) =
          update (update S a (true :: carryRest p)) t
            (List.replicate (carryLength (true :: p)) false ++ S t) := by
        funext k
        by_cases hkt : k = t
        · subst k
          simp [T, carryLength, List.replicate_add, List.append_assoc]
        by_cases hka : k = a
        · subst k
          simp [hat]
        simp [T, update_of_ne hka, update_of_ne hkt]
      rw [he] at h₂
      exact (h₁.trans h₂).of_eq (by simp [carryLength]; omega)

/-- **The binary successor machine's bounded run.**
In an arbitrary host, increment a complete binary word using only the target and a scratch
stack. Both the time bound and temporary storage are governed by the input bit length.

Adapted from
`Cslib.Complexity.ClosestBinarySucc.run_bits`.

Source: derived here. -/
theorem run_bits {a t : K} {self back next : L} (hc : M self = carry a t self back)
    (hb : M back = moveB t a some id back next) (hat : a ≠ t)
    (S : K → List Bool) (v : Bool) (ht : S t = []) :
    ∃ v', RunLe M (2 * (S a).length + 2) ⟨some self, v, S⟩
      ⟨some next, v', update S a (incBits (S a))⟩ := by
  let p := S a
  let T := update (update S a (true :: carryRest p)) t (List.replicate (carryLength p) false)
  have r₁ : Run M (carryLength p + 1) ⟨some self, v, S⟩ ⟨some back, false, T⟩ := by
    simpa only [ht, List.append_nil] using carry_run hc hat p S v rfl
  obtain ⟨v', U, r₂, hUt, hUa, hU⟩ := moveB_run hb hat.symm (T t) (T t) [] false T
    (by simp) (by simp [IsBitBlock]) rfl
  have hUeq : U = update (update T t []) a ((T t).reverse ++ T a) := by
    funext k
    by_cases ha : k = a
    · subst k; simpa using hUa
    rw [update_of_ne ha]
    by_cases ht' : k = t
    · subst k; simpa using hUt
    rw [update_of_ne ht', hU k ht' ha]
  have hlen : (T t).length = carryLength p := by simp [T]
  have he : update (update T t []) a ((T t).reverse ++ T a) = update S a (incBits p) := by
    funext k
    by_cases hka : k = a
    · subst k
      simp [T, hat, incBits_eq]
    by_cases hkt : k = t
    · subst k
      simp [hat.symm, ht]
    simp [T, update_of_ne hka, update_of_ne hkt]
  rw [hUeq, he, hlen] at r₂
  have h := carryLength_le p
  refine ⟨v', (r₁.trans r₂).le ?_⟩
  change _ ≤ 2 * p.length + 2
  omega

/-- **Increment a canonical binary natural in place.**
Increment a canonical natural in place; the scratch is empty again at exit.

Adapted from
`Cslib.Complexity.ClosestBinarySucc.run_encodeNat`.

Source: derived here. -/
theorem run_encodeNat {a t : K} {self back next : L} (hc : M self = carry a t self back)
    (hb : M back = moveB t a some id back next) (hat : a ≠ t)
    (S : K → List Bool) (v : Bool) (ht : S t = []) (n : ℕ) (ha : S a = encodeNat n) :
    ∃ v', RunLe M (2 * n.size + 2) ⟨some self, v, S⟩
      ⟨some next, v', update S a (encodeNat (n + 1))⟩ := by
  simpa only [ha, incBits_encodeNat, MetaMathlibExt.BinaryNatEncoding.length_encodeNat] using
    run_bits hc hb hat S v ht

end Cslib.Complexity.PolynomialEncoding.BinarySucc
