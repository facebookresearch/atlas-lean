/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames

/-!
# Find a numeric index within a physical bound

Compare a canonical binary counter to a target word. Each failed comparison
consumes a physical fuel bit before incrementing the counter and the unary
output. Exhaustion rejects. A very large binary target therefore cannot
cause a loop of nonpolynomial length.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.TM2Program StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **One physically bounded counter comparison.** Stacks 0–3 hold the target, canonical
counter, fuel and unary output. Stacks 4–5 are scratch.

Source: derived here. -/
noncomputable def boundedIndexStep (k : Fin 6 ↪ K) : Program K Bool :=
  bind (equalWord (k 0) (k 1) (k 4) (k 5)) fun same =>
    if same then pure false else
      bind (pop (k 2)) fun
        | none => fail
        | some _ =>
          bind (bump (k 1) (k 4)) fun _ =>
            bind (pushWord (k 3) [true]) fun _ => pure true

/-- **Find the target by a sequence of fuel-charged steps.**

Source: derived here. -/
noncomputable def boundedUnaryIndex (k : Fin 6 ↪ K) : Program K Unit :=
  iterate (boundedIndexStep k)

private theorem encodeNat_word_eq {u v : ℕ} : encodeNat u = encodeNat v ↔ u = v := by
  constructor
  · intro h
    simpa only [decode_encodeNat] using congrArg decodeNat h
  · exact congrArg encodeNat

private theorem successor_length_le (w : List Bool) :
    (BinarySucc.incBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · simp [BinarySucc.incBits]
    · simp only [BinarySucc.incBits, List.length_cons]
      omega

private theorem boundedIndexStep_run (k : Fin 6 ↪ K) (S : Store K) (target count : ℕ)
    (ht : S (k 0) = encodeNat target) (hc : S (k 1) = encodeNat count)
    (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (boundedIndexStep k) (3 * (S (k 0)).length + 2 * (S (k 1)).length + 8) S
      (if target = count then some (false, S) else
        match S (k 2) with
        | [] => none
        | _ :: fuel => some (true, update (setTwo S (k 2) (k 1) fuel (encodeNat (count + 1)))
            (k 3) (true :: S (k 3)))) := by
  let a := k 0
  let b := k 1
  let f := k 2
  let dst := k 3
  let tmp := k 4
  let F (remaining : Option Bool) : Program K Bool :=
    match remaining with
    | none => fail
    | some _ => bind (bump b tmp) fun _ => bind (pushWord dst [true]) fun _ => pure true
  let C (same : Bool) := if same then pure false else bind (pop f) F
  have hd : Distinct4 a b (k 4) (k 5) :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  have hEq := equalWord_run a b (k 4) (k 5) hd S h4 h5
  have hv : S a = S b ↔ target = count := by
    rw [show S a = encodeNat target from ht, show S b = encodeNat count from hc, encodeNat_word_eq]
  change Works (bind (equalWord a b (k 4) (k 5)) C)
    (3 * (S a).length + 2 * (S b).length + 8) S _
  by_cases h : target = count
  · have hE : Works (equalWord a b (k 4) (k 5)) (3 * (S a).length + 3) S
        (some (true, S)) := by simpa only [hv, decide_eq_true h] using hEq
    have hr := bind_some (q := C) hE (pure_run false S)
    have htime : 3 * (S a).length + 3 + 1 ≤ 3 * (S a).length + 2 * (S b).length + 8 := by omega
    simpa only [ite_eq_left h] using hr.mono htime
  · have hE : Works (equalWord a b (k 4) (k 5)) (3 * (S a).length + 3) S
        (some (false, S)) := by simpa only [hv, decide_eq_false h] using hEq
    have hpop := pop_run f S
    cases hf : S f with
    | nil =>
      have hS : update S f [] = S := by rw [← hf, update_eq_self]
      have hp : Works (pop f) 1 S (some (none, S)) := by
        simpa only [hf, List.head?_nil, List.tail_nil, hS] using hpop
      have hr := bind_some (q := C) hE (bind_some (q := F) hp (fail_run (α := Bool) S))
      have htime : 3 * (S a).length + 3 + (1 + 1) ≤
          3 * (S a).length + 2 * (S b).length + 8 := by omega
      simpa only [ite_eq_right h, show S (k 2) = [] from hf] using hr.mono htime
    | cons z fuel =>
      let U := update S f fuel
      let T := setTwo S f b fuel (encodeNat (count + 1))
      let R := update T dst (true :: S dst)
      have hp : Works (pop f) 1 S (some (some z, U)) := by
        simpa only [hf, List.head?_cons, List.tail_cons] using hpop
      have hUb : U b = S b := update_of_ne (k.injective.ne (by decide : (1 : Fin 6) ≠ 2)) _ _
      have hUt : U tmp = [] :=
        (update_of_ne (k.injective.ne (by decide : (4 : Fin 6) ≠ 2)) _ _).trans h4
      have hB := bump_run b tmp (k.injective.ne (by decide)) U hUt
      have hb : Works (bump b tmp) (2 * (S b).length + 2) U (some ((), T)) := by
        simpa only [hUb, show S b = encodeNat count from hc, BinarySucc.incBits_encodeNat, U, T,
          setTwo] using hB
      have hd : T dst = S dst := by
        have hdb : dst ≠ b := k.injective.ne (by decide)
        have hdf : dst ≠ f := k.injective.ne (by decide)
        simp only [T, setTwo, update_of_ne hdb, update_of_ne hdf]
      have hp' : Works (pushWord dst [true]) 1 T (some ((), R)) := by
        simpa only [hd, List.cons_append, List.nil_append] using pushWord_run dst [true] T
      have hr := bind_some (q := C) hE (bind_some (q := F) hp
        (bind_some (q := fun _ : Unit => bind (pushWord dst [true]) fun _ => pure true) hb
          (bind_some (q := fun _ : Unit => pure true) hp' (pure_run true R))))
      have htime : 3 * (S a).length + 3 + (1 + (2 * (S b).length + 2 + (1 + 1))) ≤
          3 * (S a).length + 2 * (S b).length + 8 := by omega
      simpa only [ite_eq_right h, show S (k 2) = z :: fuel from hf] using hr.mono htime


private def unaryIndexStore (k : Fin 6 ↪ K) (S : Store K) (target count : ℕ) : Store K :=
  update (setTwo S (k 2) (k 1) ((S (k 2)).drop (target - count)) (encodeNat target))
    (k 3) (List.replicate (target - count) true ++ S (k 3))

private theorem boundedUnaryIndex_run_aux (k : Fin 6 ↪ K) (S : Store K) (target count steps L : ℕ)
    (ht : S (k 0) = encodeNat target) (hc : S (k 1) = encodeNat count)
    (hf : (S (k 2)).length = steps) (hL : (S (k 1)).length + steps ≤ L)
    (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (boundedUnaryIndex k) ((steps + 1) * (3 * (S (k 0)).length + 2 * L + 8)) S
      (if count ≤ target ∧ target ≤ count + steps then
        some ((), unaryIndexStore k S target count) else none) := by
  induction steps generalizing S count with
  | zero =>
    let C := 3 * (S (k 0)).length + 2 * L + 8
    have h0 : S (k 2) = [] := List.length_eq_zero_iff.mp hf
    have hcost : 3 * (S (k 0)).length + 2 * (S (k 1)).length + 8 ≤ C := by
      dsimp only [C]
      omega
    have hs := (boundedIndexStep_run k S target count ht hc h4 h5).mono hcost
    by_cases he : target = count
    · have hstep : Works (boundedIndexStep k) C S (some (false, S)) := by
        simpa only [ite_eq_left he] using hs
      have htgt : count ≤ target ∧ target ≤ count + 0 := by omega
      have hstore : unaryIndexStore k S target count = S := by
        have hf' : update S (k 2) (S (k 2)) = S := update_eq_self _ _
        have hc' : update S (k 1) (encodeNat count) = S := by rw [← hc, update_eq_self]
        simp only [unaryIndexStore, he, Nat.sub_self, List.drop_zero, List.replicate_zero,
          List.nil_append, setTwo, hf', hc', update_eq_self]
      simpa only [boundedUnaryIndex, Nat.zero_add, Nat.one_mul, ite_eq_left htgt, hstore] using
        repeat_stop hstep
    · have hstep : Works (boundedIndexStep k) C S none := by
        simpa only [ite_eq_right he, h0] using hs
      have htgt : ¬(count ≤ target ∧ target ≤ count + 0) := by omega
      simpa only [boundedUnaryIndex, Nat.zero_add, Nat.one_mul, ite_eq_right htgt] using
        repeat_fail hstep
  | succ steps ih =>
    let C := 3 * (S (k 0)).length + 2 * L + 8
    have hcost : 3 * (S (k 0)).length + 2 * (S (k 1)).length + 8 ≤ C := by
      dsimp only [C]
      omega
    have hs := (boundedIndexStep_run k S target count ht hc h4 h5).mono hcost
    by_cases he : target = count
    · have hstep : Works (boundedIndexStep k) C S (some (false, S)) := by
        simpa only [ite_eq_left he] using hs
      have htgt : count ≤ target ∧ target ≤ count + steps.succ := by omega
      have hstore : unaryIndexStore k S target count = S := by
        have hf' : update S (k 2) (S (k 2)) = S := update_eq_self _ _
        have hc' : update S (k 1) (encodeNat count) = S := by rw [← hc, update_eq_self]
        simp only [unaryIndexStore, he, Nat.sub_self, List.drop_zero, List.replicate_zero,
          List.nil_append, setTwo, hf', hc', update_eq_self]
      have hbudget : C ≤ (steps.succ + 1) * C := calc
        C = 1 * C := (Nat.one_mul C).symm
        _ ≤ (steps.succ + 1) * C := Nat.mul_le_mul_right _ (by omega)
      simpa only [boundedUnaryIndex, ite_eq_left htgt, hstore] using
        (repeat_stop hstep).mono hbudget
    · cases hw : S (k 2) with
      | nil => simp [hw] at hf
      | cons z fuel =>
        let T := update (setTwo S (k 2) (k 1) fuel (encodeNat (count + 1)))
          (k 3) (true :: S (k 3))
        have hstep : Works (boundedIndexStep k) C S (some (true, T)) := by
          simpa only [ite_eq_right he, hw] using hs
        have hT {i : Fin 6} (h2 : i ≠ 2) (h1 : i ≠ 1) (h3 : i ≠ 3) : T (k i) = S (k i) := by
          simp only [T, setTwo, update_of_ne (k.injective.ne h2),
            update_of_ne (k.injective.ne h1), update_of_ne (k.injective.ne h3)]
        have hT0 := hT (i := 0) (by decide) (by decide) (by decide)
        have hT1 : T (k 1) = encodeNat (count + 1) := by
          simp only [T, setTwo, update_of_ne (k.injective.ne (by decide : (1 : Fin 6) ≠ 3)),
            update_self]
        have hT2 : T (k 2) = fuel := by
          simp only [T, setTwo, update_of_ne (k.injective.ne (by decide : (2 : Fin 6) ≠ 3)),
            update_of_ne (k.injective.ne (by decide : (2 : Fin 6) ≠ 1)), update_self]
        have hT3 : T (k 3) = true :: S (k 3) := update_self _ _ _
        have hFuel : fuel.length = steps := by
          simpa only [hw, List.length_cons, Nat.add_right_cancel_iff] using hf
        have hGrow : (T (k 1)).length ≤ (S (k 1)).length + 1 := by
          rw [hT1, ← BinarySucc.incBits_encodeNat, ← hc]
          exact successor_length_le _
        have hLT : (T (k 1)).length + steps ≤ L := by omega
        have hTf : (T (k 2)).length = steps := (congrArg List.length hT2).trans hFuel
        have hrec := ih T (count + 1) (hT0.trans ht) hT1 hTf hLT
          ((hT (by decide) (by decide) (by decide)).trans h4)
          ((hT (by decide) (by decide) (by decide)).trans h5)
        rw [hT0] at hrec
        have htgt : (count + 1 ≤ target ∧ target ≤ count + 1 + steps) ↔
            (count ≤ target ∧ target ≤ count + steps.succ) := by omega
        have hstates (hv : count ≤ target ∧ target ≤ count + steps.succ) :
            unaryIndexStore k T target (count + 1) = unaryIndexStore k S target count := by
          have hn : target - count = (target - (count + 1)) + 1 := by omega
          have hdrop : ((S (k 2)).drop (target - count)) =
              (T (k 2)).drop (target - (count + 1)) := by
            rw [hn, hw, hT2, List.drop_succ_cons]
          have hrep : List.replicate (target - count) true ++ S (k 3) =
              List.replicate (target - (count + 1)) true ++ T (k 3) := by
            rw [hn, List.replicate_add, List.append_assoc, hT3]
            rfl
          unfold unaryIndexStore
          rw [hdrop, hrep]
          funext j
          by_cases h3 : j = k 3
          · subst j
            simp only [update_self]
          by_cases h1 : j = k 1
          · subst j
            simp only [setTwo, update_of_ne h3, update_self]
          by_cases h2 : j = k 2
          · subst j
            simp only [setTwo, update_of_ne h3, update_of_ne h1, update_self]
          simp only [T, setTwo, update_of_ne h3, update_of_ne h1, update_of_ne h2]
        have hr : Works (boundedUnaryIndex k) ((steps + 1) * C) T
            (if count ≤ target ∧ target ≤ count + steps.succ then
              some ((), unaryIndexStore k S target count) else none) := by
          by_cases hv : count ≤ target ∧ target ≤ count + steps.succ
          · simpa only [ite_eq_left (htgt.mpr hv), ite_eq_left hv, hstates hv] using hrec
          · simpa only [ite_eq_right (fun h => hv (htgt.mp h)), ite_eq_right hv] using hrec
        have hrun := repeat_more hstep hr
        have htime : C + (steps + 1) * C = (steps.succ + 1) * C := by
          have hsum : steps.succ + 1 = 1 + (steps + 1) := by omega
          rw [hsum]
          simpa only [Nat.one_mul] using (Nat.add_mul 1 (steps + 1) C).symm
        simpa only [boundedUnaryIndex, htime] using hrun

/-- **Convert a bounded canonical Nat to a unary index.** The target is on stack zero, the
counter starts empty on stack one, the usable fuel is on stack two and the unary result
is returned on stack three. Targets larger than the physical fuel cause failure.

Source: derived here. -/
theorem boundedUnaryIndex_run (k : Fin 6 ↪ K) (S : Store K) (target : ℕ)
    (ht : S (k 0) = encodeNat target) (h1 : S (k 1) = [])
    (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    let L := (S (k 2)).length
    Works (boundedUnaryIndex k) ((L + 1) * (3 * (S (k 0)).length + 2 * L + 8)) S
      (if target ≤ L then some ((), update (setTwo S (k 2) (k 1) ((S (k 2)).drop target)
        (encodeNat target)) (k 3) (List.replicate target true ++ S (k 3))) else none) := by
  have hc : S (k 1) = encodeNat 0 := h1
  have h := boundedUnaryIndex_run_aux k S target 0 _ _ ht hc rfl
    (by rw [h1, List.length_nil, Nat.zero_add]) h4 h5
  simpa only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and, unaryIndexStore] using h

end Cslib.Complexity.PolynomialEncoding.StackWords
