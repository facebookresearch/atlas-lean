/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import Mathlib.Data.Fin.VecNotation

/-!
# Repeat a bit word once per physical fuel bit

Copy the source into an accumulator after consuming each fuel bit. The
source is preserved and the fuel is consumed. This operation takes time
polynomial in the two physical lengths, independently of their bit values.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Append one copy to the accumulated prefix on each fuel bit.**

Source: derived here. -/
noncomputable def repeatWordStep (k : Fin 4 ↪ K) : Program K Bool :=
  bind (pop (k 1)) fun
    | none => pure false
    | some _ => bind (copy (k 0) (k 2) (k 3)) fun _ => pure true

/-- **Write repeated copies without decoding a numeric fuel value.**

Source: derived here. -/
noncomputable def repeatWord (k : Fin 4 ↪ K) : Program K Unit := iterate (repeatWordStep k)

private theorem repeatWord_run_aux (k : Fin 4 ↪ K) (S : Store K) (fuel : ℕ)
    (hFuel : (S (k 1)).length = fuel) (h3 : S (k 3) = []) :
    Works (repeatWord k) (fuel * (2 * (S (k 0)).length + 4) + 2) S
      (some ((), setTwo S (k 1) (k 2) []
        ((List.replicate fuel (S (k 0))).flatten ++ S (k 2)))) := by
  let a := k 0
  let f := k 1
  let d := k 2
  let t := k 3
  let P := copy a d t
  let C (o : Option Bool) : Program K Bool := match o with
    | none => pure false
    | some _ => bind P fun _ => pure true
  induction fuel generalizing S with
  | zero =>
    have hf : S f = [] := List.length_eq_zero_iff.mp hFuel
    have hS : update S f [] = S := by rw [← hf, update_eq_self]
    have hp : Works (pop f) 1 S (some (none, S)) := by
      simpa only [hf, List.head?_nil, List.tail_nil, hS] using pop_run f S
    have h := bind_some (q := C) hp (pure_run false S)
    have he : setTwo S f d [] (S d) = S := by rw [setTwo, hS, update_eq_self]
    change Works (iterate (bind (pop f) C)) (0 * (2 * (S a).length + 4) + 2) S
      (some ((), setTwo S f d [] (S d)))
    simpa only [Nat.zero_mul, Nat.zero_add, he] using repeat_stop h
  | succ fuel ih =>
    cases hw : S f with
    | nil =>
      have hw' : S (k 1) = [] := hw
      rw [hw', List.length_nil] at hFuel
      omega
    | cons bit rest =>
      let U := update S f rest
      let T := setTwo S f d rest (S a ++ S d)
      have hp : Works (pop f) 1 S (some (some bit, U)) := by
        simpa only [hw, List.head?_cons, List.tail_cons] using pop_run f S
      have hUa : U a = S a := update_of_ne (k.injective.ne (by decide : (0 : Fin 4) ≠ 1)) _ _
      have hUd : U d = S d := update_of_ne (k.injective.ne (by decide : (2 : Fin 4) ≠ 1)) _ _
      have hUt : U t = [] :=
        (update_of_ne (k.injective.ne (by decide : (3 : Fin 4) ≠ 1)) _ _).trans h3
      have hc := copy_run a d t (k.injective.ne (by decide)) (k.injective.ne (by decide))
        (k.injective.ne (by decide)) U hUt
      have hCopy : Works P (2 * (S a).length + 2) U (some ((), T)) := by
        simpa only [hUa, hUd, U, T, setTwo] using hc
      have hStep := bind_some (q := C) hp
        (bind_some (q := fun _ : Unit => pure true) hCopy (pure_run true T))
      have hStep' : Works (repeatWordStep k) (2 * (S a).length + 4) S (some (true, T)) :=
        hStep.mono (by omega)
      have hTa : T a = S a := by
        have h1 : a ≠ f := k.injective.ne (by decide)
        have h2 : a ≠ d := k.injective.ne (by decide)
        simp only [T, setTwo, update_of_ne h1, update_of_ne h2]
      have hTd : T d = S a ++ S d := update_self _ _ _
      have hTf : T f = rest := by
        have he : f ≠ d := k.injective.ne (by decide)
        simp only [T, setTwo, update_of_ne he, update_self]
      have hTt : T t = [] := by
        have h1 : t ≠ f := k.injective.ne (by decide)
        have h2 : t ≠ d := k.injective.ne (by decide)
        simp only [T, setTwo, update_of_ne h1, update_of_ne h2, show S t = [] from h3]
      have hFuel' : (T (k 1)).length = fuel := by
        rw [show T (k 1) = rest from hTf]
        have hw' : S (k 1) = bit :: rest := hw
        simpa only [hw', List.length_cons, Nat.add_right_cancel_iff] using hFuel
      have hRec := ih T hFuel' hTt
      have hWords : (List.replicate fuel (S a)).flatten ++ (S a ++ S d) =
          (List.replicate (fuel + 1) (S a)).flatten ++ S d := by
        rw [List.replicate_add, List.flatten_append, List.append_assoc]
        simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hState : setTwo T f d [] ((List.replicate fuel (S a)).flatten ++ (S a ++ S d)) =
          setTwo S f d [] ((List.replicate (fuel + 1) (S a)).flatten ++ S d) := by
        rw [hWords]
        funext j
        by_cases hd : j = d
        · subst j
          simp only [setTwo, update_self]
        by_cases hf : j = f
        · subst j
          simp only [setTwo, update_of_ne hd, update_self]
        simp only [T, setTwo, update_of_ne hd, update_of_ne hf]
      rw [show T (k 0) = S (k 0) from hTa, show T (k 2) = S a ++ S d from hTd, hState] at hRec
      have h := repeat_more hStep' hRec
      change Works (iterate (repeatWordStep k))
        (2 * (S a).length + 4 + (fuel * (2 * (S a).length + 4) + 2)) S _ at h
      have he : 2 * (S a).length + 4 + (fuel * (2 * (S a).length + 4) + 2) =
          (fuel + 1) * (2 * (S a).length + 4) + 2 := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [repeatWord, he] using h

/-- **Actual runtime in the two physical word lengths.** The source survives and the framed
output is exactly the stated number of copies, followed by any original output suffix.

Source: derived here. -/
theorem repeatWord_run (k : Fin 4 ↪ K) (S : Store K) (h3 : S (k 3) = []) :
    Works (repeatWord k) ((S (k 1)).length * (2 * (S (k 0)).length + 4) + 2) S
      (some ((), setTwo S (k 1) (k 2) []
        ((List.replicate (S (k 1)).length (S (k 0))).flatten ++ S (k 2)))) :=
  repeatWord_run_aux k S _ rfl h3


/-- **Place the disposable fuel at stack 4 and keep the original at stack 1.**

Source: derived here. -/
def repeatKeptStacks (k : Fin 5 ↪ K) : Fin 4 ↪ K :=
  (⟨![0, 4, 2, 3], by decide⟩ : Fin 4 ↪ Fin 5).trans k

/-- **Repeat the word without consuming the caller's fuel.**

Source: derived here. -/
noncomputable def repeatWordKeep (k : Fin 5 ↪ K) : Program K Unit :=
  bind (copy (k 1) (k 4) (k 3)) fun _ => repeatWord (repeatKeptStacks k)

/-- **The actual reusable multiplication of physical word lengths.** Both input words are
preserved and all scratch stacks return empty.

Source: derived here. -/
theorem repeatWordKeep_run (k : Fin 5 ↪ K) (S : Store K) (h3 : S (k 3) = []) (h4 : S (k 4) = []) :
    Works (repeatWordKeep k) ((S (k 1)).length * (2 * (S (k 0)).length + 6) + 4) S
      (some ((), update S (k 2)
        ((List.replicate (S (k 1)).length (S (k 0))).flatten ++ S (k 2)))) := by
  let a := k 0
  let f := k 1
  let d := k 2
  let tmp := k 3
  let g := k 4
  let P := copy f g tmp
  let Q := repeatWord (repeatKeptStacks k)
  let T := update S g (S f)
  have hP : Works P (2 * (S f).length + 2) S (some ((), T)) := by
    have h := copy_run f g tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h3
    simpa only [show S g = [] from h4, List.append_nil] using h
  have hTa : T a = S a := update_of_ne (k.injective.ne (by decide : (0 : Fin 5) ≠ 4)) _ _
  have hTd : T d = S d := update_of_ne (k.injective.ne (by decide : (2 : Fin 5) ≠ 4)) _ _
  have hTg : T g = S f := update_self _ _ _
  have hTt : T tmp = [] :=
    (update_of_ne (k.injective.ne (by decide : (3 : Fin 5) ≠ 4)) _ _).trans h3
  have hQ := repeatWord_run (repeatKeptStacks k) T hTt
  change Works Q ((T g).length * (2 * (T a).length + 4) + 2) T
    (some ((), setTwo T g d [] ((List.replicate (T g).length (T a)).flatten ++ T d))) at hQ
  have he (w : List Bool) : setTwo T g d [] w = update S d w := by
    unfold T setTwo
    rw [update_idem, ← show S g = [] from h4, update_eq_self]
  rw [hTg, hTa, hTd, he] at hQ
  have h := bind_some (q := fun _ : Unit => Q) hP hQ
  change Works (bind P (fun _ => Q)) ((S f).length * (2 * (S a).length + 6) + 4) S _
  have hBudget : 2 * (S f).length + 2 + ((S f).length * (2 * (S a).length + 4) + 2) ≤
      (S f).length * (2 * (S a).length + 6) + 4 := by
    have heq : 2 * (S a).length + 6 = (2 * (S a).length + 4) + 2 := by omega
    rw [heq]
    simp only [Nat.mul_add]
    omega
  exact h.mono hBudget

/-- **The repeated word has the product of the two physical lengths.**

Source: derived here. -/
theorem length_repeatedWord (x : List Bool) (m : ℕ) :
    (List.replicate m x).flatten.length = m * x.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.add_mul, Nat.one_mul]
    omega

end Cslib.Complexity.PolynomialEncoding.StackWords
