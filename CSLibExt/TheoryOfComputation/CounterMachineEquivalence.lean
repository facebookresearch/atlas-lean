/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachines
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Counter machines compute exactly the computable predicates

This file proves `Cslib.CounterMachineEquivalenceWanted.counter_decidable_iff_computablePred`:
a predicate on `ℕ` is counter-machine decidable (`Cslib.Decidability.CounterDecidable`) if and
only if it is a computable predicate (`ComputablePred`).

* From counter machines to computability: for runs from a single input, we store the program counter
  and a finite prefix containing register `0` and every register the program mentions. Registers
  beyond the prefix start at zero and remain zero. On these codes one step is primitive recursive,
  and the output is found by an unbounded search over the number of steps (`Partrec.rfindOpt`).
* From computability to counter machines: the characteristic function of a computable predicate
  is in Mathlib's basis `Nat.Partrec'` (zero, successor, projections, composition, primitive
  recursion and unbounded minimization). By induction on that basis, every such function is
  computed by a structured register program built from increment, decrement, sequencing and
  `while` loops on a register being nonzero: run on its inputs in prescribed registers, it
  terminates wherever the function is defined, with the value in a prescribed output register and
  the other registers below a prescribed bound unchanged. A structured program is then
  laid out as a list of counter-machine instructions, a loop becoming a jump on its register at
  its head and an unconditional jump back, through a register that the program never touches.

## References

* M. Minsky, *Computation: Finite and Infinite Machines*, 1967, §11.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Ch. I, Theorem 2.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CounterMachineEquivalenceWanted

open Cslib.Decidability

/-! ### Structured register programs -/

-- Structured register programs: increment, saturating decrement, sequencing, and a loop that
-- runs its body while a register is nonzero.
inductive Cmd where
  | inc : ℕ → Cmd
  | dec : ℕ → Cmd
  | seq : Cmd → Cmd → Cmd
  | loop : ℕ → Cmd → Cmd

-- Terminating runs of structured register programs, from initial to final registers.
inductive Exec : Cmd → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | inc (r : ℕ) (R : ℕ → ℕ) : Exec (.inc r) R (Function.update R r (R r + 1))
  | dec (r : ℕ) (R : ℕ → ℕ) : Exec (.dec r) R (Function.update R r (R r - 1))
  | seq {c d : Cmd} {R S T : ℕ → ℕ} : Exec c R S → Exec d S T → Exec (.seq c d) R T
  | loopDone {r : ℕ} {c : Cmd} {R : ℕ → ℕ} : R r = 0 → Exec (.loop r c) R R
  | loopStep {r : ℕ} {c : Cmd} {R S T : ℕ → ℕ} :
      R r ≠ 0 → Exec c R S → Exec (.loop r c) S T → Exec (.loop r c) R T

-- Number of counter-machine instructions of the layout of a structured program.
def Cmd.len : Cmd → ℕ
  | .inc _ => 1
  | .dec _ => 1
  | .seq c d => c.len + d.len
  | .loop _ c => c.len + 2

-- A strict upper bound on the registers a structured program mentions.
def Cmd.bound : Cmd → ℕ
  | .inc r => r + 1
  | .dec r => r + 1
  | .seq c d => max c.bound d.bound
  | .loop r c => max (r + 1) c.bound

-- Layout of a structured program as counter-machine instructions placed at offset `o`, using
-- register `z` (assumed to hold `0`) for unconditional jumps.
def Cmd.compile (z : ℕ) : Cmd → ℕ → List CounterInstr
  | .inc r, _ => [.inc r]
  | .dec r, _ => [.dec r]
  | .seq c d, o => Cmd.compile z c o ++ Cmd.compile z d (o + c.len)
  | .loop r c, o => .jz r (o + c.len + 2) :: (Cmd.compile z c (o + 1) ++ [.jz z o])

-- The layout of a structured program has `Cmd.len` instructions.
theorem Cmd.length_compile (z : ℕ) :
    ∀ (c : Cmd) (o : ℕ), (Cmd.compile z c o).length = c.len
  | .inc _, _ => rfl
  | .dec _, _ => rfl
  | .seq c d, o => by
    simp [Cmd.compile, Cmd.len, Cmd.length_compile z c, Cmd.length_compile z d]
  | .loop r c, o => by
    simp [Cmd.compile, Cmd.len, Cmd.length_compile z c]

-- A run leaves the registers from `Cmd.bound` on unchanged.
theorem Exec.eq_of_bound_le {c : Cmd} {R S : ℕ → ℕ} (h : Exec c R S) {j : ℕ}
    (hj : c.bound ≤ j) : S j = R j := by
  induction h with
  | inc r R =>
    simp only [Cmd.bound] at hj
    rw [Function.update_of_ne (by omega)]
  | dec r R =>
    simp only [Cmd.bound] at hj
    rw [Function.update_of_ne (by omega)]
  | seq _ _ ih₁ ih₂ =>
    simp only [Cmd.bound, max_le_iff] at hj
    rw [ih₂ hj.2, ih₁ hj.1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih₁ ih₂ =>
    simp only [Cmd.bound, max_le_iff] at hj ih₂
    rw [ih₂ hj, ih₁ hj.2]

-- Running `a + b` steps runs `a` steps and then `b`.
theorem counterExecN_add (prog : List CounterInstr) (a b : ℕ) (s : CounterState) :
    counterExecN prog (a + b) s = counterExecN prog b (counterExecN prog a s) := by
  simp only [counterExecN, Nat.add_comm a b, Function.iterate_add_apply]

private theorem counterExecN_one (prog : List CounterInstr) (s : CounterState) :
    counterExecN prog 1 s = counterStep prog s := rfl

-- A terminating run of a structured program is simulated by its layout.
theorem Exec.run {z : ℕ} {prog : List CounterInstr} {c : Cmd} {R S : ℕ → ℕ}
    (h : Exec c R S) : ∀ {o : ℕ}, c.bound ≤ z → R z = 0 →
      (∀ i < c.len, prog[o + i]? = (Cmd.compile z c o)[i]?) →
      ∃ t, counterExecN prog t ⟨o, R⟩ = ⟨o + c.len, S⟩ := by
  induction h with
  | inc r R =>
    intro o _ _ hp
    have h0 := hp 0 (by simp [Cmd.len])
    simp only [Nat.add_zero, Cmd.compile] at h0
    exact ⟨1, by simp [counterExecN_one, counterStep, h0, Cmd.len]⟩
  | dec r R =>
    intro o _ _ hp
    have h0 := hp 0 (by simp [Cmd.len])
    simp only [Nat.add_zero, Cmd.compile] at h0
    exact ⟨1, by simp [counterExecN_one, counterStep, h0, Cmd.len]⟩
  | @seq c d R S T h₁ _ ih₁ ih₂ =>
    intro o hz hR hp
    simp only [Cmd.bound, max_le_iff] at hz
    obtain ⟨t₁, ht₁⟩ := ih₁ (o := o) hz.1 hR fun i hi ↦ by
      rw [hp i (by simp only [Cmd.len]; omega), Cmd.compile,
        List.getElem?_append_left (by rw [Cmd.length_compile]; exact hi)]
    obtain ⟨t₂, ht₂⟩ := ih₂ (o := o + c.len) hz.2 ((h₁.eq_of_bound_le hz.1).trans hR)
      fun i hi ↦ by
        rw [Nat.add_assoc, hp (c.len + i) (by simp only [Cmd.len]; omega), Cmd.compile,
          List.getElem?_append_right (by rw [Cmd.length_compile]; omega), Cmd.length_compile,
          Nat.add_sub_cancel_left]
    refine ⟨t₁ + t₂, ?_⟩
    rw [counterExecN_add, ht₁, ht₂]
    simp only [Cmd.len, Nat.add_assoc]
  | @loopDone r c R hr =>
    intro o _ _ hp
    have h0 := hp 0 (by simp [Cmd.len])
    simp only [Nat.add_zero, Cmd.compile, List.getElem?_cons_zero] at h0
    exact ⟨1, by simp [counterExecN_one, counterStep, h0, hr, Cmd.len, Nat.add_assoc]⟩
  | @loopStep r c R S T hr h₁ h₂ ih₁ ih₂ =>
    intro o hz hR hp
    have hz' : c.bound ≤ z := le_of_max_le_right hz
    have h0 := hp 0 (by simp [Cmd.len])
    simp only [Nat.add_zero, Cmd.compile, List.getElem?_cons_zero] at h0
    have hS : S z = 0 := (h₁.eq_of_bound_le hz').trans hR
    obtain ⟨t₁, ht₁⟩ := ih₁ (o := o + 1) hz' hR fun i hi ↦ by
      rw [Nat.add_assoc, Nat.add_comm 1 i, hp (i + 1) (by simp only [Cmd.len]; omega),
        Cmd.compile, List.getElem?_cons_succ,
        List.getElem?_append_left (by rw [Cmd.length_compile]; exact hi)]
    have hback : prog[o + 1 + c.len]? = some (.jz z o) := by
      rw [Nat.add_assoc, Nat.add_comm 1 c.len, hp (c.len + 1) (by simp only [Cmd.len]; omega),
        Cmd.compile, List.getElem?_cons_succ,
        List.getElem?_append_right (by rw [Cmd.length_compile]), Cmd.length_compile,
        Nat.sub_self]
      rfl
    obtain ⟨t₂, ht₂⟩ := ih₂ (o := o) hz hS hp
    refine ⟨1 + t₁ + 1 + t₂, ?_⟩
    rw [counterExecN_add, counterExecN_add, counterExecN_add]
    have e₁ : counterExecN prog 1 ⟨o, R⟩ = ⟨o + 1, R⟩ := by
      simp [counterExecN_one, counterStep, h0, hr]
    have e₂ : counterExecN prog 1 ⟨o + 1 + c.len, S⟩ = ⟨o, S⟩ := by
      simp [counterExecN_one, counterStep, hback, hS]
    rw [e₁, ht₁, e₂, ht₂]

open Classical in
/-- A structured program whose runs compute the characteristic function of `P` on the input in
register `0` yields counter-machine decidability of `P`. -/
private theorem counterDecidable_of_cmd {P : ℕ → Prop} (c : Cmd)
    (hc : ∀ n, ∃ S, Exec c (fun i ↦ [n].getD i 0) S ∧ S 0 = if P n then 1 else 0) :
    CounterDecidable P := by
  rw [counterDecidable_iff]
  refine ⟨Cmd.compile (c.bound + 1) c 0, fun n ↦ ?_⟩
  obtain ⟨S, hS, hS0⟩ := hc n
  obtain ⟨t, ht⟩ := hS.run (z := c.bound + 1) (prog := Cmd.compile (c.bound + 1) c 0) (o := 0)
    (by omega) (by simp) fun i _ ↦ by rw [Nat.zero_add]
  have hinit : counterInit [n] = ⟨0, fun i ↦ [n].getD i 0⟩ := rfl
  refine ⟨t, ?_, ?_⟩
  · rw [hinit, ht, Cmd.length_compile, Nat.zero_add]
  · rw [hinit, ht]
    exact hS0

/-! ### Register macros -/

/-- A program that leaves the registers unchanged. -/
private def nop : Cmd := .seq (.inc 0) (.dec 0)

private theorem exec_nop (R : ℕ → ℕ) : Exec nop R R := by
  have h := Exec.seq (Exec.inc 0 R) (Exec.dec 0 _)
  rwa [Function.update_self, Nat.add_sub_cancel, Function.update_idem,
    Function.update_eq_self] at h

/-- Set register `r` to `0`. -/
private def clear (r : ℕ) : Cmd := .loop r (.dec r)

private theorem exec_clear (r : ℕ) : ∀ (k : ℕ) (R : ℕ → ℕ), R r = k →
    ∃ S, Exec (clear r) R S ∧ S r = 0 ∧ ∀ j, j ≠ r → S j = R j := by
  intro k
  induction k with
  | zero => exact fun R hk ↦ ⟨R, .loopDone hk, hk, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro R hk
    obtain ⟨S, hS, hS0, hSj⟩ := ih (Function.update R r (R r - 1)) (by simp [hk])
    refine ⟨S, .loopStep (by omega) (.dec r R) hS, hS0, fun j hj ↦ ?_⟩
    rw [hSj j hj, Function.update_of_ne hj]

/-- Add register `a` to register `b`, emptying `a`, for `a ≠ b` (`mv a a` with `a` nonzero
loops). -/
private def mv (a b : ℕ) : Cmd := .loop a (.seq (.dec a) (.inc b))

private theorem exec_mv {a b : ℕ} (hab : a ≠ b) : ∀ (k : ℕ) (R : ℕ → ℕ), R a = k →
    ∃ S, Exec (mv a b) R S ∧ S a = 0 ∧ S b = R b + R a ∧
      ∀ j, j ≠ a → j ≠ b → S j = R j := by
  intro k
  induction k with
  | zero => exact fun R hk ↦ ⟨R, .loopDone hk, hk, by simp [hk], fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    intro R hk
    obtain ⟨R₂, hb, hR₂⟩ : ∃ R₂, Exec (.seq (.dec a) (.inc b)) R R₂ ∧
        R₂ = Function.update (Function.update R a (R a - 1)) b
          (Function.update R a (R a - 1) b + 1) :=
      ⟨_, Exec.seq (Exec.dec a R) (Exec.inc b _), rfl⟩
    obtain ⟨S, hS, hSa, hSb, hSj⟩ := ih R₂ (by simp [hR₂, hab, hk])
    refine ⟨S, .loopStep (by omega) hb hS, hSa, ?_, fun j hja hjb ↦ ?_⟩
    · rw [hSb, hR₂]
      simp [hab, Ne.symm hab, hk]
      omega
    · rw [hSj j hja hjb, hR₂]
      simp [hja, hjb]

/-- Add register `a` to registers `b` and `t`, emptying `a`, for pairwise distinct `a`, `b` and
`t`. -/
private def mv₂ (a b t : ℕ) : Cmd := .loop a (.seq (.dec a) (.seq (.inc b) (.inc t)))

private theorem exec_mv₂ {a b t : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ∀ (k : ℕ) (R : ℕ → ℕ), R a = k →
    ∃ S, Exec (mv₂ a b t) R S ∧ S a = 0 ∧ S b = R b + R a ∧ S t = R t + R a ∧
      ∀ j, j ≠ a → j ≠ b → j ≠ t → S j = R j := by
  intro k
  induction k with
  | zero => exact fun R hk ↦ ⟨R, .loopDone hk, hk, by simp [hk], by simp [hk],
      fun _ _ _ _ ↦ rfl⟩
  | succ k ih =>
    intro R hk
    obtain ⟨R₃, hb, hR₃⟩ : ∃ R₃, Exec (.seq (.dec a) (.seq (.inc b) (.inc t))) R R₃ ∧
        R₃ = Function.update (Function.update (Function.update R a (R a - 1)) b
          (Function.update R a (R a - 1) b + 1)) t
          (Function.update (Function.update R a (R a - 1)) b
            (Function.update R a (R a - 1) b + 1) t + 1) :=
      ⟨_, Exec.seq (Exec.dec a R) (Exec.seq (Exec.inc b _) (Exec.inc t _)), rfl⟩
    obtain ⟨S, hS, hSa, hSb, hSt, hSj⟩ := ih R₃ (by simp [hR₃, hab, hat, hk])
    refine ⟨S, .loopStep (by omega) hb hS, hSa, ?_, ?_, fun j hja hjb hjt ↦ ?_⟩
    · rw [hSb, hR₃]
      simp [hab, Ne.symm hab, hbt, hat, hk]
      omega
    · rw [hSt, hR₃]
      simp [hat, Ne.symm hat, Ne.symm hbt, hab, hk]
      omega
    · rw [hSj j hja hjb hjt, hR₃]
      simp [hja, hjb, hjt]

/-- Copy register `a` into register `out`, through the scratch registers `s` and `t`. -/
private def setFrom (a out s t : ℕ) : Cmd :=
  .seq (clear s) (.seq (clear t) (.seq (mv₂ a s t) (.seq (mv t a) (.seq (clear out) (mv s out)))))

private theorem exec_setFrom {a out s t B : ℕ} (ha : a < B) (hout : out < B) (hs : B ≤ s)
    (ht : B ≤ t) (hst : s ≠ t) (R : ℕ → ℕ) :
    ∃ S, Exec (setFrom a out s t) R S ∧ S out = R a ∧ ∀ j < B, j ≠ out → S j = R j := by
  obtain ⟨R₁, h₁, h₁s, h₁j⟩ := exec_clear s _ R rfl
  obtain ⟨R₂, h₂, h₂t, h₂j⟩ := exec_clear t _ R₁ rfl
  obtain ⟨R₃, h₃, h₃a, h₃s, h₃t, h₃j⟩ :=
    exec_mv₂ (a := a) (b := s) (t := t) (by omega) (by omega) hst _ R₂ rfl
  obtain ⟨R₄, h₄, h₄t, h₄a, h₄j⟩ := exec_mv (a := t) (b := a) (by omega) _ R₃ rfl
  obtain ⟨R₅, h₅, h₅o, h₅j⟩ := exec_clear out _ R₄ rfl
  obtain ⟨R₆, h₆, h₆s, h₆o, h₆j⟩ := exec_mv (a := s) (b := out) (by omega) _ R₅ rfl
  refine ⟨R₆, h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆)))), ?_, fun j hj hjo ↦ ?_⟩
  · rw [h₆o, h₅o, h₅j s (by omega), h₄j s (by omega) (by omega), h₃s, h₂j s hst, h₁s,
      h₂j a (by omega), h₁j a (by omega)]
    simp
  · rw [h₆j j (by omega) hjo, h₅j j hjo]
    by_cases hja : j = a
    · subst hja
      rw [h₄a, h₃a, h₃t, h₂t, h₂j j (by omega), h₁j j (by omega)]
      simp
    · rw [h₄j j (by omega) hja, h₃j j hja (by omega) (by omega), h₂j j (by omega),
        h₁j j (by omega)]

/-- Run a family of programs one after the other. -/
private def seqFin : {n : ℕ} → (Fin n → Cmd) → Cmd
  | 0, _ => nop
  | _ + 1, cs => .seq (cs 0) (seqFin fun i ↦ cs i.succ)

private theorem exec_seqFin {B : ℕ} {Q : (ℕ → ℕ) → Prop} :
    ∀ {n : ℕ} (cs : Fin n → Cmd) (outs : Fin n → ℕ) (w : Fin n → ℕ),
    (∀ i, outs i < B) → Function.Injective outs →
    (∀ R R', Q R → (∀ j < B, (∀ i, j ≠ outs i) → R' j = R j) → Q R') →
    (∀ i R, Q R → ∃ S, Exec (cs i) R S ∧ S (outs i) = w i ∧
      ∀ j < B, j ≠ outs i → S j = R j) →
    ∀ R, Q R → ∃ S, Exec (seqFin cs) R S ∧ (∀ i, S (outs i) = w i) ∧
      ∀ j < B, (∀ i, j ≠ outs i) → S j = R j := by
  intro n
  induction n with
  | zero =>
    intro cs outs w _ _ _ _ R _
    exact ⟨R, exec_nop R, fun i ↦ i.elim0, fun _ _ _ ↦ rfl⟩
  | succ n ih =>
    intro cs outs w hB hinj hQ hcs R hR
    obtain ⟨S₁, h₁, h₁o, h₁j⟩ := hcs 0 R hR
    have hR₁ : Q S₁ := hQ R S₁ hR fun j hj hji ↦ h₁j j hj (hji 0)
    obtain ⟨S₂, h₂, h₂o, h₂j⟩ := ih (fun i ↦ cs i.succ) (fun i ↦ outs i.succ)
      (fun i ↦ w i.succ) (fun i ↦ hB _) (hinj.comp (Fin.succ_injective _))
      (fun R R' hR hRR' ↦ hQ R R' hR fun j hj hji ↦ hRR' j hj fun i ↦ hji i.succ)
      (fun i ↦ hcs i.succ) S₁ hR₁
    refine ⟨S₂, h₁.seq h₂, fun i ↦ ?_, fun j hj hji ↦ ?_⟩
    · refine Fin.cases ?_ (fun i ↦ h₂o i) i
      rw [h₂j _ (hB 0) fun i h ↦ Fin.succ_ne_zero i (hinj h).symm, h₁o]
    · rw [h₂j j hj fun i ↦ hji i.succ, h₁j j hj (hji 0)]

/-! ### Computing the basis functions -/

-- `f` is computed by structured programs: for any input registers `inp`, output register `out`
-- and bound `b` above both, some program, run on registers holding a vector `v` in `inp` with
-- `y ∈ f v`, terminates with `y` in `out` and every other register below `b` unchanged.
def Computes {n : ℕ} (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∀ (inp : Fin n → ℕ) (out b : ℕ), (∀ i, inp i < b) → out < b →
    ∃ c : Cmd, ∀ (R : ℕ → ℕ) (y : ℕ), y ∈ f (List.Vector.ofFn fun i ↦ R (inp i)) →
      ∃ S, Exec c R S ∧ S out = y ∧ ∀ j < b, j ≠ out → S j = R j

private theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ}
    {g : Fin n → List.Vector ℕ m →. ℕ} (hf : Computes f) (hg : ∀ i, Computes (g i))
    (F : List.Vector ℕ m →. ℕ)
    (hF : ∀ v y, y ∈ F v → ∃ w : List.Vector ℕ n, (∀ i, w.get i ∈ g i v) ∧ y ∈ f w) :
    Computes F := by
  intro inp out b hinp hout
  have hg' : ∀ i, ∃ c : Cmd, ∀ (R : ℕ → ℕ) (y : ℕ),
      y ∈ g i (List.Vector.ofFn fun k ↦ R (inp k)) →
      ∃ S, Exec c R S ∧ S (b + i) = y ∧ ∀ j < b + n, j ≠ b + i → S j = R j :=
    fun i ↦ hg i inp (b + i) (b + n) (fun k ↦ by have := hinp k; omega) (by omega)
  choose cs hcs using hg'
  obtain ⟨cf, hcf⟩ := hf (fun i ↦ b + i) out (b + n) (fun i ↦ by omega) (by omega)
  refine ⟨.seq (seqFin cs) cf, fun R y hy ↦ ?_⟩
  obtain ⟨w, hw, hyf⟩ := hF _ y hy
  obtain ⟨S₁, h₁, h₁o, h₁j⟩ := exec_seqFin (B := b + n)
    (Q := fun R' ↦ ∀ k, R' (inp k) = R (inp k)) cs (fun i ↦ b + i) (fun i ↦ w.get i)
    (fun i ↦ by omega) (fun i j h ↦ Fin.ext (by simpa using h))
    (fun R₁ R₂ h₁ h₁₂ k ↦ by
      rw [h₁₂ _ (by have := hinp k; omega) fun i ↦ by have := hinp k; omega, h₁ k])
    (fun i R' hR' ↦ hcs i R' _ (by
      have : (List.Vector.ofFn fun k ↦ R' (inp k)) = List.Vector.ofFn fun k ↦ R (inp k) :=
        congrArg List.Vector.ofFn (funext hR')
      rw [this]
      exact hw i)) R fun _ ↦ rfl
  obtain ⟨S₂, h₂, h₂o, h₂j⟩ := hcf S₁ y (by
    have : (List.Vector.ofFn fun i ↦ S₁ (b + i)) = w := by
      rw [← List.Vector.ofFn_get w]
      exact congrArg List.Vector.ofFn (funext h₁o)
    rw [this]
    exact hyf)
  refine ⟨S₂, h₁.seq h₂, h₂o, fun j hj hjo ↦ ?_⟩
  rw [h₂j j (by omega) hjo, h₁j j (by omega) fun i ↦ by omega]

private theorem computes_zero : Computes fun _ : List.Vector ℕ 0 ↦ Part.some 0 := by
  intro _ out _ _ _
  refine ⟨clear out, fun R y hy ↦ ?_⟩
  obtain ⟨S, hS, hSo, hSj⟩ := exec_clear out _ R rfl
  exact ⟨S, hS, by rw [hSo, Part.mem_some_iff.1 hy], fun j _ hj ↦ hSj j hj⟩

private theorem computes_succ :
    Computes fun v : List.Vector ℕ 1 ↦ Part.some (Nat.succ v.head) := by
  intro inp out b hinp hout
  refine ⟨.seq (setFrom (inp 0) out b (b + 1)) (.inc out), fun R y hy ↦ ?_⟩
  obtain ⟨S, hS, hSo, hSj⟩ :=
    exec_setFrom (B := b) (s := b) (t := b + 1) (hinp 0) hout le_rfl (by omega) (by omega) R
  refine ⟨_, hS.seq (.inc out S), ?_, fun j hj hjo ↦ ?_⟩
  · rw [Part.mem_some_iff.1 hy, List.Vector.head_ofFn]
    simp [hSo]
  · rw [Function.update_of_ne hjo, hSj j hj hjo]

private theorem computes_get {n : ℕ} (i : Fin n) :
    Computes fun v : List.Vector ℕ n ↦ Part.some (v.get i) := by
  intro inp out b hinp hout
  refine ⟨setFrom (inp i) out b (b + 1), fun R y hy ↦ ?_⟩
  obtain ⟨S, hS, hSo, hSj⟩ :=
    exec_setFrom (B := b) (s := b) (t := b + 1) (hinp i) hout le_rfl (by omega) (by omega) R
  refine ⟨S, hS, ?_, hSj⟩
  rw [Part.mem_some_iff.1 hy, List.Vector.get_ofFn, hSo]

private theorem computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ} (hf : Computes fun v ↦ Part.some (f v))
    (hg : Computes fun v ↦ Part.some (g v)) :
    Computes fun v : List.Vector ℕ (n + 1) ↦
      Part.some (v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)) := by
  intro inp out b hinp hout
  obtain ⟨cf, hcf⟩ := hf (fun i ↦ inp i.succ) (b + 2) (b + 3)
    (fun i ↦ by have := hinp i.succ; omega) (by omega)
  obtain ⟨cg, hcg⟩ :=
    hg (Fin.cons (b + 1) (Fin.cons (b + 2) fun i ↦ inp i.succ) : Fin (n + 2) → ℕ) (b + 2)
    (b + 3) (fun i ↦ by
      refine Fin.cases (by simp) (fun i ↦ Fin.cases (by simp) (fun i ↦ ?_) i) i
      have := hinp i.succ
      simp only [Fin.cons_succ]
      omega) (by omega)
  refine ⟨.seq (setFrom (inp 0) b (b + 3) (b + 4)) (.seq (clear (b + 1)) (.seq cf
    (.seq (.loop b (.seq (.dec b) (.seq cg (.inc (b + 1))))) (.seq (clear out) (mv (b + 2) out))))),
    fun R y hy ↦ ?_⟩
  set tv : List.Vector ℕ n := List.Vector.ofFn fun i ↦ R (inp i.succ) with htv
  set val : ℕ → ℕ := fun k ↦ k.rec (f tv) fun y IH ↦ g (y ::ᵥ IH ::ᵥ tv) with hval
  have hy' : y = val (R (inp 0)) := by
    rw [Part.mem_some_iff.1 hy, List.Vector.head_ofFn, List.Vector.tail_ofFn]
  have hloop : ∀ (m k : ℕ) (S : ℕ → ℕ), S b = m → S (b + 1) = k → S (b + 2) = val k →
      (∀ j < b, S j = R j) → ∃ T, Exec (.loop b (.seq (.dec b) (.seq cg (.inc (b + 1))))) S T ∧
        T (b + 2) = val (k + m) ∧ ∀ j < b, T j = R j := by
    intro m
    induction m with
    | zero => exact fun k S hm _ hv hS ↦ ⟨S, .loopDone hm, hv, hS⟩
    | succ m ih =>
      intro k S hm hk hv hS
      have hd := Exec.dec b S
      obtain ⟨S₂, h₂, h₂o, h₂j⟩ := hcg (Function.update S b (S b - 1)) (val (k + 1)) (by
        have hin : (List.Vector.ofFn fun i ↦ Function.update S b (S b - 1)
            ((Fin.cons (b + 1) (Fin.cons (b + 2) fun i ↦ inp i.succ) : Fin (n + 2) → ℕ) i)) =
            k ::ᵥ val k ::ᵥ tv := by
          simp only [List.Vector.ofFn, Fin.cons_zero, Fin.cons_succ]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hk, hv, htv]
          congr 2
          refine congrArg List.Vector.ofFn (funext fun i ↦ ?_)
          rw [Function.update_of_ne (by have := hinp i.succ; omega), hS _ (hinp i.succ)]
        rw [hin]
        exact Part.mem_some _)
      have hi := Exec.inc (b + 1) S₂
      obtain ⟨T, hT, hTo, hTj⟩ := ih (k + 1) (Function.update S₂ (b + 1) (S₂ (b + 1) + 1))
        (by rw [Function.update_of_ne (by omega), h₂j b (by omega) (by omega)]; simp [hm])
        (by simp [h₂j (b + 1) (by omega) (by omega), hk])
        (by rw [Function.update_of_ne (by omega), h₂o])
        (fun j hj ↦ by
          rw [Function.update_of_ne (by omega), h₂j j (by omega) (by omega),
            Function.update_of_ne (by omega), hS j hj])
      refine ⟨T, .loopStep (by omega) (hd.seq (h₂.seq hi)) hT, ?_, hTj⟩
      rw [hTo, Nat.add_right_comm, Nat.add_assoc]
  obtain ⟨R₁, h₁, h₁o, h₁j⟩ :=
    exec_setFrom (B := b + 3) (a := inp 0) (out := b) (s := b + 3) (t := b + 4)
      (by have := hinp 0; omega) (by omega) le_rfl (by omega) (by omega) R
  obtain ⟨R₂, h₂, h₂o, h₂j⟩ := exec_clear (b + 1) _ R₁ rfl
  obtain ⟨R₃, h₃, h₃o, h₃j⟩ := hcf R₂ (f tv) (by
    have : (List.Vector.ofFn fun i ↦ R₂ (inp i.succ)) = tv := by
      rw [htv]
      congr 1
      funext i
      have := hinp i.succ
      rw [h₂j _ (by omega), h₁j _ (by omega) (by omega)]
    rw [this]
    exact Part.mem_some _)
  obtain ⟨R₄, h₄, h₄o, h₄j⟩ := hloop (R (inp 0)) 0 R₃
    (by rw [h₃j b (by omega) (by omega), h₂j b (by omega), h₁o])
    (by rw [h₃j _ (by omega) (by omega), h₂o])
    (by rw [h₃o]; rfl)
    (fun j hj ↦ by rw [h₃j j (by omega) (by omega), h₂j j (by omega), h₁j j (by omega) (by omega)])
  obtain ⟨R₅, h₅, h₅o, h₅j⟩ := exec_clear out _ R₄ rfl
  obtain ⟨R₆, h₆, h₆s, h₆o, h₆j⟩ := exec_mv (a := b + 2) (b := out) (by omega) _ R₅ rfl
  refine ⟨R₆, h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆)))), ?_, fun j hj hjo ↦ ?_⟩
  · rw [h₆o, h₅o, h₅j _ (by omega), h₄o, hy', Nat.zero_add, Nat.zero_add]
  · rw [h₆j j (by omega) hjo, h₅j j hjo, h₄j j hj]

private theorem computes_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : Computes fun v ↦ Part.some (f v)) :
    Computes fun v ↦ Nat.rfind fun k ↦ Part.some (decide (f (k ::ᵥ v) = 0)) := by
  intro inp out b hinp hout
  obtain ⟨cf, hcf⟩ := hf (Fin.cons b inp : Fin (n + 1) → ℕ) (b + 1) (b + 2)
    (fun i ↦ Fin.cases (by simp) (fun i ↦ by have := hinp i; simp only [Fin.cons_succ]; omega) i)
    (by omega)
  refine ⟨.seq (clear b) (.seq cf (.seq (.loop (b + 1) (.seq (.inc b) cf))
    (.seq (clear out) (mv b out)))), fun R y hy ↦ ?_⟩
  set v : List.Vector ℕ n := List.Vector.ofFn fun i ↦ R (inp i) with hv
  replace hy := Nat.mem_rfind.1 hy
  have hy₁ : f (y ::ᵥ v) = 0 := by simpa using hy.1
  have hy₂ : ∀ m < y, f (m ::ᵥ v) ≠ 0 := fun m hm ↦ by simpa using hy.2 hm
  have hrun : ∀ (k : ℕ) (S : ℕ → ℕ), S b = k → (∀ j < b, S j = R j) →
      ∃ S', Exec cf S S' ∧ S' (b + 1) = f (k ::ᵥ v) ∧ S' b = k ∧ ∀ j < b, S' j = R j := by
    intro k S hk hS
    obtain ⟨S', h', h'o, h'j⟩ := hcf S (f (k ::ᵥ v)) (by
      have : (List.Vector.ofFn fun i ↦ S ((Fin.cons b inp : Fin (n + 1) → ℕ) i)) = k ::ᵥ v := by
        simp only [List.Vector.ofFn, Fin.cons_zero, Fin.cons_succ, hk, hv]
        congr 1
        exact congrArg List.Vector.ofFn (funext fun i ↦ hS _ (hinp i))
      rw [this]
      exact Part.mem_some _)
    exact ⟨S', h', h'o, by rw [h'j b (by omega) (by omega), hk],
      fun j hj ↦ by rw [h'j j (by omega) (by omega), hS j hj]⟩
  have hloop : ∀ (d k : ℕ) (S : ℕ → ℕ), k + d = y → S b = k → S (b + 1) = f (k ::ᵥ v) →
      (∀ j < b, S j = R j) → ∃ T, Exec (.loop (b + 1) (.seq (.inc b) cf)) S T ∧
        T b = y ∧ ∀ j < b, T j = R j := by
    intro d
    induction d with
    | zero =>
      intro k S hd hk hr hS
      rw [Nat.add_zero] at hd
      subst hd
      exact ⟨S, .loopDone (by rw [hr, hy₁]), hk, hS⟩
    | succ d ih =>
      intro k S hd hk hr hS
      have hi := Exec.inc b S
      obtain ⟨S', h', h'o, h'b, h'j⟩ := hrun (k + 1) (Function.update S b (S b + 1)) (by simp [hk])
        (fun j hj ↦ by rw [Function.update_of_ne (by omega), hS j hj])
      obtain ⟨T, hT, hTb, hTj⟩ := ih (k + 1) S' (by omega) h'b h'o h'j
      exact ⟨T, .loopStep (by rw [hr]; exact hy₂ k (by omega)) (hi.seq h') hT, hTb, hTj⟩
  obtain ⟨R₁, h₁, h₁o, h₁j⟩ := exec_clear b _ R rfl
  obtain ⟨R₂, h₂, h₂o, h₂b, h₂j⟩ := hrun 0 R₁ h₁o fun j hj ↦ h₁j j (by omega)
  obtain ⟨R₃, h₃, h₃b, h₃j⟩ := hloop y 0 R₂ (Nat.zero_add y) h₂b h₂o h₂j
  obtain ⟨R₄, h₄, h₄o, h₄j⟩ := exec_clear out _ R₃ rfl
  obtain ⟨R₅, h₅, h₅s, h₅o, h₅j⟩ := exec_mv (a := b) (b := out) (by omega) _ R₄ rfl
  refine ⟨R₅, h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅))), ?_, fun j hj hjo ↦ ?_⟩
  · rw [h₅o, h₄o, h₄j _ (by omega), h₃b, Nat.zero_add]
  · rw [h₅j j (by omega) hjo, h₄j j hjo, h₃j j hj]

-- Every primitive recursive function is computed by structured programs.
theorem computes_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Computes fun v ↦ Part.some (f v) := by
  induction hf with
  | zero => exact computes_zero
  | succ => exact computes_succ
  | get i => exact computes_get i
  | comp g _ _ ihf ihg =>
    exact computes_comp (g := fun i v ↦ Part.some (g i v)) ihf ihg _ fun v y hy ↦
      ⟨List.Vector.ofFn fun i ↦ g i v, fun i ↦ by
        rw [List.Vector.get_ofFn]
        exact Part.mem_some _, hy⟩
  | prec _ _ ihf ihg => exact computes_prec ihf ihg

private theorem mem_mOfFn : ∀ {n : ℕ} {f : Fin n → Part ℕ} {w : List.Vector ℕ n},
    w ∈ List.Vector.mOfFn f → ∀ i, w.get i ∈ f i
  | 0, _, _, _, i => i.elim0
  | n + 1, f, w, h, i => by
    simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some,
      Part.mem_some_iff] at h
    obtain ⟨a, ha, u, hu, rfl⟩ := h
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simpa using ha
    · simpa using mem_mOfFn hu i

private theorem computes_of_partrec' {n : ℕ} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    Computes f := by
  induction hf with
  | prim hf => exact computes_of_primrec' hf
  | comp g _ _ ihf ihg =>
    refine computes_comp ihf ihg _ fun v y hy ↦ ?_
    have hy' : y ∈ (List.Vector.mOfFn fun i ↦ g i v).bind _ := hy
    obtain ⟨w, hw, hy⟩ := Part.mem_bind_iff.1 hy'
    exact ⟨w, mem_mOfFn hw, hy⟩
  | rfind _ ihf => exact computes_rfind ihf

open Classical in
private theorem counterDecidable_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    CounterDecidable P := by
  have h₁ : Nat.Partrec' fun v : List.Vector ℕ 1 ↦ charFun P v.head :=
    Nat.Partrec'.part_iff₁.2 (computablePred_iff_partrec_charFun.1 hP)
  obtain ⟨c, hc⟩ := computes_of_partrec' h₁ (fun _ ↦ 0) 0 1 (fun _ ↦ by omega) (by omega)
  refine counterDecidable_of_cmd c fun n ↦ ?_
  obtain ⟨S, hS, hS0, -⟩ := hc (fun i ↦ [n].getD i 0) (if P n then 1 else 0) (by
    change _ ∈ charFun P (List.Vector.ofFn fun _ ↦ [n].getD 0 0).head
    rw [List.Vector.head_ofFn]
    exact Part.mem_some _)
  exact ⟨S, hS, hS0⟩

/-! ### From counter machines to computability -/

-- The register an instruction mentions.
def instrReg : CounterInstr → ℕ
  | .inc r => r
  | .dec r => r
  | .jz r _ => r

-- A strict upper bound on the registers a program mentions, and at least `1`.
def regBound (prog : List CounterInstr) : ℕ := (prog.map instrReg).sum + 1

-- Every instruction of a program mentions a register below `regBound`.
theorem instrReg_lt {prog : List CounterInstr} {ins : CounterInstr} (h : ins ∈ prog) :
    instrReg ins < regBound prog :=
  Nat.lt_succ_of_le (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem h))

/-- Code of a configuration: the program counter and the first `B` registers. -/
private def encS (B : ℕ) (s : CounterState) : ℕ × List ℕ := (s.pc, (List.range B).map s.regs)

/-- The configuration of a code, with all registers past the list holding `0`. -/
private def decS (x : ℕ × List ℕ) : CounterState := ⟨x.1, fun i ↦ x.2.getD i 0⟩

private theorem getD_map_range (B : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    ((List.range B).map f).getD j 0 = if j < B then f j else 0 := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

private theorem decS_encS {B : ℕ} {s : CounterState} (hs : ∀ j, B ≤ j → s.regs j = 0) :
    decS (encS B s) = s := by
  cases s with
  | mk pc regs =>
    simp only [decS, encS, CounterState.mk.injEq, true_and]
    funext j
    rw [getD_map_range]
    split_ifs with h
    · rfl
    · exact (hs j (by omega)).symm

private theorem counterStep_regs_eq_zero {prog : List CounterInstr} {s : CounterState} {j : ℕ}
    (hj : regBound prog ≤ j) (hs : s.regs j = 0) : (counterStep prog s).regs j = 0 := by
  unfold counterStep
  split
  · exact hs
  next r h =>
    have := instrReg_lt (List.mem_of_getElem? h)
    simp only [instrReg] at this
    simp [Function.update_of_ne (show j ≠ r by omega), hs]
  next r h =>
    have := instrReg_lt (List.mem_of_getElem? h)
    simp only [instrReg] at this
    simp [Function.update_of_ne (show j ≠ r by omega), hs]
  · exact hs

/-- One step on codes. -/
private def stepE (prog : List CounterInstr) (x : ℕ × List ℕ) : ℕ × List ℕ :=
  encS (regBound prog) (counterStep prog (decS x))

private theorem iterate_stepE (prog : List CounterInstr) (s : CounterState)
    (hs : ∀ j, regBound prog ≤ j → s.regs j = 0) (t : ℕ) :
    (stepE prog)^[t] (encS (regBound prog) s) = encS (regBound prog) (counterExecN prog t s) ∧
      ∀ j, regBound prog ≤ j → (counterExecN prog t s).regs j = 0 := by
  induction t with
  | zero => exact ⟨rfl, hs⟩
  | succ t ih =>
    have e : counterExecN prog (t + 1) s = counterStep prog (counterExecN prog t s) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply', ih.1, stepE, decS_encS ih.2, e]
    exact ⟨rfl, fun j hj ↦ counterStep_regs_eq_zero hj (ih.2 j hj)⟩

/-- The output, if any, of a code. -/
private def outE (prog : List CounterInstr) (x : ℕ × List ℕ) : Option ℕ :=
  if prog.length ≤ x.1 then some (x.2.getD 0 0) else none

private theorem counterEval_eq (prog : List CounterInstr) (n : ℕ) :
    counterEval prog [n] = Nat.rfindOpt fun t ↦
      outE prog ((stepE prog)^[t] (encS (regBound prog) (counterInit [n]))) := by
  have hinit : ∀ j, regBound prog ≤ j → (counterInit [n]).regs j = 0 := fun j hj ↦ by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp only [regBound] at hj; omega⟩
    simp [counterInit]
  unfold counterEval
  congr 1
  funext t
  rw [(iterate_stepE prog _ hinit t).1]
  simp [outE, encS, regBound]

/-- One instruction step, given the fetched instruction. -/
private def stepWith (o : Option CounterInstr) (s : CounterState) : CounterState :=
  match o with
  | none => s
  | some (.inc r) => { pc := s.pc + 1, regs := Function.update s.regs r (s.regs r + 1) }
  | some (.dec r) => { pc := s.pc + 1, regs := Function.update s.regs r (s.regs r - 1) }
  | some (.jz r q) => { pc := if s.regs r = 0 then q else s.pc + 1, regs := s.regs }

/-- The program counter, capped at the length of the program. -/
private def idx (prog : List CounterInstr) (pc : ℕ) : Fin (prog.length + 1) :=
  ⟨min pc prog.length, by omega⟩

private theorem stepE_eq (prog : List CounterInstr) (x : ℕ × List ℕ) :
    stepE prog x = encS (regBound prog) (stepWith prog[(idx prog x.1 : ℕ)]? (decS x)) := by
  have h : prog[(idx prog x.1 : ℕ)]? = prog[x.1]? := by
    by_cases hx : x.1 < prog.length
    · simp [idx, Nat.min_eq_left hx.le]
    · rw [List.getElem?_eq_none (by simp [idx]; omega), List.getElem?_eq_none (by omega)]
  rw [h]
  rfl

private theorem primrec_stepE (prog : List CounterInstr) : Primrec (stepE prog) := by
  have hget : Primrec₂ fun (x : ℕ × List ℕ) (j : ℕ) ↦ x.2.getD j 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hreg (r : ℕ) : Primrec fun x : ℕ × List ℕ ↦ x.2.getD r 0 :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const r)
  have hmap {h : ℕ × List ℕ → ℕ → ℕ} (hh : Primrec₂ h) :
      Primrec fun x : ℕ × List ℕ ↦ (List.range (regBound prog)).map (h x) :=
    Primrec.list_map (Primrec.const _) hh
  have hupd (r : ℕ) {v : ℕ × List ℕ → ℕ} (hv : Primrec v) :
      Primrec₂ fun (x : ℕ × List ℕ) (j : ℕ) ↦ if j = r then v x else x.2.getD j 0 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const r)) (hv.comp Primrec.fst) hget
  have hG : ∀ i : Fin (prog.length + 1), Primrec fun x : ℕ × List ℕ ↦
      encS (regBound prog) (stepWith prog[(i : ℕ)]? (decS x)) := by
    intro i
    rcases prog[(i : ℕ)]? with _ | (r | r | ⟨r, q⟩)
    · exact (Primrec.fst.pair (hmap hget)).of_eq fun x ↦ rfl
    · refine ((Primrec.succ.comp Primrec.fst).pair
        (hmap (hupd r (Primrec.succ.comp (hreg r))))).of_eq fun x ↦ ?_
      simp [stepWith, encS, decS, Function.update_apply]
    · refine ((Primrec.succ.comp Primrec.fst).pair
        (hmap (hupd r (Primrec.pred.comp (hreg r))))).of_eq fun x ↦ ?_
      simp [stepWith, encS, decS, Function.update_apply]
    · refine ((Primrec.ite (Primrec.eq.comp (hreg r) (Primrec.const 0)) (Primrec.const q)
        (Primrec.succ.comp Primrec.fst)).pair (hmap hget)).of_eq fun x ↦ ?_
      simp [stepWith, encS, decS]
  have hidx : Primrec (idx prog) :=
    MetaMathlibExt.TM2Recursive.primrec_of_eventually_const prog.length fun c hc ↦
      Fin.ext (by simp [idx]; omega)
  exact ((MetaMathlibExt.TM2Recursive.primrec₂_of_finite_left hG).comp
    (hidx.comp Primrec.fst) Primrec.id).of_eq fun x ↦ (stepE_eq prog x).symm

private theorem computablePred_of_counterDecidable {P : ℕ → Prop} (h : CounterDecidable P) :
    ComputablePred P := by
  obtain ⟨prog, hprog⟩ := h
  have hinit : Primrec fun n ↦ encS (regBound prog) (counterInit [n]) :=
    (Primrec.const 0).pair (Primrec.list_map (Primrec.const _)
      ((Primrec.list_getD 0).comp
        (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) Primrec.snd))
  have hrun : Primrec₂ fun n t ↦ (stepE prog)^[t] (encS (regBound prog) (counterInit [n])) :=
    Primrec.nat_iterate Primrec.snd (hinit.comp Primrec.fst)
      ((primrec_stepE prog).comp Primrec.snd).to₂
  have hout : Primrec (outE prog) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.const _) Primrec.fst)
      (Primrec.option_some.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)))
      (Primrec.const none)
  rw [computablePred_iff_partrec_charFun]
  exact (Partrec.rfindOpt (hout.comp₂ hrun).to_comp).of_eq fun n ↦ by
    rw [← counterEval_eq, hprog]

/-- **Counter machines compute exactly the computable predicates**: a
predicate is counter-machine decidable iff it is computable. Source:
Minsky, *Computation: Finite and Infinite Machines*, 1967, §11; Soare,
*Recursively Enumerable Sets and Degrees*, Ch. I, Theorem 2.3. -/
public theorem counter_decidable_iff_computablePred :
  ∀ {P : ℕ → Prop}, Cslib.Decidability.CounterDecidable P ↔ ComputablePred P :=
  ⟨computablePred_of_counterDecidable, counterDecidable_of_computablePred⟩

end Cslib.CounterMachineEquivalenceWanted
