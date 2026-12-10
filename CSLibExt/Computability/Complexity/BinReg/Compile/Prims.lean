/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Compile.Bits
public import MathlibExt.Computability.TuringMachine.BitOps

/-!
# Bit-stack primitives for the binary register compiler

Statements of `TM2` machines whose stacks all hold bits and whose state is one bit, each with a
run lemma:

* `move2 a b c`: pop all of `a`, pushing each bit onto both `b` and `c`;
* `drain a`: pop all of `a`;
* `scanS a o`: pop `a` until a `true` is found, and push onto `o` whether one was found;
* `readAB A B act`: pop the next bit of `A` and of `B` (`none` for an empty stack) and continue
  with `act`; with `act := trAct …` this is one step of a transducer, and `trLoop_run` runs the
  transducer to the end.

Moving a stack onto another (`TM2Program.moveB`, reversing it) is reused from
`MathlibExt.Computability.TuringMachine.BitOps`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/-- **Bit alphabets.** Every stack holds bits. -/
abbrev BΓ (K : Type) : K → Type := fun _ => Bool

variable {K : Type} [DecidableEq K] {Λ : Type}

/-! ### Copying a stack onto two stacks -/

/-- **Moving one stack onto two.** Pop the top bit of `a`, push it onto `b` and onto `c`, and go
to `self`; when `a` is empty, go to `next`. -/
def move2 (a b c : K) (self next : Λ) : TM2.Stmt (BΓ K) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .branch id
      (.push b (fun _ => true) <| .push c (fun _ => true) <| .goto fun _ => self)
      (.push b (fun _ => false) <| .push c (fun _ => false) <| .goto fun _ => self))
    (.goto fun _ => next)

/-- **Running `move2`.** From `self` with `a` holding `p`, the machine reaches `next` in `|p| + 1`
steps with `a` empty and `p` reversed on top of `b` and of `c`, every other stack unchanged. -/
theorem move2_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {a b c : K} {self next : Λ}
    (hM : M self = move2 a b c self next) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (p : List Bool) (v : Bool) (S : ∀ k, List (BΓ K k)), S a = p →
      ∃ v' S', Run M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧ S' a = [] ∧
        S' b = p.reverse ++ S b ∧ S' c = p.reverse ++ S c ∧
        ∀ k, k ≠ a → k ≠ b → k ≠ c → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro v S hS
      refine ⟨false, S, Run.single ?_, hS, by simp, by simp, fun _ _ _ _ => rfl⟩
      simp [hM, move2, hS]
  | cons x p ih =>
      intro v S hS
      set S₁ := update (update (update S a p) b (x :: S b)) c (x :: S c) with hS₁
      obtain ⟨v', S', hr, h1, h2, h3, h4⟩ := ih x S₁ (by simp [hS₁, update_of_ne hab,
        update_of_ne hac])
      refine ⟨v', S', Run.head ?_ hr, h1, ?_, ?_, fun k k1 k2 k3 => ?_⟩
      · cases x <;> simp [TM2.step, hM, move2, hS, hS₁, update_of_ne hab.symm,
          update_of_ne hac.symm, update_of_ne hbc.symm]
      · rw [h2, hS₁, update_of_ne hbc, update_self]; simp
      · rw [h3, hS₁, update_self]; simp
      · rw [h4 k k1 k2 k3, hS₁, update_of_ne k3, update_of_ne k2, update_of_ne k1]

/-! ### Draining a stack -/

/-- **Draining a stack.** Pop `a` and go to `self`; when `a` is empty, go to `next`. -/
def drain (a : K) (self next : Λ) : TM2.Stmt (BΓ K) Λ Bool :=
  .pop a (fun _ o => o.isSome) <| .branch id (.goto fun _ => self) (.goto fun _ => next)

/-- **Running `drain`.** From `self` with `a` holding `p`, the machine reaches `next` in `|p| + 1`
steps with `a` empty, every other stack unchanged. -/
theorem drain_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {a : K} {self next : Λ}
    (hM : M self = drain a self next) :
    ∀ (p : List Bool) (v : Bool) (S : ∀ k, List (BΓ K k)), S a = p →
      ∃ v' S', Run M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧ S' a = [] ∧
        ∀ k, k ≠ a → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro v S hS
      refine ⟨false, S, Run.single ?_, hS, fun _ _ => rfl⟩
      have hu : update S a [] = S := by rw [← hS, update_eq_self]
      simp [hM, drain, hS, hu]
  | cons x p ih =>
      intro v S hS
      obtain ⟨v', S', hr, h1, h2⟩ := ih true (update S a p) (by simp)
      refine ⟨v', S', Run.head ?_ hr, h1, fun k hk => ?_⟩
      · simp [TM2.step, hM, drain, hS]
      · rw [h2 k hk, update_of_ne hk]

/-! ### Scanning a stack for a set bit -/

/-- **Scanning for a set bit.** Pop `a`: on `true` push `true` onto `o` and go to `next`, on
`false` go to `self`; when `a` is empty, push `false` onto `o` and go to `next`. -/
def scanS (a o : K) (self next : Λ) : TM2.Stmt (BΓ K) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .branch id
      (.push o (fun _ => true) <| .goto fun _ => next)
      (.goto fun _ => self))
    (.push o (fun _ => false) <| .goto fun _ => next)

/-- **Running `scanS`.** From `self` with `a` holding `p`, the machine reaches `next` within `|p| +
1` steps with whether `p` contains `true` pushed onto `o`, every stack other than `a` and `o`
unchanged. -/
theorem scanS_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {a o : K} {self next : Λ}
    (hM : M self = scanS a o self next) (hao : a ≠ o) :
    ∀ (p : List Bool) (v : Bool) (S : ∀ k, List (BΓ K k)), S a = p →
      ∃ v' S', RunLe M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
        S' o = decide (true ∈ p) :: S o ∧ ∀ k, k ≠ a → k ≠ o → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro v S hS
      refine ⟨false, update S o (false :: S o), (Run.single ?_).le le_rfl, by simp,
        fun k _ hk => by rw [update_of_ne hk]⟩
      simp [hM, scanS, hS]
  | cons x p ih =>
      intro v S hS
      cases x with
      | true =>
          refine ⟨true, update (update S a p) o (true :: S o), (Run.single ?_).le (by simp),
            by simp, fun k k1 k2 => by rw [update_of_ne k2, update_of_ne k1]⟩
          simp [hM, scanS, hS, update_of_ne hao.symm]
      | false =>
          obtain ⟨v', S', hr, h1, h2⟩ := ih false (update S a p) (by simp)
          refine ⟨v', S', (Run.single ?_).le le_rfl |>.trans hr |>.mono (by simp; omega),
            ?_, fun k k1 k2 => ?_⟩
          · simp [hM, scanS, hS]
          · rw [h1, update_of_ne hao.symm]; simp
          · rw [h2 k k1 k2, update_of_ne k1]

/-! ### Transducers -/

/-- **Reading the next bit of `B`.** Pop `B` (or read `none` when it is empty) and continue with
`act x y`, where `x` was read from `A` before. -/
def readB (B : K) (act : Option Bool → Option Bool → TM2.Stmt (BΓ K) Λ Bool) (x : Option Bool) :
    TM2.Stmt (BΓ K) Λ Bool :=
  .peek B (fun _ o => o.isSome) <| .branch id
    (.pop B (fun _ o => o.getD false) <| .branch id (act x (some true)) (act x (some false)))
    (act x none)

/-- **Reading the next bits of `A` and `B`.** Pop `A` and `B` (reading `none` for an empty stack)
and continue with `act x y` on the two bits read. -/
def readAB (A B : K) (act : Option Bool → Option Bool → TM2.Stmt (BΓ K) Λ Bool) :
    TM2.Stmt (BΓ K) Λ Bool :=
  .peek A (fun _ o => o.isSome) <| .branch id
    (.pop A (fun _ o => o.getD false) <| .branch id
      (readB B act (some true)) (readB B act (some false)))
    (readB B act none)

/-- **One read of `A` and `B`.** Executing `readAB` pops one bit of each of `A` and `B` (none from
an empty stack) and continues with `act` on the bits read. -/
theorem stepAux_readAB {A B : K} (hAB : A ≠ B)
    (act : Option Bool → Option Bool → TM2.Stmt (BΓ K) Λ Bool) (v : Bool)
    (S : ∀ k, List (BΓ K k)) : ∃ v',
    TM2.stepAux (readAB A B act) v S =
      TM2.stepAux (act (S A).head? (S B).head?) v'
        (update (update S A (S A).tail) B (S B).tail) := by
  rcases hA : S A with _ | ⟨x, a⟩ <;> rcases hB : S B with _ | ⟨y, b⟩
  · refine ⟨false, ?_⟩
    have eA : update S A [] = S := by rw [← hA, update_eq_self]
    have eB : update S B [] = S := by rw [← hB, update_eq_self]
    simp [readAB, readB, hA, hB, eA, eB]
  · refine ⟨y, ?_⟩
    have eA : update S A [] = S := by rw [← hA, update_eq_self]
    cases y <;> simp [readAB, readB, hA, hB, eA]
  · refine ⟨false, ?_⟩
    have eB : update (update S A a) B [] = update S A a := by
      have h := update_eq_self B (update S A a)
      rwa [update_of_ne hAB.symm, hB] at h
    cases x <;> simp [readAB, readB, hA, update_of_ne hAB.symm, hB, eB]
  · refine ⟨y, ?_⟩
    cases x <;> cases y <;> simp [readAB, readB, hA, update_of_ne hAB.symm, hB]

/-- **One transducer step as a statement.** On reading `x` from `A` and `y` from `B` in state
`q`: if both are `none`, write the last output bits of the transducer onto `T` and go to
`fin r` for its final Boolean `r`; otherwise write the step's output bits onto `T` and go to
`next q'` for the next state `q'`. -/
def trAct (op : Op) (q : Q) (T : K) (fin : Bool → Λ) (next : Q → Λ) (x y : Option Bool) :
    TM2.Stmt (BΓ K) Λ Bool :=
  match x, y with
  | none, none => pushList T (Compile.fin op q).1 (.goto fun _ => fin (Compile.fin op q).2)
  | x, y => pushList T (step op q x y).1 (.goto fun _ => next (step op q x y).2)

/-- **The last transducer step.** With both operands exhausted, the step writes the last output bits
onto `T` and goes to `fin` of the final Boolean. -/
theorem stepAux_trAct_nn (op : Op) (q : Q) (T : K) (fin : Bool → Λ) (next : Q → Λ) (v : Bool)
    (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (trAct op q T fin next none none) v S =
      ⟨some (fin (Compile.fin op q).2), v, update S T ((Compile.fin op q).1.reverse ++ S T)⟩ := by
  simp only [trAct, stepAux_pushList]; rfl

/-- **An inner transducer step.** With a bit read from some operand, the step writes its output bits
onto `T` and goes to the next state. -/
theorem stepAux_trAct {op : Op} {q : Q} {T : K} {fin : Bool → Λ} {next : Q → Λ}
    {x y : Option Bool} (hxy : x.isSome ∨ y.isSome) (v : Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (trAct op q T fin next x y) v S =
      ⟨some (next (step op q x y).2), v, update S T ((step op q x y).1.reverse ++ S T)⟩ := by
  rcases x with _ | x <;> rcases y with _ | y
  · simp at hxy
  all_goals simp only [trAct, stepAux_pushList]; rfl

/-- **No positions to read.** Only two empty operands zip to nothing. -/
theorem zipO_eq_nil {a b : List Bool} (h : zipO a b = []) : a = [] ∧ b = [] := by
  cases a <;> cases b <;> simp_all [zipO]

/-- **The first position read.** If the zipped operands start with `(x, y)`, the operands start with
`x` and `y` (an absent bit marking an exhausted operand). -/
theorem zipO_eq_cons {a b : List Bool} {x y : Option Bool} {r : List (Option Bool × Option Bool)}
    (h : zipO a b = (x, y) :: r) :
    ∃ a' b', a = x.toList ++ a' ∧ b = y.toList ++ b' ∧ zipO a' b' = r ∧ (x.isSome ∨ y.isSome) ∧
      (x = none → a' = []) ∧ (y = none → b' = []) := by
  cases a <;> cases b <;> simp only [zipO, List.cons.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact ⟨[], _, by simp [← h.1.1], by simp [← h.1.2], h.2, by simp [← h.1.2],
      fun _ => rfl, by simp [← h.1.2]⟩
  · exact ⟨_, [], by simp [← h.1.1], by simp [← h.1.2], h.2, by simp [← h.1.1],
      by simp [← h.1.1], fun _ => rfl⟩
  · exact ⟨_, _, by simp [← h.1.1], by simp [← h.1.2], h.2, by simp [← h.1.1],
      by simp [← h.1.1], by simp [← h.1.2]⟩

/-- **Running a transducer.** A machine that runs at each `lab q` the transducer step of `op` in
state `q` (reading `A` and `B`, writing `T`) goes, from `lab q` with `A` holding `a` and `B`
holding `b`, in `max |a| |b| + 1` steps to `fin r`, where `r` is the final Boolean of the
transducer, with `A` and `B` empty, the output bits reversed on top of `T` and every other stack
unchanged. -/
theorem trLoop_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {A B T : K} (hAB : A ≠ B) (hAT : A ≠ T)
    (hBT : B ≠ T) {op : Op} {lab : Q → Λ} {fin : Bool → Λ}
    (hM : ∀ q, M (lab q) = readAB A B (trAct op q T fin lab)) :
    ∀ (zs : List (Option Bool × Option Bool)) (a b : List Bool) (q : Q) (v : Bool)
      (S : ∀ k, List (BΓ K k)), zipO a b = zs → S A = a → S B = b →
      ∃ v' S', Run M (zs.length + 1) ⟨some (lab q), v, S⟩
        ⟨some (fin (trun op q zs).2), v', S'⟩ ∧ S' A = [] ∧ S' B = [] ∧
        S' T = (trun op q zs).1.reverse ++ S T ∧
        ∀ k, k ≠ A → k ≠ B → k ≠ T → S' k = S k := by
  intro zs
  induction zs with
  | nil =>
      intro a b q v S hz hA hB
      obtain ⟨rfl, rfl⟩ := zipO_eq_nil hz
      obtain ⟨v', hv⟩ := stepAux_readAB hAB (trAct op q T fin lab) v S
      refine ⟨v', _, Run.single (by rw [hM, hv, hA, hB]; exact stepAux_trAct_nn ..), ?_, ?_, ?_,
        fun k k1 k2 k3 => ?_⟩
      · simp [hAB, hAT]
      · simp [hBT]
      · simp [hAT.symm, hBT.symm]
      · simp [update_of_ne k1, update_of_ne k2, update_of_ne k3]
  | cons z r ih =>
      intro a₀ b₀ q v S hz hA hB
      obtain ⟨x, y⟩ := z
      obtain ⟨a, b, rfl, rfl, hr, hxy, hxa, hyb⟩ := zipO_eq_cons hz
      obtain ⟨v₀, hv⟩ := stepAux_readAB hAB (trAct op q T fin lab) v S
      have hhA : (S A).head? = x := by
        rw [hA]; rcases x with _ | x
        · simp [hxa rfl]
        · simp
      have hhB : (S B).head? = y := by
        rw [hB]; rcases y with _ | y
        · simp [hyb rfl]
        · simp
      have htA : (S A).tail = a := by
        rw [hA]; rcases x with _ | x
        · simp [hxa rfl]
        · simp
      have htB : (S B).tail = b := by
        rw [hB]; rcases y with _ | y
        · simp [hyb rfl]
        · simp
      set S₁ := update (update (update S A a) B b) T ((step op q x y).1.reverse ++ S T) with hS₁
      have e1 : (update (update S A a) B b) T = S T := by
        rw [update_of_ne hBT.symm, update_of_ne hAT.symm]
      have hstep : TM2.step M ⟨some (lab q), v, S⟩ =
          some ⟨some (lab (step op q x y).2), v₀, S₁⟩ := by
        simp only [TM2.step, hM, hv, hhA, hhB, stepAux_trAct hxy, htA, htB, e1, hS₁]
      obtain ⟨v', S', hrun, h1, h2, h3, h4⟩ := ih a b (step op q x y).2 v₀ S₁ hr
        (by simp [hS₁, update_of_ne hAT, update_of_ne hAB]) (by simp [hS₁, update_of_ne hBT])
      refine ⟨v', S', (Run.head hstep hrun).of_eq (by simp), h1, h2, ?_, fun k k1 k2 k3 => ?_⟩
      · rw [h3, trun_cons, hS₁, update_self]; simp
      · rw [h4 k k1 k2 k3, hS₁, update_of_ne k3, update_of_ne k2, update_of_ne k1]

end Cslib.Complexity.BinReg.Compile
