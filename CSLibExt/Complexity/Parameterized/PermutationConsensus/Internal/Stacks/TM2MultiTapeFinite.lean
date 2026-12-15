/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTape
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Finite-state realization of the binary TM2 interpreter -/

namespace Cslib.Complexity.TM2ToMultiTape

open _root_.Turing Function

set_option autoImplicit false

variable {k : ℕ} {Λ σ : Type}
variable (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)

/- All statement occurrences at and below the given statement. -/
def subtrees : Stmt k Λ σ → List (Stmt k Λ σ)
  | s@(.push _ _ t) | s@(.peek _ _ t) | s@(.pop _ _ t) | s@(.load _ t) => s :: subtrees t
  | s@(.branch _ t u) => s :: (subtrees t ++ subtrees u)
  | s@(.goto _) | s@(.halt) => [s]

private theorem mem_subtrees_self (s : Stmt k Λ σ) : s ∈ subtrees s := by
  cases s <;> exact List.mem_cons_self

private theorem subtrees_subset {s t : Stmt k Λ σ} (h : s ∈ subtrees t) :
    subtrees s ⊆ subtrees t := by
  intro u hu
  induction t <;> simp only [subtrees, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at h ⊢ <;> grind [subtrees]

/- The statement occurs in the code of at least one program label. -/
def Occurs (s : Stmt k Λ σ) : Prop := ∃ l, s ∈ subtrees (M l)

private theorem occurs_root (l : Λ) : Occurs M (M l) := ⟨l, mem_subtrees_self _⟩

private theorem occurs_subtree {s t : Stmt k Λ σ} (ht : Occurs M t) (hs : s ∈ subtrees t) :
    Occurs M s := by
  obtain ⟨l, hl⟩ := ht
  exact ⟨l, subtrees_subset hl hs⟩

/- A supported control is an I/O phase or a program subtree with local variables. -/
def Supported : Control k Λ σ → Prop
  | .eval s _ | .read s _ => Occurs M s
  | _ => True

/- The finite carrier of controls used by the interpreter. -/
abbrev Live := {q : Control k Λ σ // Supported M q}

private instance [Finite Λ] : Finite {s : Stmt k Λ σ // Occurs M s} := by
  let f (p : Σ l : Λ, Fin (subtrees (M l)).length) : {s // Occurs M s} :=
    ⟨(subtrees (M p.1))[p.2.val], ⟨p.1, List.getElem_mem _⟩⟩
  apply Finite.of_surjective f
  rintro ⟨s, l, hl⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hl
  exact ⟨⟨l, ⟨i, hi⟩⟩, Subtype.ext he⟩

instance [Finite Λ] [Finite σ] : Finite (Live M) := by
  let f : (Bool × Bool) ⊕ (Bool × {s : Stmt k Λ σ // Occurs M s} × σ) → Live M
    | .inl (false, false) => ⟨.scan, trivial⟩
    | .inl (false, true) => ⟨.copy, trivial⟩
    | .inl (true, false) => ⟨.flush, trivial⟩
    | .inl (true, true) => ⟨.emit, trivial⟩
    | .inr (false, s, v) => ⟨.eval s.val v, s.property⟩
    | .inr (true, s, v) => ⟨.read s.val v, s.property⟩
  apply Finite.of_surjective f
  rintro ⟨q, hq⟩
  cases q with
  | scan => exact ⟨.inl (false, false), rfl⟩
  | copy => exact ⟨.inl (false, true), rfl⟩
  | flush => exact ⟨.inl (true, false), rfl⟩
  | emit => exact ⟨.inl (true, true), rfl⟩
  | eval s v => exact ⟨.inr (false, ⟨s, hq⟩, v), rfl⟩
  | read s v => exact ⟨.inr (true, ⟨s, hq⟩, v), rfl⟩

/- Transitions from supported controls never introduce a statement outside the program. -/
theorem tr_closed {q : Control k Λ σ} (hq : Supported M q)
    (a : Option Bool) (w : Fin k → Option Bool) {r : Control k Λ σ}
    (hr : (tr M start initial iIn iOut q a w).state = some r) : Supported M r := by
  cases q with
  | scan => cases a <;> simp only [tr, jump, Option.some.injEq] at hr <;> subst r <;> trivial
  | copy =>
    cases a <;> simp only [tr, jump, Option.some.injEq] at hr <;> subst r
    · exact occurs_root M start
    · trivial
  | flush => simp only [tr, Option.some.injEq] at hr; subst r; trivial
  | emit =>
    cases hw : w iOut with
    | none =>
      simp only [tr, hw, jump] at hr
      contradiction
    | some b =>
      simp only [tr, hw, Option.some.injEq] at hr
      subst r
      trivial
  | eval s v =>
    have hsub {t : Stmt k Λ σ} (ht : t ∈ subtrees s) : Occurs M t := occurs_subtree M hq ht
    cases s with
    | push i f t =>
      simp only [tr, Option.some.injEq] at hr
      subst r
      exact hsub (by simp [subtrees, mem_subtrees_self])
    | peek i f t => simp only [tr, Option.some.injEq] at hr; subst r; exact hq
    | pop i f t => simp only [tr, Option.some.injEq] at hr; subst r; exact hq
    | load f t =>
      simp only [tr, jump, Option.some.injEq] at hr
      subst r
      exact hsub (by simp [subtrees, mem_subtrees_self])
    | branch f t u =>
      simp only [tr, jump, Option.some.injEq] at hr
      subst r
      apply hsub
      cases f v <;> simp [subtrees, mem_subtrees_self]
    | goto f => simp only [tr, jump, Option.some.injEq] at hr; subst r; exact occurs_root M (f v)
    | halt => simp only [tr, jump, Option.some.injEq] at hr; subst r; trivial
  | read s v =>
    have hsub {t : Stmt k Λ σ} (ht : t ∈ subtrees s) : Occurs M t := occurs_subtree M hq ht
    cases s <;> simp only [tr, jump, Option.some.injEq] at hr <;>
      first | contradiction | (subst r; exact hsub (by simp [subtrees, mem_subtrees_self]))

variable {N : ℕ} (e : Live M ≃ Fin N)

/- The same actions as the interpreter, with its supported controls numbered in `Fin N`. -/
def finTr (j : Fin N) (a : Option Bool) (w : Fin k → Option Bool) : Action k Bool (Fin N) :=
  let q := e.symm j
  let b := tr M start initial iIn iOut q.val a w
  ⟨b.inputTape, b.workTapes, b.output,
    b.state.pmap (fun q h => e ⟨q, h⟩)
      (fun _ h => tr_closed M start initial iIn iOut q.property a w h)⟩

/- The binary deterministic multi-tape machine compiled to an explicit finite state type. -/
def finMachine : MultiTapeTM k Bool (Fin N) :=
  MultiTapeTM.ofTr (e ⟨.scan, trivial⟩) (finTr M start initial iIn iOut e)

variable {input : List Bool}

/- Forget the finite numbering without changing the tapes or heads. -/
def forgetCfg (c : Cfg k Bool (Fin N) input) : Cfg k Bool (Control k Λ σ) input :=
  c.mapState (Option.map fun j => (e.symm j).val)

private theorem finTr_state (j : Fin N) (a : Option Bool) (w : Fin k → Option Bool) :
    (finTr M start initial iIn iOut e j a w).state.map (fun j => (e.symm j).val) =
      (tr M start initial iIn iOut (e.symm j).val a w).state := by
  unfold finTr
  dsimp only
  have key (q : Option (Control k Λ σ)) (h : ∀ r, r ∈ q → Supported M r) :
      (q.pmap (fun q h => e ⟨q, h⟩) h).map (fun j => (e.symm j).val) = q := by
    cases q <;> simp
  exact key _ _

/- Numbering the supported controls does not change any step. -/
theorem forget_step (c : Cfg k Bool (Fin N) input) :
    forgetCfg M e ((finMachine M start initial iIn iOut e).step c) =
      (machine M start initial iIn iOut).step (forgetCfg M e c) := by
  rw [finMachine, machine, Cslib.Turing.MultiTapeTM.step_ofTr,
    Cslib.Turing.MultiTapeTM.step_ofTr]
  cases h : c.state with
  | none => simp [Cslib.Turing.MultiTapeTM.stepWith, forgetCfg, h]
  | some j =>
    have hj : (forgetCfg M e c).state = some (e.symm j).val := by simp [forgetCfg, h]
    rw [Cslib.Turing.MultiTapeTM.stepWith, h, Cslib.Turing.MultiTapeTM.stepWith, hj]
    apply Cfg.ext
    · exact finTr_state M start initial iIn iOut e j c.inputSymbol c.workTapeSymbols
    · rfl
    · rfl
    · rfl
    · rfl

/- The finite-state machine runs in lockstep with the interpreter, including initialization. -/
theorem forget_run (input : List Bool) (t : ℕ) :
    let f := finMachine M start initial iIn iOut e
    let g := machine M start initial iIn iOut
    forgetCfg M e (f.runFrom (f.initCfg input) t) = g.runFrom (g.initCfg input) t := by
  induction t with
  | zero => simp [MultiTapeNTM.initCfg, finMachine, machine, forgetCfg, Cfg.mapState]
  | succ t ih =>
    simp only [MultiTapeTM.runFrom_succ]
    rw [forget_step, ih]

/- The finite machine has a corresponding prefix for every bounded TM2 run, even if the TM2
configuration is still running. The prefix ends before emitting any output. -/
theorem fin_run_prefix [Fintype Λ] (input : List Bool) {B : ℕ} {d : StackCfg k Λ σ}
    (h : MetaMathlibExt.TM2Program.RunLe M B ⟨some start, initial, loaded iIn input⟩ d) :
    ∃ t ≤ input.length + 1 + (input.length + 1) + cycleBound M * B,
      let f := finMachine M start initial iIn iOut e
      let c := f.runFrom (f.initCfg input) t
      Represents M d (forgetCfg M e c) ∧ c.output = [] := by
  let m := machine M start initial iIn iOut
  let A := input.length + 1 + (input.length + 1)
  let c₀ := m.initCfg input
  let c₁ := m.runFrom c₀ A
  obtain ⟨hr, ho⟩ := load_input M start initial iIn iOut (input := input)
  obtain ⟨t, ht, hrep, hout⟩ := run_le M start initial iIn iOut h c₁ hr
  refine ⟨A + t, Nat.add_le_add_left ht A, ?_⟩
  have hsync := forget_run M start initial iIn iOut e input (A + t)
  dsimp only at hsync
  change _ = m.runFrom c₀ (A + t) at hsync
  rw [MultiTapeTM.runFrom_add c₀ A t] at hsync
  exact ⟨hsync ▸ hrep, (congrArg Cfg.output hsync).trans (hout.trans ho)⟩

/- The additive cost of loading the input and emitting the output. -/
def ioCost (input output : List Bool) : ℕ :=
  input.length + 1 + (input.length + 1) + (2 * output.length + 2)

/- Initialization and flushing together cost two steps per input or output bit and four more. -/
theorem ioCost_eq (input output : List Bool) :
    ioCost input output = 2 * (input.length + output.length) + 4 := by
  unfold ioCost
  omega

private theorem raw_run [Fintype Λ] {input : List Bool} {B : ℕ} {d : StackCfg k Λ σ}
    (h : MetaMathlibExt.TM2Program.RunLe M B ⟨some start, initial, loaded iIn input⟩ d)
    (hd : d.l = none) :
    let m := machine M start initial iIn iOut
    let c := m.runFrom (m.initCfg input) (cycleBound M * B + ioCost input (d.stk iOut))
    c.Halted ∧ c.output = d.stk iOut := by
  let m := machine M start initial iIn iOut
  let A := input.length + 1 + (input.length + 1)
  let Z := 2 * (d.stk iOut).length + 2
  let c₀ := m.initCfg input
  let c₁ := m.runFrom c₀ A
  obtain ⟨h₁, o₁⟩ := load_input M start initial iIn iOut (input := input)
  obtain ⟨t, ht, h₂, o₂⟩ := run_le M start initial iIn iOut h c₁ h₁
  let c₂ := m.runFrom c₁ t
  have hq : c₂.state = some .flush := by
    have hs := h₂.1
    rw [hd] at hs
    exact hs
  obtain ⟨hf, ofinal⟩ := flush_output M start initial iIn iOut _ _ c₂ hq h₂.2 rfl
  have hsum : m.runFrom c₀ (A + t + Z) = m.runFrom c₂ Z := by
    rw [MultiTapeTM.runFrom_add c₀ (A + t) Z, MultiTapeTM.runFrom_add c₀ A t]
  have hhalt : (m.runFrom c₀ (A + t + Z)).Halted := hsum ▸ hf
  have hbound : A + t + Z ≤ cycleBound M * B + ioCost input (d.stk iOut) := by
    unfold ioCost
    dsimp only [A, Z]
    omega
  change (m.runFrom c₀ _).Halted ∧ (m.runFrom c₀ _).output = _
  rw [MultiTapeTM.runFrom_eq_of_halt m c₀ hbound hhalt, hsum]
  refine ⟨hf, ofinal.trans ?_⟩
  rw [show c₂.output = [] from o₂.trans o₁, List.nil_append]

/- A single finite-state machine simulates every bounded terminating run of the given binary
TM2 program. The coefficient is independent of the input, output, and time budget. -/
theorem exists_finMachine [Finite Λ] [Finite σ] :
    ∃ (N C : ℕ) (tm : MultiTapeTM k Bool (Fin N)),
      ∀ (input : List Bool) (B : ℕ) (d : StackCfg k Λ σ),
        MetaMathlibExt.TM2Program.RunLe M B ⟨some start, initial, loaded iIn input⟩ d →
        d.l = none →
        tm.RunsInTime input (C * B + ioCost input (d.stk iOut)) ∧
          tm.Computes input (d.stk iOut) := by
  let _ := Fintype.ofFinite Λ
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Live M)
  let tm := finMachine M start initial iIn iOut e
  refine ⟨N, cycleBound M, tm, fun input B d h hd => ?_⟩
  let t := cycleBound M * B + ioCost input (d.stk iOut)
  have hr := forget_run M start initial iIn iOut e input t
  have ⟨hh, ho⟩ := raw_run M start initial iIn iOut h hd
  have hhalt : (tm.runFrom (tm.initCfg input) t).Halted := by
    have hs := congrArg Cfg.state hr
    rw [hh] at hs
    exact Option.map_eq_none_iff.mp hs
  have hout : (tm.runFrom (tm.initCfg input) t).output = d.stk iOut :=
    (congrArg Cfg.output hr).trans ho
  exact ⟨MultiTapeTM.runsInTime_of_halted hhalt, ⟨t, hhalt, hout⟩⟩

end Cslib.Complexity.TM2ToMultiTape
