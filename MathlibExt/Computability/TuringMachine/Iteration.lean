/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Comp.lean` (`JoshuaTan42/millennium-cook-levin`, commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`), through its port in this repository,
`MathlibExt/Computability/TuringMachine/Composition.lean`:
Copyright 2026 Joshua Tan.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.
Adapted portions: the layout of the machine's stacks, labels and states; `lift`, `prog`, `iterTM`,
`mkStk` and its update lemmas, `lab`, `stepAux_lift`, `emb` and `step_emb`; the one-step lemmas
of the control loops and the loops `cnt_loop`, `rst_loop` and `cp_loop`; and
`initList_stk_self`, `update_initList_stk`, `initList_iterTM` and `haltList_iterTM`. They adapt
`CK`, `CΓ`, `CΛ`, `Cσ`, `lift₁`, `prog`, `compTM`, `mkStk` and its update lemmas, `lab₁`,
`stepAux_lift₁`, `emb₁`, `step_emb₁`, the copy-loop step lemmas, `copy₁`, `copy₂`,
`haltList_stk_self`, `update_haltList_stk`, `initList_compTM` and `haltList_compTM`. Further,
`inp`, `out`, `out_map_glue`, `start` and `fin`, the way `run_loop` and `iter_run` join each run
of `M` to the copy loops and count its steps, and the assembly of `iterComputable` follow
`compOutputs` and `compComputable`. The induction over the counter in `run_loop`, `lenPoly`,
`iterTime` and `length_iterate_le` are new.
-/

module

public import MathlibExt.Computability.TuringMachine.Composition

/-!
# Bounded iteration of polynomial-time multi-stack machines

A machine `M` computing `f : β → β` in polynomial time, with the same encoding of `β` on its
input and output stacks, is run repeatedly by one machine: on input `b`, the iterated machine
computes `f^[n + 1] b`, where `n` is the length of the encoding of `b`. When each application of
`f` lengthens the encoding by at most a constant, every intermediate value has polynomial length,
so the iterated machine runs in polynomial time.

The iterated machine has the stacks of `M`, a scratch stack and a counter. It first pops its input
onto the scratch stack and, symbol by symbol, onto the counter, then pops the scratch stack back
onto the input stack (the two reversals cancel). It then runs `M`. Each time `M` halts it pops the
counter: when the counter is empty it halts, and otherwise it pops `M`'s output onto the scratch
stack and from there onto `M`'s input stack, as `TM2Composition` does between two machines, and
runs `M` again.

## Main declarations

* `MetaMathlibExt.TM2Iteration.iterComputable`: the iterated machine with its time bound.
* `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`: if `f` is polynomial-time and lengthens
  encodings by at most a constant, then `b ↦ f^[n + 1] b` is polynomial-time, where `n` is the
  length of the encoding of `b`.
-/

@[expose] public section

namespace MetaMathlibExt.TM2Iteration

open Turing StateTransition Function TM2Composition

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : FinTM2)

-- The stacks of the iterated machine: those of `M`, a scratch stack (`inr false`) and a counter
-- (`inr true`).
abbrev IK := M.K ⊕ Bool

-- The stack alphabets of the iterated machine: the scratch stack and the counter hold symbols of
-- `M`'s input alphabet, `TM2Composition.X M`.
@[reducible] def IΓ : IK M → Type
  | .inl k => M.Γ k
  | .inr _ => X M

-- The labels of the iterated machine: those of `M`, and the labels of its control loops. In the
-- three copy loops `none` labels the step that pops and `some x` the step that pushes `x`.
abbrev IΛ := M.Λ ⊕ (Option (X M) ⊕ Option (X M) ⊕ Option (X M) ⊕ Unit)

-- The states of the iterated machine: a state of `M` and a held symbol.
abbrev Iσ := M.σ × Option (X M)

-- Pop the input onto the scratch stack and the counter.
abbrev cnt : IΛ M := .inr (.inl none)
-- Push a symbol of the input on the scratch stack and on the counter.
abbrev cntP (x : X M) : IΛ M := .inr (.inl (some x))
-- Pop the scratch stack onto the input stack.
abbrev rst : IΛ M := .inr (.inr (.inl none))
-- Push a symbol of the scratch stack on the input stack.
abbrev rstP (x : X M) : IΛ M := .inr (.inr (.inl (some x)))
-- Pop the output stack onto the scratch stack.
abbrev cp : IΛ M := .inr (.inr (.inr (.inl none)))
-- Push a symbol of the output on the scratch stack.
abbrev cpP (x : X M) : IΛ M := .inr (.inr (.inr (.inl (some x))))
-- Pop the counter, after a run of `M`.
abbrev head : IΛ M := .inr (.inr (.inr (.inr ())))

-- The scratch stack.
abbrev scr : IK M := .inr false
-- The counter.
abbrev ctr : IK M := .inr true

-- A statement of `M`, acting on `M`'s stacks and on the first state component; halting becomes
-- a jump to the label that pops the counter.
def lift : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift q)
  | .load a q => .load (fun s => (a s.1, s.2)) (lift q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift q₁) (lift q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => head M)

variable (φ : M.Γ M.k₁ → X M)

-- The program of the iterated machine, with `φ` translating output symbols into input symbols.
def prog : IΛ M → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .inl l => lift M (M.m l)
  | .inr (.inl none) =>
      .pop (.inl M.k₀) (fun s o => (s.1, o))
        (.goto fun s => match s.2 with
          | some x => cntP M x
          | none => rst M)
  | .inr (.inl (some x)) =>
      .push (scr M) (fun _ => x) (.push (ctr M) (fun _ => x) (.goto fun _ => cnt M))
  | .inr (.inr (.inl none)) =>
      .pop (scr M) (fun s o => (s.1, o))
        (.goto fun s => match s.2 with
          | some x => rstP M x
          | none => .inl M.main)
  | .inr (.inr (.inl (some x))) =>
      .push (.inl M.k₀) (fun _ => x) (.goto fun _ => rst M)
  | .inr (.inr (.inr (.inl none))) =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map φ))
        (.goto fun s => match s.2 with
          | some x => cpP M x
          | none => rst M)
  | .inr (.inr (.inr (.inl (some x)))) =>
      .push (scr M) (fun _ => x) (.goto fun _ => cp M)
  | .inr (.inr (.inr (.inr ()))) =>
      .pop (ctr M) (fun s o => (s.1, o))
        (.branch (fun s => s.2.isSome) (.goto fun _ => cp M) .halt)

-- The iterated machine.
noncomputable def iterTM : FinTM2 where
  K := IK M
  k₀ := .inl M.k₀
  k₁ := .inl M.k₁
  Γ := IΓ M
  Λ := IΛ M
  main := cnt M
  σ := Iσ M
  initialState := (M.initialState, none)
  Γk₀Fin := M.Γk₀Fin
  m := prog M φ

/-! ### Stacks of the iterated machine -/

-- Stack contents of the iterated machine: `S` on `M`'s stacks, `t` on the scratch stack and `c`
-- on the counter.
def mkStk (S : ∀ k, List (M.Γ k)) (t c : List (X M)) : ∀ k : IK M, List (IΓ M k)
  | .inl k => S k
  | .inr false => t
  | .inr true => c

variable {M}

theorem update_mkStk_inl (S : ∀ k, List (M.Γ k)) (t c : List (X M)) (k : M.K)
    (x : List (M.Γ k)) :
    update (mkStk M S t c) (.inl k) x = mkStk M (update S k x) t c := by
  funext k'
  rcases k' with k' | _ | _
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_scr (S : ∀ k, List (M.Γ k)) (t c : List (X M)) (x : List (X M)) :
    update (mkStk M S t c) (scr M) x = mkStk M S x c := by
  funext k'
  rcases k' with k' | _ | _
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_ctr (S : ∀ k, List (M.Γ k)) (t c : List (X M)) (x : List (X M)) :
    update (mkStk M S t c) (ctr M) x = mkStk M S t x := by
  funext k'
  rcases k' with k' | _ | _
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]

/-! ### Simulating `M` -/

-- The label of the iterated machine for a label of `M`; halting is sent to the label that pops
-- the counter.
def lab : Option M.Λ → IΛ M
  | some l => .inl l
  | none => head M

theorem stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k))
    (o : Option (X M)) (t c : List (X M)) :
    TM2.stepAux (lift M q) (v, o) (mkStk M S t c) =
      ⟨some (lab (TM2.stepAux q v S).l), ((TM2.stepAux q v S).var, o),
        mkStk M (TM2.stepAux q v S).stk t c⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [lift, TM2.stepAux]
      rw [show mkStk M S t c (.inl k) = S k from rfl, update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [lift, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift, TM2.stepAux]
      rw [show mkStk M S t c (.inl k) = S k from rfl, update_mkStk_inl, ih]
  | load a q ih =>
      simp only [lift, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift, TM2.stepAux, lab]
  | halt => simp [lift, TM2.stepAux, lab]

-- A configuration of `M`, inside the iterated machine with counter `c` and an empty scratch
-- stack.
def emb (c : List (X M)) (cfg : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (IΓ M) (IΛ M) (Iσ M) :=
  ⟨some (lab cfg.l), (cfg.var, none), mkStk M cfg.stk [] c⟩

theorem step_emb (c : List (X M)) {cfg cfg' : TM2.Cfg M.Γ M.Λ M.σ}
    (h : TM2.step M.m cfg = some cfg') :
    TM2.step (prog M φ) (emb c cfg) = some (emb c cfg') := by
  rcases cfg with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb, lab, TM2.step, prog]
    rw [stepAux_lift]
    rfl

/-! ### The control loops -/

section loops

variable (v : M.σ) (o : Option (X M)) (S : ∀ k, List (M.Γ k)) (t c : List (X M))

theorem step_cnt_cons (y : X M) (ys : List (X M)) (hy : S M.k₀ = y :: ys) :
    TM2.step (prog M φ) ⟨some (cnt M), (v, o), mkStk M S t c⟩ =
      some ⟨some (cntP M y), (v, some y), mkStk M (update S M.k₀ ys) t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_cnt_nil (hy : S M.k₀ = []) :
    TM2.step (prog M φ) ⟨some (cnt M), (v, o), mkStk M S t c⟩ =
      some ⟨some (rst M), (v, none), mkStk M (update S M.k₀ []) t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_cntP (x : X M) (s : Iσ M) :
    TM2.step (prog M φ) ⟨some (cntP M x), s, mkStk M S t c⟩ =
      some ⟨some (cnt M), s, mkStk M S (x :: t) (x :: c)⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_scr, update_mkStk_ctr]

theorem step_rst_cons (x : X M) :
    TM2.step (prog M φ) ⟨some (rst M), (v, o), mkStk M S (x :: t) c⟩ =
      some ⟨some (rstP M x), (v, some x), mkStk M S t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_scr]

theorem step_rst_nil :
    TM2.step (prog M φ) ⟨some (rst M), (v, o), mkStk M S [] c⟩ =
      some ⟨some (.inl M.main), (v, none), mkStk M S [] c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_scr]

theorem step_rstP (x : X M) (s : Iσ M) :
    TM2.step (prog M φ) ⟨some (rstP M x), s, mkStk M S t c⟩ =
      some ⟨some (rst M), s, mkStk M (update S M.k₀ (x :: S M.k₀)) t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_inl]

theorem step_cp_cons (y : M.Γ M.k₁) (ys : List (M.Γ M.k₁)) (hy : S M.k₁ = y :: ys) :
    TM2.step (prog M φ) ⟨some (cp M), (v, o), mkStk M S t c⟩ =
      some ⟨some (cpP M (φ y)), (v, some (φ y)), mkStk M (update S M.k₁ ys) t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_cp_nil (hy : S M.k₁ = []) :
    TM2.step (prog M φ) ⟨some (cp M), (v, o), mkStk M S t c⟩ =
      some ⟨some (rst M), (v, none), mkStk M (update S M.k₁ []) t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_cpP (x : X M) (s : Iσ M) :
    TM2.step (prog M φ) ⟨some (cpP M x), s, mkStk M S t c⟩ =
      some ⟨some (cp M), s, mkStk M S (x :: t) c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_scr]

theorem step_head_cons (x : X M) :
    TM2.step (prog M φ) ⟨some (head M), (v, o), mkStk M S t (x :: c)⟩ =
      some ⟨some (cp M), (v, some x), mkStk M S t c⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_ctr]

theorem step_head_nil :
    TM2.step (prog M φ) ⟨some (head M), (v, o), mkStk M S t []⟩ =
      some ⟨none, (v, none), mkStk M S t []⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_ctr]

end loops

-- Popping the input onto the scratch stack and the counter.
theorem cnt_loop (ys : List (X M)) (v : M.σ) (o : Option (X M)) (S : ∀ k, List (M.Γ k))
    (t c : List (X M)) (hy : S M.k₀ = ys) :
    (flip bind (TM2.step (prog M φ)))^[2 * ys.length + 1]
        (some ⟨some (cnt M), (v, o), mkStk M S t c⟩) =
      some ⟨some (rst M), (v, none), mkStk M (update S M.k₀ []) (ys.reverse ++ t)
        (ys.reverse ++ c)⟩ := by
  induction ys generalizing o S t c with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_cnt_nil φ v o S t c hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_cnt_cons φ v o S t c y ys hy), iter_step (step_cntP φ _ _ _ _ _),
        ih _ _ _ _ (update_self _ _ _)]
      simp [update_idem]

-- Popping the scratch stack onto the input stack.
theorem rst_loop (t : List (X M)) (v : M.σ) (o : Option (X M)) (S : ∀ k, List (M.Γ k))
    (c : List (X M)) :
    (flip bind (TM2.step (prog M φ)))^[2 * t.length + 1]
        (some ⟨some (rst M), (v, o), mkStk M S t c⟩) =
      some ⟨some (.inl M.main), (v, none),
        mkStk M (update S M.k₀ (t.reverse ++ S M.k₀)) [] c⟩ := by
  induction t generalizing o S with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_rst_nil φ v o S c)]
      simp
  | cons x t ih =>
      rw [show 2 * (x :: t).length + 1 = (2 * t.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_rst_cons φ v o S t c x), iter_step (step_rstP φ _ _ _ _ _), ih]
      simp [update_idem]

-- Popping the output stack onto the scratch stack.
theorem cp_loop (ys : List (M.Γ M.k₁)) (v : M.σ) (o : Option (X M)) (S : ∀ k, List (M.Γ k))
    (t c : List (X M)) (hy : S M.k₁ = ys) :
    (flip bind (TM2.step (prog M φ)))^[2 * ys.length + 1]
        (some ⟨some (cp M), (v, o), mkStk M S t c⟩) =
      some ⟨some (rst M), (v, none), mkStk M (update S M.k₁ []) ((ys.map φ).reverse ++ t) c⟩ := by
  induction ys generalizing o S t with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_cp_nil φ v o S t c hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_cp_cons φ v o S t c y ys hy), iter_step (step_cpP φ _ _ _ _ _),
        ih _ _ _ (update_self _ _ _)]
      simp [update_idem]

/-! ### Initial and halting configurations -/

theorem initList_stk_self (l : List (M.Γ M.k₀)) : (initList M l).stk M.k₀ = l := by
  simp [initList]

theorem update_initList_stk (l : List (M.Γ M.k₀)) :
    update (initList M l).stk M.k₀ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp
  · simp [initList, h]

theorem initList_iterTM (l : List (M.Γ M.k₀)) :
    initList (iterTM M φ) l =
      ⟨some (cnt M), (M.initialState, none), mkStk M (initList M l).stk [] []⟩ := by
  simp only [initList]
  congr 1
  funext k
  rcases k with k | _ | _
  · by_cases h : k = M.k₀
    · subst h; simp [mkStk, iterTM]; rfl
    · simp [mkStk, iterTM, h]
  · simp [mkStk, iterTM]
  · simp [mkStk, iterTM]

theorem haltList_iterTM (l : List (M.Γ M.k₁)) :
    haltList (iterTM M φ) l =
      ⟨none, (M.initialState, none), mkStk M (haltList M l).stk [] []⟩ := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with k | _ | _
  · by_cases h : k = M.k₁
    · subst h; simp [mkStk, iterTM]; rfl
    · simp [mkStk, iterTM, h]
  · simp [mkStk, iterTM]
  · simp [mkStk, iterTM]

/-! ### The iteration theorem -/

section main

variable {β βΓ : Type} {eβ : β → List βΓ} {f : β → β} (h : TM2ComputableInPolyTime eβ eβ f)

-- The encoding of `b` in the input alphabet and in the output alphabet of `h`'s machine.
def inp (b : β) : List (X h.tm) := (eβ b).map h.inputAlphabet.invFun

def out (b : β) : List (h.tm.Γ h.tm.k₁) := (eβ b).map h.outputAlphabet.invFun

theorem out_map_glue (b : β) : (out h b).map (glue h h) = inp h b := by
  simp [out, inp, glue, List.map_map, Function.comp_def]

-- The iterated machine about to run `h`'s machine on `b`, with counter `c`.
def start (c : List (X h.tm)) (b : β) : TM2.Cfg (IΓ h.tm) (IΛ h.tm) (Iσ h.tm) :=
  emb c (initList h.tm (inp h b))

-- The iterated machine halted with `b` as its output.
def fin (b : β) : TM2.Cfg (IΓ h.tm) (IΛ h.tm) (Iσ h.tm) :=
  ⟨none, (h.tm.initialState, none), mkStk h.tm (haltList h.tm (out h b)).stk [] []⟩

-- With `n` symbols on the counter, the machine runs `h`'s machine `n + 1` times, each run and
-- the copies after it within `T(L) + 4L + 3` steps when every value has length at most `L`.
theorem run_loop (L : ℕ) : ∀ (n : ℕ) (b : β) (c : List (X h.tm)), c.length = n →
    (∀ i ≤ n + 1, (eβ (f^[i] b)).length ≤ L) →
    ∃ s ≤ (n + 1) * (h.time.eval L + 4 * L + 3),
      (flip bind (TM2.step (prog h.tm (glue h h))))^[s] (some (start h c b)) =
        some (fin h (f^[n + 1] b)) := by
  intro n
  induction n with
  | zero =>
      intro b c hc hL
      obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h.outputsFun b
      change (flip bind (TM2.step h.tm.m))^[s₁] (some (initList h.tm (inp h b))) =
        some (haltList h.tm (out h (f b))) at e₁
      change s₁ ≤ h.time.eval (eβ b).length at hs₁
      have P₁ := iter_sim (emb (M := h.tm) c) (fun _ _ hh => step_emb (glue h h) c hh) _ _ _ e₁
      obtain rfl : c = [] := List.eq_nil_of_length_eq_zero hc
      have P₂ : (flip bind (TM2.step (prog h.tm (glue h h))))^[1]
          (some (emb (M := h.tm) [] (haltList h.tm (out h (f b))))) = some (fin h (f b)) :=
        iter_step (step_head_nil (glue h h) _ _ _ _) 0
      refine ⟨1 + s₁, ?_, ?_⟩
      · have := eval_mono h.time (hL 0 (Nat.zero_le _))
        simp only [iterate_zero, id_eq] at this
        omega
      · rw [iterate_add_apply]
        change (flip bind (TM2.step (prog h.tm (glue h h))))^[1]
          ((flip bind (TM2.step (prog h.tm (glue h h))))^[s₁]
            (some (emb (M := h.tm) [] (initList h.tm (inp h b))))) = _
        rw [P₁, P₂, iterate_one]
  | succ n ih =>
      intro b c hc hL
      obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h.outputsFun b
      change (flip bind (TM2.step h.tm.m))^[s₁] (some (initList h.tm (inp h b))) =
        some (haltList h.tm (out h (f b))) at e₁
      change s₁ ≤ h.time.eval (eβ b).length at hs₁
      have P₁ := iter_sim (emb (M := h.tm) c) (fun _ _ hh => step_emb (glue h h) c hh) _ _ _ e₁
      obtain ⟨x, c', rfl⟩ : ∃ x c', c = x :: c' := by
        cases c with
        | nil => simp at hc
        | cons x c' => exact ⟨x, c', rfl⟩
      have hc' : c'.length = n := by simpa using hc
      let ys := out h (f b)
      let S := (haltList h.tm ys).stk
      have P₂ : (flip bind (TM2.step (prog h.tm (glue h h))))^[1]
          (some (emb (M := h.tm) (x :: c') (haltList h.tm ys))) =
          some ⟨some (cp h.tm), (h.tm.initialState, some x), mkStk h.tm S [] c'⟩ :=
        iter_step (step_head_cons (glue h h) _ _ _ _ _ x) 0
      have P₃ := cp_loop (glue h h) ys h.tm.initialState (some x) S [] c' (haltList_stk_self _ _)
      rw [update_haltList_stk] at P₃
      have P₄ := rst_loop (glue h h) ((ys.map (glue h h)).reverse ++ []) h.tm.initialState none
        (fun _ => []) c'
      have ht : ((ys.map (glue h h)).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm)))
          h.tm.k₀ = inp h (f b) := by
        simp [ys, out_map_glue]
      rw [ht, update_nil_eq_initList] at P₄
      obtain ⟨s', hs', P₅⟩ := ih (f b) c' hc' (fun i hi => by
        have := hL (i + 1) (by omega)
        rwa [iterate_succ_apply] at this)
      rw [← iterate_succ_apply f] at P₅
      refine ⟨s' + (2 * ((ys.map (glue h h)).reverse ++ []).length + 1) +
        (2 * ys.length + 1) + 1 + s₁, ?_, ?_⟩
      · have h₀ := eval_mono h.time (hL 0 (Nat.zero_le _))
        have h₁ := hL 1 (by omega)
        simp only [iterate_zero, id_eq, iterate_one] at h₀ h₁
        have hys : ys.length = (eβ (f b)).length := by simp [ys, out]
        simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
          Nat.add_zero, hys]
        rw [show n + 1 + 1 = (n + 1) + 1 by rfl, Nat.add_mul]
        omega
      · rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply]
        erw [P₁, P₂, P₃, P₄]
        exact P₅

-- The length bound for every value in the iteration from `b`: `n + (n + 1) c`, where `n` is the
-- length of the encoding of `b` and `c` bounds the lengthening by one application of `f`.
noncomputable def lenPoly (c : ℕ) : Polynomial ℕ :=
  Polynomial.X + (Polynomial.X + 1) * Polynomial.C c

-- The time bound of the iterated machine: two passes over the input, then `n + 1` runs of `h`'s
-- machine with the copies after them.
noncomputable def iterTime (c : ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp (lenPoly c) + Polynomial.C 4 * lenPoly c + Polynomial.C 3)

theorem length_iterate_le (c : ℕ) (hc : ∀ b, (eβ (f b)).length ≤ (eβ b).length + c) (b : β) :
    ∀ i, (eβ (f^[i] b)).length ≤ (eβ b).length + i * c := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
      rw [iterate_succ_apply']
      have := hc (f^[i] b)
      rw [Nat.succ_mul]
      omega

theorem iter_run (c : ℕ) (hc : ∀ b, (eβ (f b)).length ≤ (eβ b).length + c) (b : β) :
    ∃ s ≤ (iterTime h c).eval (eβ b).length,
      (flip bind (iterTM h.tm (glue h h)).step)^[s]
          (some (initList (iterTM h.tm (glue h h)) (inp h b))) =
        some (haltList (iterTM h.tm (glue h h)) (out h (f^[(eβ b).length + 1] b))) := by
  set N := (eβ b).length with hNdef
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h ((lenPoly c).eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (fun i hi => by
      have := length_iterate_le c hc b i
      have hi' : i * c ≤ (N + 1) * c := Nat.mul_le_mul_right c hi
      simp only [lenPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C]
      omega)
  refine ⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [iterTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    change s' ≤ (N + 1) * (h.time.eval ((lenPoly c).eval N) + 4 * (lenPoly c).eval N + 3) at hs'
    omega
  · rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃

/-- **Bounded iteration of a polynomial-time TM2 computation.** Let $h$ be a polynomial-time TM2
computation of $f : \beta \to \beta$ with respect to an encoding $e$ of $\beta$ as lists over an
alphabet, used for both its input and its output, and let $c \in \mathbb{N}$ be such that
$|e(f(b))| \le |e(b)| + c$ for every $b \in \beta$. This is the polynomial-time TM2
computation, with respect to $e$ for both input and output, of the map sending $b \in \beta$ to
$f^{n+1}(b)$, where $n$ is the length of $e(b)$. Its machine is the iterated machine of the
machine $M$ of $h$: it copies its input symbol by symbol onto a counter, restoring the input
through a scratch stack, then runs $M$ once more than the length of the counter, moving each output
of $M$ but the last back onto the input stack of $M$, with output symbols translated into input
symbols through the alphabet bijections of $h$. Its input and output alphabet bijections are those
of $h$, and its time bound is the polynomial
$4X + 2 + (X + 1)(T \circ L + 4L + 3)$, where $T$ is the time bound of $h$ and
$L = X + (X + 1)c$.

Source: derived here. -/
noncomputable def iterComputable (c : ℕ) (hc : ∀ b, (eβ (f b)).length ≤ (eβ b).length + c) :
    TM2ComputableInPolyTime eβ eβ (fun b => f^[(eβ b).length + 1] b) where
  tm := iterTM h.tm (glue h h)
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := iterTime h c
  outputsFun b := Classical.choice <| by
    obtain ⟨s, hs, he⟩ := iter_run h c hc b
    exact ⟨⟨⟨s, he⟩, hs⟩⟩

-- The time bound of the iterated machine when every value in the iteration from an input of length
-- `n` has length at most `Q n`.
noncomputable def iterTimePoly (Q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp Q + Polynomial.C 4 * Q + Polynomial.C 3)

theorem iter_run_poly (Q : Polynomial ℕ)
    (hQ : ∀ b, ∀ i ≤ (eβ b).length + 1, (eβ (f^[i] b)).length ≤ Q.eval (eβ b).length) (b : β) :
    ∃ s ≤ (iterTimePoly h Q).eval (eβ b).length,
      (flip bind (iterTM h.tm (glue h h)).step)^[s]
          (some (initList (iterTM h.tm (glue h h)) (inp h b))) =
        some (haltList (iterTM h.tm (glue h h)) (out h (f^[(eβ b).length + 1] b))) := by
  set N := (eβ b).length with hNdef
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h (Q.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (fun i hi => hQ b i hi)
  refine ⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [iterTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    omega
  · rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃

/-- **Iteration of a polynomial-time TM2 computation with polynomially bounded values.** Let $h$ be
a polynomial-time TM2 computation of $f : \beta \to \beta$ with respect to an encoding $e$ of
$\beta$, used for both its input and its output, and let $Q$ be a polynomial with natural-number
coefficients such that for every $b \in \beta$ with $|e(b)| = n$ and every $i \le n + 1$,
$|e(f^i(b))| \le Q(n)$. This is the polynomial-time TM2 computation, with respect to $e$ for both
input and output, of the map sending $b$ to $f^{n+1}(b)$. Its machine is the iterated machine of
`iterComputable`, and its time bound is the polynomial $4X + 2 + (X + 1)(T \circ Q + 4Q + 3)$,
where $T$ is the time bound of $h$.

Source: derived here. -/
noncomputable def iterComputablePoly (Q : Polynomial ℕ)
    (hQ : ∀ b, ∀ i ≤ (eβ b).length + 1, (eβ (f^[i] b)).length ≤ Q.eval (eβ b).length) :
    TM2ComputableInPolyTime eβ eβ (fun b => f^[(eβ b).length + 1] b) where
  tm := iterTM h.tm (glue h h)
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := iterTimePoly h Q
  outputsFun b := Classical.choice <| by
    obtain ⟨s, hs, he⟩ := iter_run_poly h Q hQ b
    exact ⟨⟨⟨s, he⟩, hs⟩⟩

end main

end MetaMathlibExt.TM2Iteration

namespace MetaMathlibExt.ComplexityTheory

open BitstringEncoding

/-- **Bounded iteration of a polynomial-time function is polynomial-time.** Let $\beta$ be a type
with a canonical bitstring encoding $e$, let $f : \beta \to \beta$ be polynomial-time computable,
and let $c \in \mathbb{N}$ be such that $|e(f(b))| \le |e(b)| + c$ for every $b \in \beta$. Then
the map sending $b \in \beta$ to $f^{n+1}(b)$, where $n$ is the length of $e(b)$, is
polynomial-time computable.

Source: derived here. -/
theorem IsPolyTime.iterate {β : Type} [BitstringEncoding β] {f : β → β} (hf : IsPolyTime f)
    (c : ℕ) (hc : ∀ b, (bitEncode (f b)).length ≤ (bitEncode b).length + c) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  exact ⟨TM2Iteration.iterComputable h c hc⟩

/-- **Iteration of a polynomial-time function with polynomially bounded values is
polynomial-time.** Let $\beta$ be a type with a canonical bitstring encoding $e$, let
$f : \beta \to \beta$ be polynomial-time computable, and let $Q$ be a polynomial with
natural-number coefficients such that for every $b \in \beta$ with $|e(b)| = n$ and every
$i \le n + 1$, $|e(f^i(b))| \le Q(n)$. Then the map sending $b \in \beta$ to $f^{n+1}(b)$, where
$n$ is the length of $e(b)$, is polynomial-time computable.

Source: derived here. -/
theorem IsPolyTime.iterate_poly {β : Type} [BitstringEncoding β] {f : β → β} (hf : IsPolyTime f)
    (Q : Polynomial ℕ) (hQ : ∀ b, ∀ i ≤ (bitEncode b).length + 1,
      (bitEncode (f^[i] b)).length ≤ Q.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  exact ⟨TM2Iteration.iterComputablePoly h Q hQ⟩

end MetaMathlibExt.ComplexityTheory
