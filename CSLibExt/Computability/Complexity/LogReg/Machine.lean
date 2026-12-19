/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import CSLibExt.Computability.Complexity.LogReg.Core
public import Mathlib.Data.Nat.Size

/-!
# Multi-tape machines on binary registers

The machine-level building blocks of the compiler of `LogReg` programs. A machine with `k` work
tapes holds `k` registers in binary, least significant bit first: register `i` with value `v` is
the word `Nat.bits v` on tape `i`, with the head on its first cell (`regCfg`). `Runs tm x h τ h' τ'
s` says that on input `x`, started in its initial state with the input head at `h` and registers
`τ`, the machine reaches its halting state with the input head at `h'` and registers `τ'`, along
a path on which every work-tape head stays within the window `[-s, s]`. A window bound gives the
space bound `k * (2 * s + 1)` (`Turing.MultiTapeNTM.RunPath.InWindow.space_le`) and, unlike the
number of visited cells, is preserved by joining paths, so loops cost no extra space.

The combinators are CSLib's sequential composition `Turing.MultiTapeTM.seq`, a branch `iteTM` and
a test-first while loop `whileTM` on a one-step test of the symbols under the heads (`testTM`),
and the one-step input-head moves `moveTM`. A one-tape machine placed on tape `i` with
`Turing.MultiTapeTM.extendTapes` runs on register `i` (`runs_extendTapes`).

## Main definitions

* `Cslib.Complexity.LogReg.TM.regCfg`, `Cslib.Complexity.LogReg.TM.Reach`,
  `Cslib.Complexity.LogReg.TM.Runs`.
* `Cslib.Complexity.LogReg.TM.testTM`, `Cslib.Complexity.LogReg.TM.iteTM`,
  `Cslib.Complexity.LogReg.TM.whileTM`, `Cslib.Complexity.LogReg.TM.moveTM`.

## Main results

* `Cslib.Complexity.LogReg.TM.Runs.seq`, `Cslib.Complexity.LogReg.TM.Runs.ite_true`,
  `Cslib.Complexity.LogReg.TM.Runs.ite_false`, `Cslib.Complexity.LogReg.TM.Runs.while_true`,
  `Cslib.Complexity.LogReg.TM.Runs.while_false`, `Cslib.Complexity.LogReg.TM.runs_moveTM`,
  `Cslib.Complexity.LogReg.TM.runs_extendTapes`.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg.TM

open Turing Turing.MultiTapeTM Turing.MultiTapeNTM Function

variable {k : ℕ} {S S' S₁ S₂ : Type*} {x : List Bool}

/-! ### Register configurations -/

/-- **Register configurations.** The configuration in state `q` with the input head at `h`, the
binary word `Nat.bits (τ i)` on work tape `i` with its head on cell `0`, and empty output. -/
def regCfg (x : List Bool) (q : Option S) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    Cfg k Bool S x :=
  ⟨q, h, fun i => tapeOfList (τ i).bits, fun _ => 0, []⟩

/-- Relabelling the state of a register configuration relabels its state. -/
@[simp]
lemma mapState_regCfg (φ : Option S → Option S') (q : Option S) (h : Fin (x.length + 2))
    (τ : Fin k → ℕ) : (regCfg x q h τ).mapState φ = regCfg x (φ q) h τ := rfl

/-- The heads of a register configuration are on cell `0`. -/
@[simp]
lemma workTapePos_regCfg (q : Option S) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    (regCfg x q h τ).workTapePos = fun _ => 0 := rfl

/-- **The first bit of a number.** The first symbol of `Nat.bits v` is absent for `v = 0` and is
the parity of `v` otherwise. -/
lemma head?_bits (v : ℕ) : v.bits.head? = if v = 0 then none else some (decide (v % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · obtain ⟨m, rfl⟩ : ∃ m, v = 2 * m := ⟨v / 2, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.zero_bits]
    · rw [Nat.bit0_bits m (by omega)]
      simp [hv, show 2 * m ≠ 0 by omega]
  · obtain ⟨m, rfl⟩ : ∃ m, v = 2 * m + 1 := ⟨v / 2, by omega⟩
    rw [Nat.bit1_bits]
    simp [hv]

/-- The input head of a register configuration reads `Core.inputAt x h`. -/
lemma inputSymbol_regCfg (q : Option S) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    (regCfg x q h τ).inputSymbol = Core.inputAt x h := by
  obtain ⟨h, hh⟩ := h
  by_cases h0 : h = 0
  · subst h0
    rw [inputSymbol_eq_none_of_boundary (Or.inl rfl)]
    simp [Core.inputAt]
  · by_cases hn : h = x.length + 1
    · subst hn
      rw [inputSymbol_eq_none_of_boundary (Or.inr rfl)]
      simp [Core.inputAt]
    · rw [inputSymbolInner (h - 1) (by simp [regCfg]; omega) (by omega)]
      simp [Core.inputAt, h0]

/-- The work heads of a register configuration read the first bits of the registers. -/
lemma workTapeSymbols_regCfg (q : Option S) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    (regCfg x q h τ).workTapeSymbols = fun i => (τ i).bits.head? := by
  funext i
  simp [Cfg.workTapeSymbols, regCfg, tapeOfList_zero]

/-- **Actions that leave the work tapes alone.** An action that writes nothing, moves no work
head and outputs nothing takes a register configuration to the register configuration with the
new state and the moved input head. -/
lemma apply_regCfg {a : Action k Bool S} (hw : a.workTapes = fun _ => (none, 0))
    (ho : a.output = none) (q : Option S) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    a.apply (regCfg x q h τ) = regCfg x a.state (moveInputPos h a.inputTape) τ := by
  refine Cfg.ext rfl rfl ?_ ?_ ?_ <;> simp [Action.apply, regCfg, hw, ho]

/-! ### Reachability within a window -/

/-- **Reachability within a window.** `Reach tm c c' s`: the machine `tm` has a run path from `c`
to `c'` along which every work-tape head stays within `[-s, s]`. -/
def Reach (tm : MultiTapeTM k Bool S) (c c' : Cfg k Bool S x) (s : ℕ) : Prop :=
  ∃ p : tm.RunPath x, p.head = c ∧ p.last = c' ∧ p.InWindow s

/-- **Runs on registers.** `Runs tm x h τ h' τ' s`: on input `x`, the machine `tm` started in its
initial state with the input head at `h` and registers `τ` reaches its halting state with the
input head at `h'` and registers `τ'`, every work-tape head staying within `[-s, s]`. -/
def Runs (tm : MultiTapeTM k Bool S) (x : List Bool) (h : Fin (x.length + 2)) (τ : Fin k → ℕ)
    (h' : Fin (x.length + 2)) (τ' : Fin k → ℕ) (s : ℕ) : Prop :=
  Reach tm (regCfg x (some tm.q₀) h τ) (regCfg x none h' τ') s

variable {tm : MultiTapeTM k Bool S} {tm' : MultiTapeTM k Bool S'} {s : ℕ}

/-- Reachability is transitive. -/
theorem Reach.trans {c₁ c₂ c₃ : Cfg k Bool S x} (h₁ : Reach tm c₁ c₂ s)
    (h₂ : Reach tm c₂ c₃ s) : Reach tm c₁ c₃ s := by
  obtain ⟨p, hp₁, hp₂, hpw⟩ := h₁
  obtain ⟨q, hq₁, hq₂, hqw⟩ := h₂
  exact ⟨p.smash q (hp₂.trans hq₁.symm), by simp [hp₁], by simp [hq₂], hpw.smash hqw⟩

/-- **One step.** If `tm.step c = c'` and the heads of `c` and `c'` are within `[-s, s]`, then
`c'` is reachable from `c` within that window. -/
theorem Reach.single {c c' : Cfg k Bool S x} (hstep : tm.step c = c')
    (hc : ∀ i, c.workTapePos i ∈ window s) (hc' : ∀ i, c'.workTapePos i ∈ window s) :
    Reach tm c c' s := by
  refine ⟨(RelSeries.singleton _ c).snoc c' (by simpa using hstep), by simp, by simp, ?_⟩
  intro d hd
  rcases RelSeries.mem_snoc.mp hd with ⟨_, rfl⟩ | rfl
  · exact hc
  · exact hc'

/-- **Mirrored runs.** A step-preserving map that keeps the work-tape heads in place maps a
reachability within a window to one between the images. -/
theorem Reach.map (f : (tm.stepRel x).Hom (tm'.stepRel x))
    (hf : ∀ c, (f c).workTapePos = c.workTapePos) {c c' : Cfg k Bool S x} (h : Reach tm c c' s) :
    Reach tm' (f c) (f c') s := by
  obtain ⟨p, hp₁, hp₂, hpw⟩ := h
  refine ⟨p.map f, by simp [hp₁], by simp [hp₂], ?_⟩
  intro d hd i
  obtain ⟨d', hd', rfl⟩ := RelSeries.exists_of_mem_map hd
  rw [hf]
  exact hpw d' hd' i

/-- **Mirrored runs up to halting.** A map of the running steps that keeps the work-tape heads in
place maps a reachability of a halted configuration to one between the images. -/
theorem Reach.mapRunning (f : (tm.runningStepRel x).Hom (tm'.stepRel x))
    (hf : ∀ c, (f c).workTapePos = c.workTapePos) {c c' : Cfg k Bool S x} (h : Reach tm c c' s)
    (hc' : c'.Halted) : Reach tm' (f c) (f c') s := by
  obtain ⟨p, hp₁, hp₂, hpw⟩ := h
  obtain ⟨q, hq₁, hq₂, -, hqmem⟩ := p.exists_running (hp₂ ▸ hc')
  refine ⟨q.map f, by simp [hq₁, hp₁], by simp [hq₂, hp₂], ?_⟩
  intro d hd i
  obtain ⟨d', hd', rfl⟩ := RelSeries.exists_of_mem_map hd
  rw [hf]
  exact hpw d' (hqmem d' hd') i

/-- A head on cell `0` is within every window. -/
lemma zero_mem_window (s : ℕ) : (0 : ℤ) ∈ window s := by
  simp [window]

/-- Windows grow with their radius. -/
lemma mem_window_mono {z : ℤ} {a b : ℕ} (hz : z ∈ window a) (hab : a ≤ b) : z ∈ window b := by
  simp only [window, Finset.mem_Icc] at hz ⊢
  omega

/-- **One step between register configurations.** -/
theorem Reach.single_regCfg {q q' : Option S} {h h' : Fin (x.length + 2)} {τ τ' : Fin k → ℕ}
    (hstep : tm.step (regCfg x q h τ) = regCfg x q' h' τ') :
    Reach tm (regCfg x q h τ) (regCfg x q' h' τ') s :=
  Reach.single hstep (fun _ => zero_mem_window s) fun _ => zero_mem_window s

/-! ### Sequential composition -/

/-- **Sequential composition of runs.** If `tm₀` runs from `(h, τ)` to `(h₁, τ₁)` and `tm₁` from
`(h₁, τ₁)` to `(h₂, τ₂)`, both within `[-s, s]`, then `tm₀.seq tm₁` runs from `(h, τ)` to
`(h₂, τ₂)` within `[-s, s]`. -/
theorem Runs.seq {tm₀ : MultiTapeTM k Bool S₁} {tm₁ : MultiTapeTM k Bool S₂}
    {h h₁ h₂ : Fin (x.length + 2)} {τ τ₁ τ₂ : Fin k → ℕ}
    (r₀ : Runs tm₀ x h τ h₁ τ₁ s) (r₁ : Runs tm₁ x h₁ τ₁ h₂ τ₂ s) :
    Runs (tm₀.seq tm₁) x h τ h₂ τ₂ s := by
  have e₀ := r₀.mapRunning (combineLeftHom (tm₁ := tm₁) (next₁ := Option.map .inr)
    (q₀ := .inl tm₀.q₀) (handOver_some tm₁.q₀)) (fun _ => rfl) rfl
  have e₁ := r₁.map (combineRightHom (tm₀ := tm₀) (next₀ := handOver tm₁.q₀)
    (q₀ := .inl tm₀.q₀)) fun _ => rfl
  simp only [combineLeftHom_apply, combineRightHom_apply, mapState_regCfg, handOver_some,
    handOver_none, Option.map_some, Option.map_none] at e₀ e₁
  exact e₀.trans e₁

/-! ### Tests, branches and loops -/

/-- **The test machine.** In its only state it reads the symbols under the heads, moves nothing,
writes nothing and outputs nothing; it stays in its state if `b` holds of the symbols and halts
otherwise. -/
def testTM (b : Option Bool → (Fin k → Option Bool) → Bool) : MultiTapeTM k Bool Unit :=
  ofTr () fun _ a w => ⟨0, fun _ => (none, 0), none, if b a w then some () else none⟩

/-- **Branching machine.** It runs `testTM b` once, then `tm₁` if the test held and `tm₂`
otherwise. -/
noncomputable def iteTM (b : Option Bool → (Fin k → Option Bool) → Bool)
    (tm₁ : MultiTapeTM k Bool S₁) (tm₂ : MultiTapeTM k Bool S₂) :
    MultiTapeTM k Bool (Unit ⊕ (S₁ ⊕ S₂)) :=
  combine (testTM b) (combine tm₁ tm₂ (Option.map .inl) (Option.map .inr) (.inl tm₁.q₀))
    (fun o => some (.inr (o.elim (.inr tm₂.q₀) fun _ => .inl tm₁.q₀))) (Option.map .inr) (.inl ())

/-- **Test-first while loop.** It runs `testTM b`; if the test held it runs `body` and then tests
again, and otherwise it halts. -/
noncomputable def whileTM (b : Option Bool → (Fin k → Option Bool) → Bool)
    (body : MultiTapeTM k Bool S) : MultiTapeTM k Bool (Unit ⊕ S) :=
  combine (testTM b) body (Option.map fun _ => .inr body.q₀)
    (fun o => some (o.elim (.inl ()) .inr)) (.inl ())

variable {b : Option Bool → (Fin k → Option Bool) → Bool} {tm₁ : MultiTapeTM k Bool S₁}
  {tm₂ : MultiTapeTM k Bool S₂} {body : MultiTapeTM k Bool S}

/-- The branching machine starts with its test. -/
@[simp] lemma q₀_iteTM : (iteTM b tm₁ tm₂).q₀ = .inl () := rfl

/-- The loop starts with its test. -/
@[simp] lemma q₀_whileTM : (whileTM b body).q₀ = .inl () := rfl

/-- The test step of the branching machine on a register configuration. -/
lemma step_iteTM (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    (iteTM b tm₁ tm₂).step (regCfg x (some (.inl ())) h τ) =
      regCfg x (some (.inr (if b (Core.inputAt x h) (fun i => (τ i).bits.head?) then
        .inl tm₁.q₀ else .inr tm₂.q₀))) h τ := by
  rw [step_of_state rfl, inputSymbol_regCfg, workTapeSymbols_regCfg]
  cases hb : b (Core.inputAt x h) (fun i => (τ i).bits.head?) <;>
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [iteTM, combine, adaptedTr, testTM, Action.apply, regCfg, SignType.cast, hb]

/-- The test step of the loop on a register configuration. -/
lemma step_whileTM (h : Fin (x.length + 2)) (τ : Fin k → ℕ) :
    (whileTM b body).step (regCfg x (some (.inl ())) h τ) =
      regCfg x (if b (Core.inputAt x h) (fun i => (τ i).bits.head?) then
        some (.inr body.q₀) else none) h τ := by
  rw [step_of_state rfl, inputSymbol_regCfg, workTapeSymbols_regCfg]
  cases hb : b (Core.inputAt x h) (fun i => (τ i).bits.head?) <;>
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [whileTM, combine, adaptedTr, testTM, Action.apply, regCfg, SignType.cast, hb]

/-- The first machine of a combination, run with its own halting mapped to halting. -/
@[simps! apply]
noncomputable def combineLeftHom' {next₁ : Option S₂ → Option (S₁ ⊕ S₂)} {q₀ : S₁ ⊕ S₂} :
    (tm₁.stepRel x).Hom ((combine tm₁ tm₂ (Option.map .inl) next₁ q₀).stepRel x) :=
  follows_combine_left.stepHom (Cfg.mapState (Option.map .inl)) (fun _ => rfl) (fun _ => rfl)
    fun _ _ => rfl

/-- **Branch, test true.** If `b` holds of the symbols under the heads at `(h, τ)` and `tm₁` runs
from `(h, τ)` to `(h', τ')`, then `iteTM b tm₁ tm₂` runs from `(h, τ)` to `(h', τ')`, within the
same window. -/
theorem Runs.ite_true {h h' : Fin (x.length + 2)} {τ τ' : Fin k → ℕ}
    (hb : b (Core.inputAt x h) (fun i => (τ i).bits.head?) = true)
    (r : Runs tm₁ x h τ h' τ' s) : Runs (iteTM b tm₁ tm₂) x h τ h' τ' s := by
  have e := (r.map (combineLeftHom' (tm₂ := tm₂) (next₁ := Option.map .inr)
    (q₀ := .inl tm₁.q₀)) fun _ => rfl).map (combineRightHom (tm₀ := testTM b)
    (next₀ := fun o => some (.inr (o.elim (.inr tm₂.q₀) fun _ => .inl tm₁.q₀)))
    (q₀ := .inl ())) fun _ => rfl
  simp only [combineLeftHom'_apply, combineRightHom_apply, mapState_regCfg, Option.map_some,
    Option.map_none] at e
  refine (Reach.single_regCfg ?_).trans e
  rw [q₀_iteTM, step_iteTM]
  simp [hb]

/-- **Branch, test false.** If `b` fails at `(h, τ)` and `tm₂` runs from `(h, τ)` to `(h', τ')`,
then `iteTM b tm₁ tm₂` runs from `(h, τ)` to `(h', τ')`, within the same window. -/
theorem Runs.ite_false {h h' : Fin (x.length + 2)} {τ τ' : Fin k → ℕ}
    (hb : b (Core.inputAt x h) (fun i => (τ i).bits.head?) = false)
    (r : Runs tm₂ x h τ h' τ' s) : Runs (iteTM b tm₁ tm₂) x h τ h' τ' s := by
  have e := (r.map (combineRightHom (tm₀ := tm₁) (next₀ := Option.map .inl)
    (q₀ := .inl tm₁.q₀)) fun _ => rfl).map (combineRightHom (tm₀ := testTM b)
    (next₀ := fun o => some (.inr (o.elim (.inr tm₂.q₀) fun _ => .inl tm₁.q₀)))
    (q₀ := .inl ())) fun _ => rfl
  simp only [combineRightHom_apply, mapState_regCfg, Option.map_some, Option.map_none] at e
  refine (Reach.single_regCfg ?_).trans e
  rw [q₀_iteTM, step_iteTM]
  simp [hb]

/-- The running steps of the loop body, its halting leading back to the test. -/
@[simps! apply]
noncomputable def whileBodyHom :
    (body.runningStepRel x).Hom ((whileTM b body).stepRel x) :=
  follows_combine_right.runningStepHom (Cfg.mapState fun o => some (o.elim (.inl ()) .inr))
    (fun c q hq => by simp [Cfg.mapState, hq]) (fun _ => rfl) fun _ _ => rfl

/-- **Loop, test true.** If `b` holds at `(h, τ)`, the body runs from `(h, τ)` to `(h₁, τ₁)` and
the loop runs from `(h₁, τ₁)` to `(h₂, τ₂)`, then the loop runs from `(h, τ)` to `(h₂, τ₂)`, within
the same window. -/
theorem Runs.while_true {h h₁ h₂ : Fin (x.length + 2)} {τ τ₁ τ₂ : Fin k → ℕ}
    (hb : b (Core.inputAt x h) (fun i => (τ i).bits.head?) = true)
    (r : Runs body x h τ h₁ τ₁ s) (rl : Runs (whileTM b body) x h₁ τ₁ h₂ τ₂ s) :
    Runs (whileTM b body) x h τ h₂ τ₂ s := by
  have e := r.mapRunning (whileBodyHom (b := b)) (fun _ => rfl) rfl
  simp only [whileBodyHom_apply, mapState_regCfg, Option.elim_some, Option.elim_none] at e
  refine ((Reach.single_regCfg ?_).trans e).trans rl
  rw [q₀_whileTM, step_whileTM]
  simp [hb]

/-- **Loop, test false.** If `b` fails at `(h, τ)`, the loop halts at once, leaving `(h, τ)`. -/
theorem Runs.while_false {h : Fin (x.length + 2)} {τ : Fin k → ℕ}
    (hb : b (Core.inputAt x h) (fun i => (τ i).bits.head?) = false) :
    Runs (whileTM b body) x h τ h τ s := by
  refine Reach.single_regCfg ?_
  rw [q₀_whileTM, step_whileTM]
  simp [hb]

/-! ### Input-head moves -/

/-- **The input-head move.** It moves the input head by `m` and halts, in one step. -/
def moveTM (m : SignType) : MultiTapeTM k Bool Unit :=
  ofTr () fun _ _ _ => ⟨m, fun _ => (none, 0), none, none⟩

/-- **Moving the input head.** `moveTM m` runs from `(h, τ)` to `(moveInputPos h m, τ)`, within
every window. -/
theorem runs_moveTM (m : SignType) (h : Fin (x.length + 2)) (τ : Fin k → ℕ) (s : ℕ) :
    Runs (moveTM m) x h τ (moveInputPos h m) τ s := by
  refine Reach.single_regCfg ?_
  rw [step_of_state rfl]
  simp [moveTM, apply_regCfg]

/-! ### One-tape machines on one register -/

/-- **A one-tape machine on register `i`.** If a one-tape machine has a run path from its initial
state on the word `Nat.bits v` to its halting state on `Nat.bits v'`, with the input head at `h`
throughout its ends, the output empty and its head within `[-s, s]`, then placed on tape `i` it
runs from `(h, τ)` with `τ i = v` to `(h, update τ i v')` within `[-s, s]`. -/
theorem runs_extendTapes {tm : MultiTapeTM 1 Bool S} (i : Fin k) {h : Fin (x.length + 2)}
    {τ : Fin k → ℕ} {v v' : ℕ} (hv : τ i = v)
    (hp : ∃ p : tm.RunPath x,
      p.head = ⟨some tm.q₀, h, fun _ => tapeOfList v.bits, fun _ => 0, []⟩ ∧
      p.last = ⟨none, h, fun _ => tapeOfList v'.bits, fun _ => 0, []⟩ ∧
      ∀ c ∈ p, c.workTapePos 0 ∈ window s) :
    Runs (tm.extendTapes (tapeEmb i)) x h τ h (update τ i v') s := by
  obtain ⟨p, hp₁, hp₂, hpw⟩ := hp
  refine ⟨p.map (embedHom tm (tapeEmb i) (fun l => tapeOfList (τ l).bits) fun _ => 0), ?_, ?_, ?_⟩
  · rw [RelSeries.head_map, hp₁, embedHom_apply, embed_tapeEmb, extendTapes_q₀]
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> by_cases hl : l = i <;>
      simp [hl, regCfg, hv]
  · rw [RelSeries.last_map, hp₂, embedHom_apply, embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> by_cases hl : l = i <;>
      simp [hl, regCfg]
  · intro d hd l
    obtain ⟨d', hd', rfl⟩ := RelSeries.exists_of_mem_map hd
    rw [embedHom_apply, embed_tapeEmb]
    by_cases hl : l = i
    · subst hl
      simpa using hpw d' hd'
    · simpa [hl] using zero_mem_window s

end Cslib.Complexity.LogReg.TM
