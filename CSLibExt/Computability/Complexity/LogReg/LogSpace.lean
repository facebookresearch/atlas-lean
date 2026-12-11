/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Compile
public import CSLibExt.Computability.Complexity.LogReg.ToCore
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace

/-!
# Log-space register programs decide languages in logarithmic space

A program `p : Stmt R` decides `f : List Bool → Bool` through register `iOut` when on every input
`x` it terminates from all-zero registers with `r_iOut ≠ 0` exactly when `f x = true`. If along
every such run all registers stay below `2 ^ (c * ⌊log₂ (|x| + 1)⌋ + c)`, then `f` is in
`LogSpace` (`mem_LogSpace_of_exec`).

The machine is the compiled core program `p.toCore.toTM` followed by a one-step machine that
outputs whether the tape of `iOut` is nonempty (`outTM`). Its work-tape heads stay within a window
of radius `Nat.size B + 1` for the register bound `B`, so it visits at most
`(R + ToCore.scratch) * (2 * (Nat.size B + 1) + 1)` cells, which is logarithmic in the input
length for `B = 2 ^ (c * ⌊log₂ (|x| + 1)⌋ + c)`. It halts on every input, and a halting machine
within a space bound halts within an exponential time bound
(`Cslib.Turing.MultiTapeTM.exists_exponential_time_bound`).

## Main definitions

* `Cslib.Complexity.LogReg.outTM`, `Cslib.Complexity.LogReg.Stmt.decider`.

## Main results

* `Cslib.Complexity.LogReg.Stmt.exists_runPath_decider`: one run of the decider.
* `Cslib.Complexity.LogReg.mem_LogSpace_of_exec`.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

open _root_.Turing _root_.Turing.MultiTapeTM Function TM ToCore

variable {k R : ℕ}

/-- **The output machine.** In one step it outputs whether the cell under the head of tape `j` is
not blank, and halts. -/
def outTM (j : Fin k) : _root_.Turing.MultiTapeTM k Bool Unit :=
  ofTr () fun _ _ w => ⟨0, fun _ => (none, 0), some (w j).isSome, none⟩

/-- **The decider of a program.** The compiled core program of `p`, followed by the output machine
on the tape of register `iOut`. -/
noncomputable def Stmt.decider (p : Stmt R) (iOut : Fin R) :
    _root_.Turing.MultiTapeTM (R + scratch) Bool (p.toCore.State ⊕ Unit) :=
  p.toCore.toTM.seq (outTM (Fin.castAdd scratch iOut))

/-- `extRegs` of the all-zero registers is all-zero. -/
lemma extRegs_zero : extRegs (0 : Regs R) = fun _ => 0 := by
  funext i
  simp [extRegs]

/-- **One run of the decider.** If `p` runs on input `x` with bound `B` from all-zero registers to
`σ'`, the decider has a computation path on `x` that ends halted with output
`[decide (σ' iOut ≠ 0)]` and visits at most `(R + scratch) * (2 * (Nat.size B + 1) + 1)`
work-tape cells. -/
theorem Stmt.exists_runPath_decider {p : Stmt R} {iOut : Fin R} {x : List Bool} {B : ℕ}
    {σ' : Regs R} (e : Exec x B p 0 σ') :
    ∃ q : (p.decider iOut).RunPath x, q.head = (p.decider iOut).initCfg x ∧ q.last.Halted ∧
      q.last.output = [decide (σ' iOut ≠ 0)] ∧
      q.space ≤ (R + scratch) * (2 * (Nat.size B + 1) + 1) := by
  have r := (Exec.toCore e).runs
  have e₀ : Reach (p.decider iOut) (regCfg x (some (.inl p.toCore.toTM.q₀)) 1 (extRegs 0))
      (regCfg x (some (.inr ())) 1 (extRegs σ')) (Nat.size B + 1) := by
    have e := r.mapRunning (combineLeftHom (tm₁ := outTM (Fin.castAdd scratch iOut))
      (next₁ := Option.map .inr) (q₀ := .inl p.toCore.toTM.q₀)
      (handOver_some (outTM (Fin.castAdd scratch iOut)).q₀)) (fun _ => rfl) rfl
    simp only [combineLeftHom_apply, mapState_regCfg, handOver_some, handOver_none] at e
    exact e
  let cOut : Cfg (R + scratch) Bool (p.toCore.State ⊕ Unit) x :=
    ⟨none, 1, fun i => tapeOfList (extRegs σ' i).bits, fun _ => 0,
      [((extRegs σ' (Fin.castAdd scratch iOut)).bits.head?).isSome]⟩
  have hstep : (p.decider iOut).step (regCfg x (some (.inr ())) 1 (extRegs σ')) = cOut := by
    rw [step_of_state rfl, workTapeSymbols_regCfg]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;>
      simp [Stmt.decider, combine, adaptedTr, outTM, Action.apply, regCfg, cOut]
  have e₁ : Reach (p.decider iOut) (regCfg x (some (.inr ())) 1 (extRegs σ')) cOut
      (Nat.size B + 1) :=
    Reach.single hstep (fun _ => zero_mem_window _) fun _ => zero_mem_window _
  obtain ⟨q, hq₁, hq₂, hqw⟩ := e₀.trans e₁
  refine ⟨q, ?_, by simp [hq₂, cOut], ?_, hqw.space_le⟩
  · rw [hq₁]
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext i
    simp [regCfg, extRegs_zero, Nat.zero_bits]
  · rw [hq₂]
    simp only [cOut, extRegs_castAdd, head?_bits]
    by_cases h0 : σ' iOut = 0 <;> simp [h0]

/-- **Log-space register programs decide log-space languages.** Let `f : List Bool → Bool`, let
`p` be a program over `R` registers, `iOut` a register and `c ∈ ℕ`. Suppose that on every input
`x`, the program started with all registers `0` terminates with registers `σ'` such that every
register file along the run has all its values below `2 ^ (c * ⌊log₂ (|x| + 1)⌋ + c)`, and
`f x = true` if and only if `σ' iOut ≠ 0`. Then `f` is in `LogSpace`. -/
theorem mem_LogSpace_of_exec (f : List Bool → Bool) (p : Stmt R) (iOut : Fin R) (c : ℕ)
    (hp : ∀ x, ∃ σ', Exec x (2 ^ (c * Nat.log 2 (x.length + 1) + c)) p 0 σ' ∧
      (f x = true ↔ σ' iOut ≠ 0)) :
    f ∈ Cslib.Complexity.Classes.LogSpace := by
  set M := p.decider iOut
  have hrun : ∀ x, ∃ t, M.ComputesInTimeAndSpace x [f x] t
      ((R + scratch) * (2 * (c * Nat.log 2 (x.length + 1) + c + 1 + 1) + 1)) := by
    intro x
    obtain ⟨σ', e, hf⟩ := hp x
    obtain ⟨q, h₁, h₂, h₃, h₄⟩ := Stmt.exists_runPath_decider (iOut := iOut) e
    rw [Nat.size_pow] at h₄
    have hb : decide (σ' iOut ≠ 0) = f x := by
      cases hfx : f x <;> simp_all
    exact ⟨q.length, computesInTimeAndSpace_iff_exists_runPath.mpr
      ⟨q, h₁, h₂, hb ▸ h₃, le_rfl, h₄⟩⟩
  have hfin : Finite (p.toCore.State ⊕ Unit) := by
    have := p.toCore.finite_State
    infer_instance
  obtain ⟨a, c', htime⟩ := Cslib.Turing.MultiTapeTM.exists_exponential_time_bound M
  have hspace : ∀ n, (R + scratch) * (2 * (c * Nat.log 2 (n + 1) + c + 1 + 1) + 1) =
      2 * (R + scratch) * (c * Nat.log 2 (n + 1) + c) + 5 * (R + scratch) := fun n => by ring
  refine ⟨c, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr ⟨2 * (R + scratch), 5 * (R + scratch),
    R + scratch, _, hfin, M, fun w => ?_, fun w => ?_,
    fun n => (n + 2) * a * 2 ^ (c' * (2 * (R + scratch) * (c * Nat.log 2 (n + 1) + c) +
      5 * (R + scratch))), fun w => ?_⟩⟩
  · obtain ⟨t, ht⟩ := hrun w
    have : MultiTapeTM.indicator (Cslib.Complexity.Classes.langOf f) w = f w := by
      cases hfw : f w <;> simp [MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, hfw]
    rw [this]
    exact ht.1
  · obtain ⟨t, ht⟩ := hrun w
    exact ht.2.2.mono (hspace w.length).le
  · obtain ⟨t, ht⟩ := hrun w
    obtain ⟨u, hu, -⟩ := ht.1
    exact htime w _ (ht.2.2.mono (hspace w.length).le) ⟨u, hu⟩

end Cslib.Complexity.LogReg
