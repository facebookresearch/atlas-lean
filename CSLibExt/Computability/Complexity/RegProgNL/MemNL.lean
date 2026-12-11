/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.RegProgNL.Oracle
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Interp
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.RegProgNL.Correct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Log-space register programs decide NL languages

A register program over the oracles `Cslib.Complexity.RegProgNL.NLOracle` whose registers start
empty and whose run on every input `x` stays within the bound `K * (⌊log₂ (|x| + 1)⌋ + 1)`
decides a language in `NL`.

The proof compiles the program to the nondeterministic multi-tape machine
`Cslib.Complexity.RegProgNL.nlMachine`, which keeps every register on a work tape next to a ruler of
length `K * (⌊log₂ (|x| + 1)⌋ + 1)` and has no transition for a push beyond it, so that every
computation path, halting or not, uses logarithmic space.

## Main results

- `Cslib.Complexity.RegProgNL.mem_NL_of_exec`: the language of such a program is in `NL`.

## References

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press,
  2009, Chapter 4 (space complexity and the class NL).
- M. Sipser, Introduction to the Theory of Computation, 3rd ed., Cengage Learning, 2013,
  Section 8.4 (the classes L and NL).
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-- **Log-space register programs decide NL languages.** Let `pr` be a register program with
finitely many registers and procedures over the oracles `NLOracle`, let $K \in \mathbb{N}$ and
let $L$ be a decision problem. Suppose that for every input $x$, $L(x) = \mathrm{true}$ if and
only if the main command of `pr`, started at depth $0$ with every register empty and with the
oracle answers `nlRet x`, has a run within the bound $K (\lfloor \log_2 (|x| + 1) \rfloor + 1)$
(`Exec`) ending with top bit $\mathrm{true}$ in the result register. Then $L$ is in NL. The input
register of `pr` plays no role. -/
theorem mem_NL_of_exec {R P : Type} [DecidableEq R] [Finite R] [Finite P]
    (pr : Prog R NLOracle P) (K : ℕ) (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (h : ∀ x, L x = true ↔ ∃ s', Exec pr.body (nlRet x)
      (K * (Nat.log 2 (x.length + 1) + 1)) 0 pr.main (fun _ => []) s' ∧
        (s' pr.res).head? = some true) :
    L ∈ Cslib.Complexity.Classes.NL := by
  classical
  have := Fintype.ofFinite R
  have := Fintype.ofFinite P
  simp only [Cslib.Complexity.Classes.NL, Cslib.Complexity.Classes.NSPACE,
    Cslib.Complexity.Classes.NTMDecidesInSpace, Cslib.Complexity.Classes.NTMDecides,
    Set.mem_ofPred_eq]
  refine ⟨1, nlTapes R (SubCmd pr) * (2 * K + 7), 0, nlTapes R (SubCmd pr), NLState R
      (SubCmd pr) K, inferInstance,
    nlMachine pr K, fun x p => ?_, fun x => ?_⟩
  · have hwin : Turing.MultiTapeNTM.RunPath.InWindow p.toRunPath
        (K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3) := by
      intro c hc i
      obtain ⟨j, rfl⟩ := hc
      have hr := relatesInSteps_get p.toRunPath j.val j.isLt
      rw [p.head_eq] at hr
      exact nlMachine_inWin x _ _ hr i
    have h1 := Turing.MultiTapeNTM.RunPath.InWindow.space_le hwin
    have h2 : 2 * (K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3) + 1 ≤
        (2 * K + 7) * (Nat.log 2 (x.length + 1) + 1) := by
      nlinarith [Nat.zero_le (Nat.log 2 (x.length + 1)), Nat.zero_le K]
    calc p.space ≤ nlTapes R (SubCmd pr) *
          (2 * (K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3) + 1) := h1
      _ ≤ nlTapes R (SubCmd pr) * ((2 * K + 7) * (Nat.log 2 (x.length + 1) + 1)) :=
        Nat.mul_le_mul_left _ h2
      _ = nlTapes R (SubCmd pr) * (2 * K + 7) * (1 * Nat.log 2 (x.length + 1) + 1) + 0 := by ring
  · change L x = true ↔ _
    rw [h x, nlMachine_accepts_iff x]

end Cslib.Complexity.RegProgNL
