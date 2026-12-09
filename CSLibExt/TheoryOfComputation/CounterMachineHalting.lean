/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.TheoryOfComputation.CounterMachineEquivalence
public import CSLibExt.Computability.Decidability.Reductions
import Mathlib.Tactic

/-!
# A counter machine with an undecidable halting problem

Some counter-machine program halts on exactly the inputs `x` such that the partial recursive code
numbered `x.unpair.1` halts on `x.unpair.2`, so no multi-stack Turing machine decides its
halting problem. The program searches: for `k = 0, 1, 2, …` it computes whether that code halts
on that input within `k` steps, a primitive recursive test laid out by the structured programs
of `CSLibExt/TheoryOfComputation/CounterMachineEquivalence.lean`, and it halts when the test
succeeds.

## Main results

* `Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval`: some counter-machine program has
  an undecidable halting problem.

## Implementation notes

The structured program computing the test is only known to terminate with the right output. The
program halts on an input when the test succeeds for some `k`, as the run then reaches the test
with that `k`; and it does not halt otherwise, as its run then returns to the head of the loop
after every round, at ever later times, while a halted run stays halted.

Public helpers: `Cslib.Decidability.counterEval_dom_iff`.

## References

* D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
  parameterized systems*, Proceedings of the 20th International Conference on Autonomous Agents
  and Multiagent Systems (AAMAS 2021), IFAAMAS, 2021, 1254–1262; arXiv:2102.04361v3, proof of
  Theorem 4.5.
-/

@[expose] public section

namespace Cslib.Decidability

open Nat.Partrec (Code)
open Cslib.CounterMachineEquivalenceWanted

-- A counter machine halts on its inputs exactly when its output is defined.
theorem counterEval_dom_iff {prog : List CounterInstr} {inputs : List ℕ} :
    (counterEval prog inputs).Dom ↔
      ∃ t, prog.length ≤ (counterExecN prog t (counterInit inputs)).pc := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨t, ht, -⟩ := mem_counterEval_iff.1 hy
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, mem_counterEval_iff.2 ⟨t, ht, rfl⟩⟩

/-! ### The search loop -/

private theorem counterExecN_add' (prog : List CounterInstr) (a b : ℕ) (s : CounterState) :
    counterExecN prog (a + b) s = counterExecN prog b (counterExecN prog a s) := by
  simp only [counterExecN, Nat.add_comm a b, Function.iterate_add_apply]

-- The loop around `c`: run `c`, halt if register `2` holds `0`, else increment register `1` and
-- jump back to the start through the register `c.bound + 3`, which holds `0`.
private def searchProg (c : Cmd) : List CounterInstr :=
  Cmd.compile (c.bound + 3) c 0 ++ [.jz 2 (c.len + 3), .inc 1, .jz (c.bound + 3) 0]

private theorem length_searchProg (c : Cmd) : (searchProg c).length = c.len + 3 := by
  simp [searchProg, Cmd.length_compile]

private theorem getElem?_searchProg (c : Cmd) (i : ℕ) :
    (searchProg c)[c.len + i]? =
      [CounterInstr.jz 2 (c.len + 3), .inc 1, .jz (c.bound + 3) 0][i]? := by
  rw [searchProg, List.getElem?_append_right (by rw [Cmd.length_compile]; omega),
    Cmd.length_compile, Nat.add_sub_cancel_left]

section Loop

variable {c : Cmd} {g : ℕ → ℕ → ℕ}
  (hc : ∀ R : ℕ → ℕ, ∃ S, Exec c R S ∧ S 2 = g (R 0) (R 1) ∧ S 0 = R 0 ∧ S 1 = R 1)
include hc

-- One round of the loop from its head: the run halts if `g` vanishes at registers `0` and `1`,
-- and otherwise returns to the head with register `1` incremented.
private theorem searchProg_round (R : ℕ → ℕ) (hz : R (c.bound + 3) = 0) :
    (g (R 0) (R 1) = 0 →
      ∃ t, (searchProg c).length ≤ (counterExecN (searchProg c) t ⟨0, R⟩).pc) ∧
    (g (R 0) (R 1) ≠ 0 → ∃ t R', counterExecN (searchProg c) t ⟨0, R⟩ = ⟨0, R'⟩ ∧ 0 < t ∧
      R' 0 = R 0 ∧ R' 1 = R 1 + 1 ∧ R' (c.bound + 3) = 0) := by
  obtain ⟨S, hS, hS2, hS0, hS1⟩ := hc R
  have hSz : S (c.bound + 3) = 0 := by rw [hS.eq_of_bound_le (by omega), hz]
  obtain ⟨t, ht⟩ := hS.run (z := c.bound + 3) (prog := searchProg c) (o := 0) (by omega) hz
    fun i hi ↦ by
      rw [Nat.zero_add, searchProg,
        List.getElem?_append_left (by rw [Cmd.length_compile]; exact hi)]
  rw [Nat.zero_add] at ht
  have h0 := getElem?_searchProg c 0
  have h1 := getElem?_searchProg c 1
  have h2 := getElem?_searchProg c 2
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2
  constructor
  · intro hg
    refine ⟨t + 1, ?_⟩
    rw [counterExecN_add', ht]
    simp only [counterExecN, Function.iterate_one, counterStep, h0, hS2, hg, ↓reduceIte,
      length_searchProg, le_refl]
  · intro hg
    refine ⟨t + 3, Function.update S 1 (S 1 + 1), ?_, by omega, ?_, ?_, ?_⟩
    · rw [counterExecN_add', ht]
      have hS2' : S 2 ≠ 0 := by rw [hS2]; exact hg
      simp [counterExecN, counterStep, h0, h1, h2, hS2', Nat.add_assoc, hSz]
    · rw [Function.update_of_ne (by omega), hS0]
    · rw [Function.update_self, hS1]
    · rw [Function.update_of_ne (by omega), hSz]

-- Before the first `k` with `g x k = 0`, the run on `x` reaches the head of the loop with `k`
-- in register `1`, after at least `k` steps.
private theorem searchProg_reach (x : ℕ) : ∀ k, (∀ j < k, g x j ≠ 0) →
    ∃ t R, counterExecN (searchProg c) t (counterInit [x]) = ⟨0, R⟩ ∧ k ≤ t ∧
      R 0 = x ∧ R 1 = k ∧ R (c.bound + 3) = 0
  | 0, _ => ⟨0, fun i ↦ [x].getD i 0, rfl, le_rfl, rfl, rfl, by simp⟩
  | k + 1, h => by
    obtain ⟨t, R, ht, hkt, hR0, hR1, hRz⟩ := searchProg_reach x k fun j hj ↦ h j (by omega)
    have hne : g (R 0) (R 1) ≠ 0 := by rw [hR0, hR1]; exact h k (by omega)
    obtain ⟨t', R', ht', ht'pos, h0', h1', hz'⟩ := (searchProg_round hc R hRz).2 hne
    refine ⟨t + t', R', ?_, by omega, by rw [h0', hR0], by rw [h1', hR1], hz'⟩
    rw [counterExecN_add', ht, ht']

-- The loop halts on `x` exactly when `g x k = 0` for some `k`.
private theorem dom_counterEval_searchProg (x : ℕ) :
    (counterEval (searchProg c) [x]).Dom ↔ ∃ k, g x k = 0 := by
  classical
  rw [counterEval_dom_iff]
  constructor
  · rintro ⟨T, hT⟩
    by_contra hall
    push Not at hall
    obtain ⟨t, R, ht, hTt, -⟩ := searchProg_reach hc x T fun j _ ↦ hall j
    have h := counterExecN_eq_of_halted hT hTt
    rw [ht] at h
    rw [← h] at hT
    simp [length_searchProg] at hT
  · intro hex
    obtain ⟨t, R, ht, -, hR0, hR1, hRz⟩ :=
      searchProg_reach hc x (Nat.find hex) fun j hj ↦ Nat.find_min hex hj
    obtain ⟨t', ht'⟩ := (searchProg_round hc R hRz).1 (by rw [hR0, hR1]; exact Nat.find_spec hex)
    exact ⟨t + t', by rw [counterExecN_add', ht]; exact ht'⟩

end Loop

/-! ### The test -/

-- `0` exactly when the code numbered `(v 0).unpair.1` halts on `(v 0).unpair.2` within `v 1`
-- steps, and `1` otherwise.
private def haltTest (v : List.Vector ℕ 2) : ℕ :=
  bif (Code.evaln (v.get 1) (Denumerable.ofNat Code (v.get 0).unpair.1) (v.get 0).unpair.2).isSome
    then 0 else 1

private theorem primrec_haltTest : Nat.Primrec' haltTest := by
  apply Nat.Primrec'.of_prim
  have h0 : Primrec fun v : List.Vector ℕ 2 ↦ v.get 0 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 0)
  have h1 : Primrec fun v : List.Vector ℕ 2 ↦ v.get 1 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 1)
  exact Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair h1 ((Primrec.ofNat Code).comp
      (Primrec.fst.comp (Primrec.unpair.comp h0)))) (Primrec.snd.comp (Primrec.unpair.comp h0)))))
    (Primrec.const 0) (Primrec.const 1)

private theorem haltTest_eq_zero_iff (x k : ℕ) :
    haltTest (List.Vector.ofFn ![x, k]) = 0 ↔
      (Code.evaln k (Denumerable.ofNat Code x.unpair.1) x.unpair.2).isSome := by
  have hv0 : (List.Vector.ofFn ![x, k]).get 0 = x := by simp
  have hv1 : (List.Vector.ofFn ![x, k]).get 1 = k := by simp
  rw [haltTest, hv0, hv1]
  generalize (Code.evaln k (Denumerable.ofNat Code x.unpair.1) x.unpair.2).isSome = b
  cases b <;> simp

-- Some `k` passes the test on `x` exactly when the code numbered `x.unpair.1` halts on
-- `x.unpair.2`.
private theorem exists_haltTest_eq_zero_iff (x : ℕ) :
    (∃ k, haltTest (List.Vector.ofFn ![x, k]) = 0) ↔
      ((Denumerable.ofNat Code x.unpair.1).eval x.unpair.2).Dom := by
  simp only [haltTest_eq_zero_iff, Option.isSome_iff_exists, Part.dom_iff_mem, Code.evaln_complete]
  constructor
  · rintro ⟨k, y, hy⟩
    exact ⟨y, k, hy⟩
  · rintro ⟨y, k, hy⟩
    exact ⟨k, y, hy⟩

/-- **A counter machine with an undecidable halting problem.** There is a counter-machine
program $P$ such that no multi-stack Turing machine decides, given $x \in \mathbb{N}$, whether $P$
halts on $x$: whether its run from the initial state on $x$, with program counter $0$, register
$0$ holding $x$ and every other register holding $0$, reaches a state whose program counter is at
least the length of $P$, that is, whether the output of $P$ on $x$ is defined.

Source: D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*, AAMAS 2021, 1254–1262, proof of Theorem 4.5 (numbering of
arXiv:2102.04361v3, the version read), which reduces the halting problem of two-counter machines
from M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967.

Source's version: the halting problem of two-counter machines with a final state, each given
machine run from both counters at $0$. -/
theorem exists_not_tm2Decidable_dom_counterEval :
    ∃ prog : List CounterInstr, ¬TM2Decidable fun x : ℕ ↦ (counterEval prog [x]).Dom := by
  obtain ⟨c, hc⟩ := computes_of_primrec' primrec_haltTest ![0, 1] 2 3 (by decide) (by decide)
  have hc' : ∀ R : ℕ → ℕ, ∃ S, Exec c R S ∧
      S 2 = haltTest (List.Vector.ofFn ![R 0, R 1]) ∧ S 0 = R 0 ∧ S 1 = R 1 := by
    intro R
    have hv : (List.Vector.ofFn fun i ↦ R (![0, 1] i)) = List.Vector.ofFn ![R 0, R 1] := by
      congr 1
      funext i
      fin_cases i <;> rfl
    obtain ⟨S, hS, hS2, hSj⟩ := hc R _ (by rw [hv]; exact Part.mem_some _)
    exact ⟨S, hS, hS2, hSj 0 (by omega) (by omega), hSj 1 (by omega) (by omega)⟩
  refine ⟨searchProg c, fun h ↦ not_tm2Decidable_halts (tm2Decidable_of_manyOneReducible
    ⟨fun p ↦ Nat.pair (Encodable.encode p.1) p.2,
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).to_comp,
      fun p ↦ ?_⟩ h)⟩
  change Halts p ↔ (counterEval (searchProg c) [Nat.pair (Encodable.encode p.1) p.2]).Dom
  rw [dom_counterEval_searchProg (g := fun a b ↦ haltTest (List.Vector.ofFn ![a, b])) hc',
    exists_haltTest_eq_zero_iff, Nat.unpair_pair, Denumerable.ofNat_encode]
  rfl

end Cslib.Decidability
