/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Oblivious RAM and oblivious simulation

This is an interface for the laws of completed executions, not a machine or a storage
protocol. It separates exact equality of trace laws from computational indistinguishability
of remote-storage observations. The former counts memory rounds as time, as in the remark
after Goldreich–Ostrovsky Definition 5; neither model includes request timestamps.
-/

@[expose] public section

namespace Cslib.Security.ObliviousRAM

open scoped BigOperators

/-- The finite CPU-to-memory messages `(instruction, address, value)` of a completed
execution, and its output. Local CPU state is not part of the observed trace. -/
structure RAMRun (Instruction Address Value Output : Type*) where
  messages : List (Instruction × Address × Value)
  output : Output

namespace RAMRun

variable {I A V O : Type*}

/-- Project the addresses in order, with multiplicity. Goldreich–Ostrovsky, §2.3.1,
Definition 16, in the [authors' copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf). -/
def accessPattern (r : RAMRun I A V O) : List A := r.messages.map (fun m ↦ m.2.1)

/-- The memory-exchange round count, omitting input loading and output writing.
Goldreich–Ostrovsky, §2.1.1, remark after Definition 5. -/
def rounds (r : RAMRun I A V O) : ℕ := r.messages.length

@[simp] theorem accessPattern_length (r : RAMRun I A V O) :
    r.accessPattern.length = r.rounds := List.length_map _

end RAMRun

variable {Input I A V O Oracle : Type*}

section UniformOracle

variable [Fintype Oracle] [Nonempty Oracle]

/-- Push the uniform law on complete oracle choices forward to the address trace.
The same choice `f` is fixed throughout the run, not sampled again at each access.
Goldreich–Ostrovsky, §2.3.1, Definition 17. -/
noncomputable def accessPatternLaw (R : Input → Oracle → RAMRun I A V O) (y : Input) :
    PMF (List A) :=
  (PMF.uniformFintype Oracle).map (fun f ↦ (R y f).accessPattern)

/-- The law of the address trace length. It is also the law of the number of memory
rounds under the round-count convention. Goldreich–Ostrovsky, Definitions 17–18. -/
noncomputable def roundLaw (R : Input → Oracle → RAMRun I A V O) (y : Input) : PMF ℕ :=
  (accessPatternLaw R y).map List.length

/-- An oblivious RAM has equal address trace laws on any two inputs for which the trace
length laws are equal. This is a condition on distributions, not on traces at the
same oracle choice. Goldreich–Ostrovsky, §2.3.1, Definition 18. -/
def IsObliviousRAM (R : Input → Oracle → RAMRun I A V O) : Prop :=
  ∀ y z, roundLaw R y = roundLaw R z → accessPatternLaw R y = accessPatternLaw R z

/-- An oblivious simulation computes the original output for every input and every oracle
choice, is itself oblivious, and has equal round laws whenever the original deterministic
run has the same round count. The physical and original message types need not agree.
Goldreich–Ostrovsky, §2.3.2, Definition 19, using memory rounds for time. -/
def IsObliviousSimulation {I₀ A₀ V₀ : Type*} (original : Input → RAMRun I₀ A₀ V₀ O)
    (sim : Input → Oracle → RAMRun I A V O) : Prop :=
  (∀ y f, (sim y f).output = (original y).output) ∧ IsObliviousRAM sim ∧
    ∀ y z, (original y).rounds = (original z).rounds → roundLaw sim y = roundLaw sim z

/-- In an oblivious simulation the address trace law depends only on the original machine's
round count. Goldreich–Ostrovsky, §2.3.2, consequence of Definition 19. -/
theorem IsObliviousSimulation.accessPatternLaw_eq {I₀ A₀ V₀ : Type*}
    {original : Input → RAMRun I₀ A₀ V₀ O} {sim : Input → Oracle → RAMRun I A V O}
    (h : IsObliviousSimulation original sim) {y z : Input}
    (ht : (original y).rounds = (original z).rounds) :
    accessPatternLaw sim y = accessPatternLaw sim z :=
  h.2.1 y z (h.2.2 y z ht)

/-- The expected number of memory rounds, the arithmetic mean over the nonempty finite
set of equally likely oracle choices. Goldreich–Ostrovsky, §2.3.2, Definition 20. -/
noncomputable def expectedRounds (R : Input → Oracle → RAMRun I A V O) (y : Input) : ℝ :=
  (∑ f : Oracle, ((R y f).rounds : ℝ)) / (Fintype.card Oracle : ℝ)

/-- An oblivious simulation has overhead at most `g` if on every input with original
round count `t` its expected round count is at most `g t * t`.
Goldreich–Ostrovsky, §2.3.2, Definition 20. -/
def HasOverheadAtMost {I₀ A₀ V₀ : Type*} (original : Input → RAMRun I₀ A₀ V₀ O)
    (sim : Input → Oracle → RAMRun I A V O) (g : ℕ → ℕ) : Prop :=
  IsObliviousSimulation original sim ∧
    ∀ y, expectedRounds sim y ≤ (g (original y).rounds : ℝ) * (original y).rounds

private theorem accessPatternLaw_eq_pure_of_fixed
    {R : Input → Oracle → RAMRun I A V O} {y : Input} {t : List A}
    (h : ∀ f, (R y f).accessPattern = t) : accessPatternLaw R y = PMF.pure t := by
  unfold accessPatternLaw
  have he : (fun f ↦ (R y f).accessPattern) = Function.const Oracle t := funext h
  rw [he, PMF.map_const]

/-- Suppose every simulated run has address trace `trace t`, a fixed list of length `m * t`,
where `t` is the original round count. If the simulated and original outputs agree for
every input and oracle choice, then the simulation is oblivious and has expected overhead
at most the constant `m`. This states a trace-and-cost criterion, not a storage protocol.
Goldreich–Ostrovsky, consequences of Definitions 18–20 and the cost example in §1.2. -/
theorem hasOverheadAtMost_const_of_fixedTrace {I₀ A₀ V₀ : Type*}
    {original : Input → RAMRun I₀ A₀ V₀ O} {sim : Input → Oracle → RAMRun I A V O}
    (trace : ℕ → List A) (m : ℕ) (htrace : ∀ t, (trace t).length = m * t)
    (hout : ∀ y f, (sim y f).output = (original y).output)
    (hfixed : ∀ y f, (sim y f).accessPattern = trace (original y).rounds) :
    HasOverheadAtMost original sim (fun _ ↦ m) := by
  have law (y : Input) : accessPatternLaw sim y = PMF.pure (trace (original y).rounds) :=
    accessPatternLaw_eq_pure_of_fixed (hfixed y)
  have lengthLaw (y : Input) : roundLaw sim y = PMF.pure (m * (original y).rounds) := by
    rw [roundLaw, law, PMF.pure_map, htrace]
  refine ⟨⟨hout, ?_, ?_⟩, ?_⟩
  · intro y z h
    rw [lengthLaw, lengthLaw] at h
    by_cases hm : m = 0
    · subst m
      have hz (t : ℕ) : trace t = [] := List.length_eq_zero_iff.mp (by simpa using htrace t)
      rw [law, law, hz, hz]
    · have hs : m * (original y).rounds = m * (original z).rounds := by
        by_contra hn
        have e := congrArg (fun p : PMF ℕ ↦ p (m * (original y).rounds)) h
        simp [PMF.pure_apply, hn] at e
      have ht : (original y).rounds = (original z).rounds := Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero hm) hs
      rw [law, law, ht]
  · intro y z h
    rw [lengthLaw, lengthLaw, h]
  · intro y
    have rounds (f : Oracle) : (sim y f).rounds = m * (original y).rounds := by
      rw [← RAMRun.accessPattern_length, hfixed, htrace]
    have hc : (Fintype.card Oracle : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Oracle ≠ 0)
    simp only [expectedRounds, rounds, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [mul_comm (Fintype.card Oracle : ℝ), mul_div_cancel_right₀ _ hc]

end UniformOracle

/-- A logical read of an address or a logical write of a value to an address.
Stefanov et al., §2, Definition 1, in the [authors' copy](https://people.csail.mit.edu/devadas/pubs/PathORam.pdf). -/
inductive Request (Address Block : Type*) where
  | read (address : Address)
  | write (address : Address) (value : Block)

/-- A real-valued error or advantage is negligible in the natural-number index if its
absolute value is eventually bounded by every inverse power of the positive index. -/
def IsNegligibleAdvantage (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, |a n| ≤ 1 / (n : ℝ) ^ k

/-- The probability of a Boolean observer accepting, after sampling an observation and
then the observer's answer. The observer is passed only the designated public observation. -/
noncomputable def acceptanceProbability {Obs : Type*} (law : PMF Obs)
    (observer : Obs → PMF Bool) : ℝ := ((law.bind observer) true).toReal

/-- A remote-storage execution is computationally oblivious, relative to the specified class
`efficient` of probabilistic observer families, if the distinguishing advantage for any two
families of logical request lists of equal length `n` is negligible in `n`. It must also
have a uniform negligible upper bound on failure to return the specified result, including
an explicit `none` result. Each execution law is joint in the observer's remote-access trace
and the client's answer. The observer gets only the trace, not the answer. The class of efficient
observers and the reference answers are inputs to this specification; it claims no protocol,
cryptographic assumption, or guarantee about request timing.

Source: Stefanov et al., *Path ORAM: An Extremely Simple Oblivious RAM Protocol*,
https://doi.org/10.1145/3177872; see §2, Definition 1, in the
[authors' conference copy](https://people.csail.mit.edu/devadas/pubs/PathORam.pdf). -/
def IsComputationallyOblivious {Address Block Obs Reply : Type*} [DecidableEq Reply]
    (run : List (Request Address Block) → PMF (List Obs × Option Reply))
    (spec : List (Request Address Block) → Reply)
    (efficient : (ℕ → List Obs → PMF Bool) → Prop) : Prop :=
  (∀ y z : ℕ → List (Request Address Block),
    (∀ n, (y n).length = n) → (∀ n, (z n).length = n) →
    ∀ test, efficient test → IsNegligibleAdvantage (fun n ↦
      acceptanceProbability ((run (y n)).map Prod.fst) (test n) -
        acceptanceProbability ((run (z n)).map Prod.fst) (test n))) ∧
  ∃ ε : ℕ → ℝ, IsNegligibleAdvantage ε ∧ ∀ y,
    (((run y).map (fun r ↦ decide (r.2 ≠ some (spec y)))) true).toReal ≤ ε y.length

end Cslib.Security.ObliviousRAM
