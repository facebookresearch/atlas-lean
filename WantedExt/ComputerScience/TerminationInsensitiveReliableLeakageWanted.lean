/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.InformationFlow.OutputNoninterference
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.Range
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace Cslib.Security.InformationFlow

open Filter

/-- Knowledge restricted to natural-number secrets representable in `N` bits. -/
def boundedOutputKnowledge {Cmd Low Out : Type*} (lts : LTS (Cmd × (Low × ℕ)) Out)
    (c : Cmd) (low : Low) (N : ℕ) (obs : List Out × Bool) : Set ℕ :=
  outputKnowledge lts c low obs ∩ Set.Iio (2 ^ N)

/-- Number of observed outputs, including the no-further-output marker when present. -/
def outputObservationLength {Out : Type*} (obs : List Out × Bool) : ℕ :=
  obs.1.length + obs.2.toNat

/-- Every `N`-bit secret has a possible observation within budget `t N` that identifies it
among `N`-bit secrets. The public input `L N` and budget depend only on the secret size.
Singleton knowledge ensures that the observation is possible; marked and unmarked observations
are both allowed. -/
def LeaksReliably {Cmd Low Out : Type*} (lts : LTS (Cmd × (Low × ℕ)) Out) (c : Cmd)
    (L : ℕ → Low) (t : ℕ → ℕ) : Prop :=
  ∀ (N H : ℕ), H < 2 ^ N → ∃ obs : List Out × Bool,
    outputObservationLength obs ≤ t N ∧ boundedOutputKnowledge lts c (L N) N obs = {H}

theorem bruteForceOutputLTS_subsingleton (q : ℕ × (Unit × ℕ)) :
    Set.Subsingleton {p : ℕ × (ℕ × (Unit × ℕ)) |
      (fun q o q' => q.1 ≤ q.2.2 ∧ o = q.1 ∧ q' = (q.1 + 1, q.2)) q p.1 p.2} := by
  intro a ha b hb
  exact Prod.ext (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)

/-- The output behavior of brute-force program 2 of Askarov, Hunt, Sabelfeld and Sands (2008).
From initial counter `0`, emit `i` and advance to `i + 1` while `i ≤ H`, preserving memory.
After emitting `H`, there are no further output transitions. The source's silent divergence is
represented by a terminal configuration in this output-only model. -/
def bruteForceOutputLTS :
    {lts : LTS (ℕ × (Unit × ℕ)) ℕ //
      ∀ q, Set.Subsingleton {p : ℕ × (ℕ × (Unit × ℕ)) | lts.Tr q p.1 p.2}} :=
  ⟨⟨fun q o q' => q.1 ≤ q.2.2 ∧ o = q.1 ∧ q' = (q.1 + 1, q.2)⟩,
    bruteForceOutputLTS_subsingleton⟩

/-- **Termination-insensitive noninterference cannot leak reliably in polynomial time.**
For a fixed command in a system with at most one outgoing label–successor pair per configuration,
if termination-insensitive noninterference holds and the attacker reliably identifies every
`N`-bit secret, its observation budget is at least `2 ^ N - 1` for every `N`. Consequently,
the budgets are not eventually bounded above by any polynomial with natural coefficients.

The exponential order is attained by `bruteForceOutputLTS`, with natural-number counter,
secret and output, initial counter `0`, public input `L N = ()`, and budget `t N = 2 ^ N`.
This program satisfies termination-insensitive noninterference and leaks reliably: for
`H < 2 ^ N - 1`, the marked trace `[0, …, H]` identifies `H` and has length `H + 2`;
for `H = 2 ^ N - 1`, the unmarked trace `[0, …, H]` identifies the largest bounded secret
and has length `2 ^ N`. Observation length counts the no-further-output marker. Terminal
configurations retain the prerequisite's abstraction of termination and stuckness; the source's
silent divergence is represented only by the absence of further output transitions.

Source: Aslan Askarov, Sebastian Hunt, Andrei Sabelfeld and David Sands,
*Termination-Insensitive Noninterference Leaks More Than Just a Bit*, ESORICS 2008,
§4, Definitions 6–10, Lemma 2, Proposition 1 and Theorem 2. Brute-force attainment follows
§1, program 2, and §3, Theorem 1 and the typing of program 2; marker counting follows
§4, Definition 9 and Figure 4(b): https://www.cse.chalmers.se/~andrei/esorics08.pdf. -/
theorem_wanted terminationInsensitiveNoninterference_reliableLeakage_lowerBound
    {Cmd Low Out : Type*}
    (lts : {lts : LTS (Cmd × (Low × ℕ)) Out //
      ∀ q, Set.Subsingleton {p : Out × (Cmd × (Low × ℕ)) | lts.Tr q p.1 p.2}})
    (c : Cmd) (L : ℕ → Low) (t : ℕ → ℕ) :
    ((TerminationInsensitiveNoninterference lts c ∧ LeaksReliably lts.val c L t) →
      (∀ N : ℕ, 2 ^ N - 1 ≤ t N) ∧
        (∀ p : Polynomial ℕ, ¬ (∀ᶠ N : ℕ in atTop, t N ≤ p.eval N))) ∧
      (TerminationInsensitiveNoninterference bruteForceOutputLTS 0 ∧
        LeaksReliably bruteForceOutputLTS.val 0 (fun _ => ()) (fun N => 2 ^ N) ∧
        ∀ (N H : ℕ), H < 2 ^ N →
          (H < 2 ^ N - 1 →
            boundedOutputKnowledge bruteForceOutputLTS.val 0 () N
                (List.range (H + 1), true) = {H} ∧
              outputObservationLength (List.range (H + 1), true) = H + 2 ∧
              H + 2 ≤ 2 ^ N) ∧
          (H = 2 ^ N - 1 →
            boundedOutputKnowledge bruteForceOutputLTS.val 0 () N
                (List.range (H + 1), false) = {H} ∧
              outputObservationLength (List.range (H + 1), false) = 2 ^ N))

end Cslib.Security.InformationFlow
