/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.IdenticalUntilBad
public import MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma

/-!
# Identical-until-bad handlers over a whole adaptive run

`IdenticalUntilBad` compares one step of two stateful oracle handlers. This file lifts it to
one adaptive `OracleComp X Y α` program run with `runState` from a common good initial state:
the two runs give the same mass to every output paired with a good final state
(`IdenticalUntilBad.runState_apply_eq_of_not_mem_bad`), end in a bad state with the same
probability (`IdenticalUntilBad.toOuterMeasure_runState_bad_eq`), and give every event of
outputs probabilities at most that common bad probability apart
(`IdenticalUntilBad.abs_toReal_toOuterMeasure_map_fst_runState_sub_le`, with
`IdenticalUntilBad.advantage_map_fst_runState_le` for Boolean outputs). The predicate imposes
no pointwise agreement on outcomes in `Bad` or on later steps; only good-to-good masses must
agree, and bad states must be absorbing for both handlers.

`fundamentalLemmaGamePlaying`, the fundamental lemma of game playing for stateful oracle
handlers, states the agreement at good final states, the event bound and the equal bad
probabilities together for an oracle program with private coins, which `runCoinsStateful`
draws before it runs the program they select. Averaging over the coins keeps the agreement at
every good final state, and the two probability statements follow from that agreement as for a
single run.

No query bound or finiteness hypothesis is needed: an `OracleComp` is an inductive program
and each handler step is a normalized `PMF`. The scope is exactly that fragment. In
particular, `OracleComp` has no operation for a program's private coins and its query and
answer types `X` and `Y` are not dependent, and nothing here is a statement about partial or
coinductive executions.

The proof first shows that a run starting in `Bad` under an absorbing handler gives mass zero
to every good final state. A query step from a good state then contributes nothing to a good
final mass through an intermediate bad state, and its good intermediate states have equal
masses and equal continuations by induction. The probability statements follow from
normalization: the good parts of the two runs agree, so the bad parts have the same total
mass and an output event can differ only in its bad part.

## References

* Mihir Bellare and Phillip Rogaway, *The Security of Triple Encryption and a Framework
  for Code-Based Game-Playing Proofs*, EUROCRYPT 2006, LNCS 4004, pp. 409–426,
  Section 2 ("The fundamental lemma").
* Victor Shoup, *Sequences of Games: A Tool for Taming Complexity in Security Proofs*,
  IACR Cryptology ePrint Archive, Report 2004/332, Lemma 1.
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, Theorem 4.7.
* Andreas Lochbihler, *CryptHOL*, Archive of Formal Proofs, 2017,
  <https://www.isa-afp.org/entries/CryptHOL.html>: in `GPV_Bisim.thy`,
  `exec_gpv_oracle_bisim_bad_full` lifts a one-query coupling with sticky bad states and
  explicit losslessness hypotheses to a whole partial, coinductive generative probabilistic
  value, and `identical_until_bad` bounds an event difference by a common bad probability.
  The statements here are the normalized `PMF` and inductive `OracleComp` fragment described
  above, proved directly by induction on the program rather than through a coupled execution.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.LazySampling

variable {σ X Y : Type*} {α : Type*} {Bad : Set σ}

/-- **Bad states stay bad for a whole run.** If every step of a handler `H` from a state in
`Bad` gives mass zero to every answer paired with a state outside `Bad`, then running any
adaptive `OracleComp X Y α` program with `runState H` from a state in `Bad` gives mass zero
to every output paired with a state outside `Bad`. No condition is imposed on steps from a
good state, and the state, query, answer and output types need not be finite. This is the
absorbing-state observation underlying the fundamental lemma of Bellare and Rogaway,
Section 2, restricted to a normalized `PMF` handler, non-dependent query and answer types,
and an inductive program with no private-coin operation. -/
theorem runState_apply_eq_zero_of_mem_bad {σ : Type*} {X : Type*} {Y : Type*} {α : Type*}
    {Bad : Set σ} {H : σ → X → PMF (Y × σ)}
    (hH : ∀ s ∈ Bad, ∀ q a t, t ∉ Bad → H s q (a, t) = 0) (c : OracleComp X Y α) :
    ∀ {s : σ}, s ∈ Bad → ∀ (x : α) {t : σ}, t ∉ Bad → runState H c s (x, t) = 0 := by
  induction c with
  | pure a =>
    intro s hs x t ht
    rw [runState, PMF.pure_apply]
    refine ite_eq_right fun h => ht ?_
    have : t = s := congrArg Prod.snd h
    exact this ▸ hs
  | liftBind q k ih =>
    intro s hs x t ht
    rw [runState, PMF.bind_apply]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    by_cases hp : p.2 ∈ Bad
    · rw [ih p.1 hp x ht, mul_zero]
    · have : H s q p = 0 := hH s hs q p.1 p.2 hp
      rw [this, zero_mul]

/-- **Whole runs agree at every good final state.** Let two stateful handlers `H₁` and `H₂`
be identical until bad, and run the same adaptive `OracleComp X Y α` program with `runState`
from a common initial state outside `Bad`. Then the two runs give equal mass to every output
`x` paired with every final state `t` outside `Bad`. The hypotheses impose no pointwise
agreement on outcomes in `Bad` or on later steps, and there is no query bound and no
finiteness hypothesis. This is the good-final-state equality underlying the fundamental lemma of
Bellare and Rogaway, Section 2, restricted to normalized `PMF` handlers, non-dependent
query and answer types, and an inductive program with no private-coin operation. -/
theorem IdenticalUntilBad.runState_apply_eq_of_not_mem_bad {H₁ H₂ : σ → X → PMF (Y × σ)}
    (h : IdenticalUntilBad Bad H₁ H₂) (c : OracleComp X Y α) :
    ∀ {s : σ}, s ∉ Bad → ∀ (x : α) {t : σ}, t ∉ Bad →
      runState H₁ c s (x, t) = runState H₂ c s (x, t) := by
  induction c with
  | pure a => intro s _ x t _; rfl
  | liftBind q k ih =>
    intro s hs x t ht
    rw [runState, runState, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p.2 ∈ Bad
    · have h₁ : runState H₁ (k p.1) p.2 (x, t) = 0 :=
        runState_apply_eq_zero_of_mem_bad
          (fun s hs q => (h.2 s hs q).1) (k p.1) hp x ht
      have h₂ : runState H₂ (k p.1) p.2 (x, t) = 0 :=
        runState_apply_eq_zero_of_mem_bad
          (fun s hs q => (h.2 s hs q).2) (k p.1) hp x ht
      rw [h₁, h₂, mul_zero, mul_zero]
    · have hstep : H₁ s q p = H₂ s q p := h.1 s hs q p.1 p.2 hp
      rw [hstep, ih p.1 hp x ht]

private theorem IdenticalUntilBad.runState_eqOn_compl {H₁ H₂ : σ → X → PMF (Y × σ)}
    (h : IdenticalUntilBad Bad H₁ H₂) (c : OracleComp X Y α) {s : σ} (hs : s ∉ Bad) :
    Set.EqOn (runState H₁ c s) (runState H₂ c s) (Prod.snd ⁻¹' Bad)ᶜ :=
  fun z hz => h.runState_apply_eq_of_not_mem_bad c hs z.1 hz

/-- **The two runs end in a bad state with the same probability.** Let two stateful handlers
`H₁` and `H₂` be identical until bad, and run the same adaptive `OracleComp X Y α` program
with `runState` from a common initial state outside `Bad`. Then the `PMF.toOuterMeasure`
probabilities, in `ℝ≥0∞`, of the event that the final state lies in `Bad` are equal for the
two runs. There is no query bound and no finiteness hypothesis. This is the common
bad-event probability in the fundamental lemma of Bellare and Rogaway, Section 2, restricted
to normalized `PMF` handlers, non-dependent query and answer types, and an inductive program
with no private-coin operation. -/
theorem IdenticalUntilBad.toOuterMeasure_runState_bad_eq {H₁ H₂ : σ → X → PMF (Y × σ)}
    (h : IdenticalUntilBad Bad H₁ H₂) (c : OracleComp X Y α) {s : σ} (hs : s ∉ Bad) :
    (runState H₁ c s).toOuterMeasure (Prod.snd ⁻¹' Bad) =
      (runState H₂ c s).toOuterMeasure (Prod.snd ⁻¹' Bad) :=
  PMF.toOuterMeasure_eq_of_eqOn_compl (h.runState_eqOn_compl c hs)

/-- **An output event differs by at most the bad probability.** Let two stateful handlers
`H₁` and `H₂` be identical until bad, run the same adaptive `OracleComp X Y α` program with
`runState` from a common initial state outside `Bad`, and let `E` be any set of outputs.
Then the absolute difference of the two output distributions' real probabilities of `E` is at
most the real probability that the `H₁` run ends in a state in `Bad`. There is no query
bound, finiteness or measurability hypothesis: probabilities of sets are read under
`PMF.toOuterMeasure`. This is the fundamental lemma of Bellare and
Rogaway, Section 2 (see also Shoup, Lemma 1, and Boneh and Shoup, Theorem 4.7), restricted
to normalized `PMF` handlers, non-dependent query and answer types, and an inductive program
with no private-coin operation. -/
theorem IdenticalUntilBad.abs_toReal_toOuterMeasure_map_fst_runState_sub_le
    {H₁ H₂ : σ → X → PMF (Y × σ)} (h : IdenticalUntilBad Bad H₁ H₂) (c : OracleComp X Y α)
    {s : σ} (hs : s ∉ Bad) (E : Set α) :
    |(((runState H₁ c s).map Prod.fst).toOuterMeasure E).toReal -
        (((runState H₂ c s).map Prod.fst).toOuterMeasure E).toReal| ≤
      ((runState H₁ c s).toOuterMeasure (Prod.snd ⁻¹' Bad)).toReal := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact PMF.abs_toReal_toOuterMeasure_sub_le_of_eqOn_compl (h.runState_eqOn_compl c hs) _

/-- **The Boolean distinguishing advantage is at most the bad probability.** Let two
stateful handlers `H₁` and `H₂` be identical until bad, and run the same adaptive
`OracleComp X Y Bool` program with `runState` from a common initial state outside `Bad`.
Then `advantage` of the two output distributions, the absolute difference of their
probabilities of outputting `true`, is at most the real probability that the `H₁` run ends
in a state in `Bad`. There is no query bound and no finiteness hypothesis. This is the
Boolean-output form of the fundamental lemma of Bellare and Rogaway, Section 2, restricted
to normalized `PMF` handlers, non-dependent query and answer types, and an inductive program
with no private-coin operation. -/
theorem IdenticalUntilBad.advantage_map_fst_runState_le {H₁ H₂ : σ → X → PMF (Y × σ)}
    (h : IdenticalUntilBad Bad H₁ H₂) (c : OracleComp X Y Bool) {s : σ} (hs : s ∉ Bad) :
    advantage ((runState H₁ c s).map Prod.fst) ((runState H₂ c s).map Prod.fst) ≤
      ((runState H₁ c s).toOuterMeasure (Prod.snd ⁻¹' Bad)).toReal := by
  have hE := h.abs_toReal_toOuterMeasure_map_fst_runState_sub_le c hs {true}
  simpa [advantage, winProb, PMF.toOuterMeasure_apply_singleton] using hE

end Cslib.Crypto.Framework.LazySampling

namespace Cslib.Crypto.Framework

/-- **Fundamental lemma of game playing for stateful oracle handlers.** Let `H₁` and `H₂`
be stateful handlers identical until bad (`LazySampling.IdenticalUntilBad`), and let `A`
be any oracle program with private coins, run from a good initial state `σ0`. Then for
every output `x` and every good final state `s`, the two runs assign the same mass to
`(x, s)`. Consequently, for every event `E` on outputs, the difference of the two
output-event probabilities is at most the probability that the first run ends in a bad
state, and the two bad-event probabilities coincide.

The state, query, answer and coin types need not be finite, and `Bad` is any set of
states.

Sources: M. Bellare and P. Rogaway, "The Security of Triple Encryption and a Framework
for Code-Based Game-Playing Proofs", Advances in Cryptology (EUROCRYPT 2006), LNCS 4004,
2006; V. Shoup, "Sequences of Games: A Tool for Taming Complexity in Security Proofs",
IACR Cryptology ePrint Archive, Report 2004/332, 2004; D. Boneh and V. Shoup,
"A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023. -/
theorem fundamentalLemmaGamePlaying {σ X Y α R : Type*} (Bad : Set σ)
    (H₁ H₂ : σ → X → PMF (Y × σ))
    (hIdent : LazySampling.IdenticalUntilBad Bad H₁ H₂) (σ0 : σ) (hσ0 : σ0 ∉ Bad)
    (coins : PMF R) (A : R → OracleComp X Y α) :
    (∀ x s, s ∉ Bad →
      (runCoinsStateful H₁ coins A σ0) (x, s) =
        (runCoinsStateful H₂ coins A σ0) (x, s)) ∧
    (∀ E : Set α,
      |((runCoinsStateful H₁ coins A σ0).toOuterMeasure {p | p.1 ∈ E}).toReal -
        ((runCoinsStateful H₂ coins A σ0).toOuterMeasure {p | p.1 ∈ E}).toReal| ≤
        ((runCoinsStateful H₁ coins A σ0).toOuterMeasure {p | p.2 ∈ Bad}).toReal) ∧
    (((runCoinsStateful H₁ coins A σ0).toOuterMeasure {p | p.2 ∈ Bad}).toReal =
      ((runCoinsStateful H₂ coins A σ0).toOuterMeasure {p | p.2 ∈ Bad}).toReal) := by
  have hgood : ∀ x s, s ∉ Bad →
      runCoinsStateful H₁ coins A σ0 (x, s) = runCoinsStateful H₂ coins A σ0 (x, s) := by
    intro x s hs
    rw [runCoinsStateful, runCoinsStateful, PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun r =>
      congrArg (coins r * ·) (hIdent.runState_apply_eq_of_not_mem_bad (A r) hσ0 x hs)
  have hEqOn : Set.EqOn (runCoinsStateful H₁ coins A σ0) (runCoinsStateful H₂ coins A σ0)
      {p : α × σ | p.2 ∈ Bad}ᶜ := fun p hp => hgood p.1 p.2 hp
  exact ⟨hgood, fun E => PMF.abs_toReal_toOuterMeasure_sub_le_of_eqOn_compl hEqOn _,
    congrArg ENNReal.toReal (PMF.toOuterMeasure_eq_of_eqOn_compl hEqOn)⟩

end Cslib.Crypto.Framework
