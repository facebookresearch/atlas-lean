/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Security.InformationFlow.LocationTraceCompatibility

/-!
# Low-security observational determinism

An observer supplies a relation on initial configurations and a value setoid at each location.
All pairs of finite or infinite executions from related entries must have compatible location
traces. Finite runs are compared regardless of where they end, including runs that stop at a
stuck configuration. This transition-system formulation does not model a particular concurrent
language or assume its race freedom. Restricting scheduler choices preserves the predicate with
fixed entries and observations.

## References

* Steve Zdancewic and Andrew C. Myers, [Observational Determinism for Concurrent Program
  Security][zm2003], *Proceedings of the 16th IEEE Computer Security Foundations Workshop
  (CSFW 2003)*, 2003, pp. 29–43, §2.1 (configuration and value observations, finite and infinite
  traces), §2.3, condition (3), and §2.4 (location projections, stuttering and prefixing).

[zm2003]: https://www.cis.upenn.edu/~stevez/papers/ZM03.pdf
-/

public section

namespace Cslib.Security.InformationFlow

variable {Config Label Loc : Type*} {Val : Loc → Type*}

private def completeRun (lts : LTS Config Label) (r : ℕ → Config) : Option ℕ → Prop
  | some n => lts.FiniteRun r n
  | none => lts.OmegaRun r

variable (lts : LTS Config Label) (entry : Set Config)
  (store : Config → (x : Loc) → Val x) (lowConfig : Config → Config → Prop)
  (lowValue : (x : Loc) → Setoid (Val x))

/-- **Low-security observational determinism.** For any two runs of `lts` whose first
configurations belong to `entry` and are related by `lowConfig`, their memory traces under
`store` are `LocationTracesCompatible` at `lowValue`. Compare every pair of finite or infinite
runs, including mixed pairs. Every finite run of `n` steps contributes states `0` through `n`
inclusive, even for `n = 0` or when its endpoint is stuck; states beyond `n` are ignored. An
infinite run contributes all states, starting at `0`. Labels only witness the transitions.

At each location independently, consecutive equal `lowValue` classes contribute one observation
and the two sequences must agree through the end of the shorter collapsed sequence. No common
prefix direction across locations, termination agreement, or equality of residual program text
is required by the definition. The supplied `lowConfig` controls which initial configurations
are compared and carries no symmetry or transitivity hypothesis.

See Zdancewic and Myers, *Observational Determinism for Concurrent Program Security*, §2.1,
§2.3 condition (3), and §2.4. -/
def ObservationallyDeterministic : Prop :=
  ∀ (r s : ℕ → Config) (m n : Option ℕ),
    r 0 ∈ entry → s 0 ∈ entry → lowConfig (r 0) (s 0) →
    completeRun lts r m → completeRun lts s n →
    LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) m n

/-- **Run cases for observational determinism.** The property tests two finite runs,
a finite run against an infinite run in either order, and two infinite runs. In each case both
runs start in `entry`, the ordered pair of first configurations satisfies `lowConfig`, and the
traces are compared at each location with their respective bounds. -/
theorem observationallyDeterministic_iff :
    ObservationallyDeterministic lts entry store lowConfig lowValue ↔
      ∀ (r s : ℕ → Config), r 0 ∈ entry → s 0 ∈ entry → lowConfig (r 0) (s 0) →
        (∀ m n, lts.FiniteRun r m → lts.FiniteRun s n →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) (some m) (some n)) ∧
        (∀ m, lts.FiniteRun r m → lts.OmegaRun s →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) (some m) none) ∧
        (∀ n, lts.OmegaRun r → lts.FiniteRun s n →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) none (some n)) ∧
        (lts.OmegaRun r → lts.OmegaRun s →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) none none) := by
  constructor
  · intro h r s hr hs he
    exact ⟨fun m n hm hn => h r s (some m) (some n) hr hs he hm hn,
      fun m hm hn => h r s (some m) none hr hs he hm hn,
      fun n hm hn => h r s none (some n) hr hs he hm hn,
      fun hm hn => h r s none none hr hs he hm hn⟩
  · intro h r s m n hr hs he hm hn
    obtain ⟨hff, hfi, hif, hii⟩ := h r s hr hs he
    cases m <;> cases n
    · exact hii hm hn
    · exact hif _ hm hn
    · exact hfi _ hm hn
    · exact hff _ _ hm hn

variable {lts entry store lowConfig lowValue}

/-- **Scheduler restriction preserves observational determinism.** With the same entries,
memory projection and observer relations, removing labelled transitions preserves
observational determinism: each retained run is still a run of the original system. -/
theorem ObservationallyDeterministic.restrict {lts' : LTS Config Label}
    (h : ObservationallyDeterministic lts entry store lowConfig lowValue)
    (hstep : ∀ ⦃c a d⦄, lts'.Tr c a d → lts.Tr c a d) :
    ObservationallyDeterministic lts' entry store lowConfig lowValue := by
  have liftRun (r : ℕ → Config) (m : Option ℕ) :
      completeRun lts' r m → completeRun lts r m := by
    cases m with
    | none =>
      intro hr i
      obtain ⟨a, ha⟩ := hr i
      exact ⟨a, hstep ha⟩
    | some n =>
      intro hr i hi
      obtain ⟨a, ha⟩ := hr i hi
      exact ⟨a, hstep ha⟩
  intro r s m n hr hs he hm hn
  exact h r s m n hr hs he (liftRun r m hm) (liftRun s n hn)

/-- **Restricting the entry comparisons preserves observational determinism.** Shrinking the
entry set or strengthening the initial configuration relation preserves observational determinism
for the same transition system, memory projection and value setoids. -/
theorem ObservationallyDeterministic.mono {entry' : Set Config}
    {lowConfig' : Config → Config → Prop}
    (h : ObservationallyDeterministic lts entry store lowConfig lowValue)
    (hentry : entry' ⊆ entry) (hlow : ∀ ⦃c d⦄, lowConfig' c d → lowConfig c d) :
    ObservationallyDeterministic lts entry' store lowConfig' lowValue :=
  fun r s m n hr hs he hm hn => h r s m n (hentry hr) (hentry hs) (hlow he) hm hn

end Cslib.Security.InformationFlow
