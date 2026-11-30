/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Security.InformationFlow.LocationTraceCompatibility
public import CSLibExt.Security.InformationFlow.LowEquivalence

/-!
# Low-security observational determinism

An observer supplies a relation on initial configurations and a value setoid at each location.
All pairs of complete finite or infinite executions from related entries must have compatible
location traces. A supplied endpoint set determines which finite runs are complete. This
transition-system formulation does not model a particular concurrent language or assume its
race freedom. Restricting scheduler choices preserves the predicate if the entries and complete
endpoints are kept fixed.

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

private def completeRun (lts : LTS Config Label) (final : Set Config) (r : ℕ → Config) :
    Option ℕ → Prop
  | some n => lts.FiniteRun r n ∧ r n ∈ final
  | none => lts.OmegaRun r

variable (lts : LTS Config Label) (entry final : Set Config)
  (store : Config → (x : Loc) → Val x) (lowConfig : Config → Config → Prop)
  (lowValue : (x : Loc) → Setoid (Val x))

/-- **Low-security observational determinism.** For any two runs of `lts` whose first
configurations belong to `entry` and are related by `lowConfig`, their memory traces under
`store` are `LocationTracesCompatible` at `lowValue`. Compare every pair of complete finite
or infinite runs, including mixed pairs. A finite run of `n` steps is complete when its last
configuration belongs to `final`. It contributes states `0` through `n` inclusive, even for
`n = 0`; states beyond `n` are ignored. An infinite run contributes all states, starting at `0`.
Labels only witness the transitions.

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
    completeRun lts final r m → completeRun lts final s n →
    LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) m n

/-- **Run cases for observational determinism.** The property tests two complete finite runs,
a complete finite run against an infinite run in either order, and two infinite runs. In each
case both runs start in `entry`, the ordered pair of first configurations satisfies `lowConfig`,
and the traces are compared at each location with their respective bounds. -/
theorem observationallyDeterministic_iff :
    ObservationallyDeterministic lts entry final store lowConfig lowValue ↔
      ∀ (r s : ℕ → Config), r 0 ∈ entry → s 0 ∈ entry → lowConfig (r 0) (s 0) →
        (∀ m n, lts.FiniteRun r m → r m ∈ final → lts.FiniteRun s n → s n ∈ final →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) (some m) (some n)) ∧
        (∀ m, lts.FiniteRun r m → r m ∈ final → lts.OmegaRun s →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) (some m) none) ∧
        (∀ n, lts.OmegaRun r → lts.FiniteRun s n → s n ∈ final →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) none (some n)) ∧
        (lts.OmegaRun r → lts.OmegaRun s →
          LocationTracesCompatible lowValue (store ∘ r) (store ∘ s) none none) := by
  constructor
  · intro h r s hr hs he
    exact ⟨fun m n hm hmf hn hnf => h r s (some m) (some n) hr hs he ⟨hm, hmf⟩ ⟨hn, hnf⟩,
      fun m hm hmf hn => h r s (some m) none hr hs he ⟨hm, hmf⟩ hn,
      fun n hm hn hnf => h r s none (some n) hr hs he hm ⟨hn, hnf⟩,
      fun hm hn => h r s none none hr hs he hm hn⟩
  · intro h r s m n hr hs he hm hn
    obtain ⟨hff, hfi, hif, hii⟩ := h r s hr hs he
    cases m <;> cases n
    · exact hii hm hn
    · exact hif _ hm hn.1 hn.2
    · exact hfi _ hm.1 hm.2 hn
    · exact hff _ _ hm.1 hm.2 hn.1 hn.2

variable {lts entry final store lowConfig lowValue}

/-- **Scheduler restriction preserves observational determinism.** With the same entries,
complete endpoints, memory projection and observer relations, removing labelled transitions
preserves observational determinism: each retained run is still a run of the original system. -/
theorem ObservationallyDeterministic.restrict {lts' : LTS Config Label}
    (h : ObservationallyDeterministic lts entry final store lowConfig lowValue)
    (hstep : ∀ ⦃c a d⦄, lts'.Tr c a d → lts.Tr c a d) :
    ObservationallyDeterministic lts' entry final store lowConfig lowValue := by
  have liftRun (r : ℕ → Config) (m : Option ℕ) :
      completeRun lts' final r m → completeRun lts final r m := by
    cases m with
    | none =>
      intro hr i
      obtain ⟨a, ha⟩ := hr i
      exact ⟨a, hstep ha⟩
    | some n =>
      intro ⟨hr, hf⟩
      refine ⟨fun i hi => ?_, hf⟩
      obtain ⟨a, ha⟩ := hr i hi
      exact ⟨a, hstep ha⟩
  intro r s m n hr hs he hm hn
  exact h r s m n hr hs he (liftRun r m hm) (liftRun s n hn)

/-- **Combining static low-store equivalence with a control relation.** If a system is
observationally deterministic when entries are compared by `LowEquiv` on their stores at the
policy `Γ` and observer level `ℓ`, it remains so when that test is conjoined with any relation
`control` on configurations, without changing what is observed during the runs. -/
theorem ObservationallyDeterministic.of_lowEquiv {Level Value : Type*} [LE Level]
    {memory : Config → Loc → Value} {obs : Loc → Setoid Value}
    {Γ : Loc → Level} {ℓ : Level} (control : Config → Config → Prop)
    (h : ObservationallyDeterministic lts entry final memory
      (fun c d => LowEquiv Γ ℓ (memory c) (memory d)) obs) :
    ObservationallyDeterministic lts entry final memory
      (fun c d => LowEquiv Γ ℓ (memory c) (memory d) ∧ control c d) obs :=
  fun r s m n hr hs he hm hn => h r s m n hr hs he.1 hm hn

end Cslib.Security.InformationFlow
