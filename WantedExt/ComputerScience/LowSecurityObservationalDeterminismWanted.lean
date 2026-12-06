/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.InformationFlow.LowEquivalence
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Quot

@[expose] public section

namespace Cslib.Security.InformationFlow.ObservationalDeterminism

/-- A memory trace with an inclusive finite endpoint, or no endpoint for an infinite trace.
Every trace includes state zero; padding past a finite endpoint is ignored. -/
abbrev MemoryTrace (Loc Val : Type*) := (ℕ → Loc → Val) × Option ℕ

/-- Low configuration equivalence for configurations `⟨M, e⟩` of the same program:
the stores are low equivalent and the expressions are equal. High-security input data may
vary in the stores. The general definition below also permits an observer relation on the
expression component. -/
def configurationLowEquiv {Loc Level Val Expr : Type*} [LE Level]
    (Γ : Loc → Level) (ζ : Level) (m m' : (Loc → Val) × Expr) : Prop :=
  LowEquiv Γ ζ m.1 m'.1 ∧ m.2 = m'.2

open Classical in
/-- A location's observer classes through index `i`, with consecutive equal classes collapsed. -/
noncomputable def locationPrefix {Loc Val : Type*} (lowValue : Loc → Setoid Val)
    (T : MemoryTrace Loc Val) (x : Loc) (i : ℕ) : List (Quotient (lowValue x)) :=
  ((List.range (i + 1)).map fun k => Quotient.mk (lowValue x) (T.1 k x)).destutter (· ≠ ·)

/-- Compare every pair of finite prefixes, independently at each location, up to stuttering
and prefixing. Bounds `some n` retain indices `0` through `n`; `none` admits every index.
An infinite constant tail adds no new class. Prefix direction may vary by location.
This relation need not be transitive: with equality observations, `[0, 1, 2]` and
`[0, 1, 3]` are each compatible with `[0, 1]`, but incompatible with each other.
See Zdancewic and Myers, *Observational Determinism for Concurrent Program Security*, §2.4. -/
def TracesCompatible {Loc Val : Type*} (lowValue : Loc → Setoid Val)
    (T T' : MemoryTrace Loc Val) : Prop :=
  ∀ x i j, i ≤ T.2.getD i → j ≤ T'.2.getD j →
    locationPrefix lowValue T x i <+: locationPrefix lowValue T' x j ∨
      locationPrefix lowValue T' x j <+: locationPrefix lowValue T x i

/-- **Low-security observational determinism.** The requested predicate `od` holds for an
execution relation `produces` exactly when every pair of executions from initial
configurations related by `lowConfig` has compatible memory traces at every location.
The relation `produces m T` represents `m ⇓ T` and ranges over every scheduler resolution,
including finite and infinite executions and mixed pairs. The observer level is fixed in
`lowConfig` and `lowValue`; values are compared by their observer-equivalence classes.
For configurations `⟨M, e⟩`, use `configurationLowEquiv Γ ζ` as `lowConfig`, reusing
`LowEquiv` and requiring equal expressions. For a single fixed program `e : Expr`, apply
`od` to `fun m T => m.2 = e ∧ produces m T`: both initial configurations then have expression
`e`, while their stores may differ in high-security inputs. This is the instance with input
data in stores; `lowConfig` may instead relate expressions differing only in high input data.

The second specification clause requires scheduler-refinement preservation: restricting
the execution relation while keeping both observer relations fixed preserves `od`.
No agreement on termination or common prefix direction across locations is imposed.

Source: S. Zdancewic and A. C. Myers, "Observational determinism for concurrent program
security", *Proceedings of the 16th IEEE Computer Security Foundations Workshop (CSFW 2003)*,
pp. 29–43, §§2.1, 2.3 condition (3), and 2.4.
https://www.cis.upenn.edu/~stevez/papers/ZM03.pdf -/
def_wanted lowSecurityObservationalDeterminism {Config Loc Val : Type*}
    (lowConfig : Config → Config → Prop) (lowValue : Loc → Setoid Val) :
    { od : (Config → MemoryTrace Loc Val → Prop) → Prop //
      (∀ produces, od produces ↔
        ∀ (m m' : Config) (T T' : MemoryTrace Loc Val),
          lowConfig m m' → produces m T → produces m' T' →
            TracesCompatible lowValue T T') ∧
      (∀ (produces refined : Config → MemoryTrace Loc Val → Prop),
        (∀ m T, refined m T → produces m T) → od produces → od refined) }

end Cslib.Security.InformationFlow.ObservationalDeterminism
