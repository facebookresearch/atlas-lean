/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Relation.Preserves

/-!
# Syntactic type soundness

For a step relation on closed programs, if each step preserves the type, faulty programs
have no type, and uniform evaluation holds for programs that cannot reach faults, then a
well-typed program cannot reach a fault and either diverges or reaches a value of its type.
Here divergence means that every finitely reachable program can step, not just that there
is an infinite execution. No determinism or terminality of values is assumed.

## References

* Andrew K. Wright and Matthias Felleisen, *A Syntactic Approach to Type Soundness*,
  Information and Computation 115(1):38–94 (1994), https://doi.org/10.1006/inco.1994.1093.
  See §1 and §4, Lemma 4.10, Main Lemma 4.11, and Theorems 4.12 and 4.14 in the
  public version (Rice Technical Report TR91-160):
  https://www.cs.rice.edu/CS/PLT/Publications/Scheme/ic94-wf.ps.gz
-/

public section

set_option autoImplicit false

universe u v

namespace Cslib.Languages.TypeSafety

open Relation (Preserves ReflTransGen)

/-- **Syntactic type soundness.** Let `Step` be a one-step relation on closed programs,
`Value` and `Faulty` predicates on those programs, and `HasType e A` the closed typing
judgment. Reachability is the reflexive-transitive closure of `Step`, and a program diverges
if every reachable program can take a step. Suppose `Step` preserves each type (subject
reduction), every program that cannot reach a fault either diverges or reaches a value
(uniform evaluation), and no faulty program has a type. Then every program of type `A`
either diverges or reaches a value of type `A`, and no program reachable from it is faulty.
In particular, it cannot evaluate to `wrong` when that outcome means reaching a faulty
program. No determinism or terminality of values is required.

Source: Wright and Felleisen, *A Syntactic Approach to Type Soundness*, §1 and §4,
Lemmas 4.10–4.11 and Theorems 4.12 and 4.14 (TR91-160). This is the argument over
an abstract language, not a formalization of the paper's particular ML evaluator. -/
theorem syntactic_type_soundness {Program : Type u} {Ty : Type v}
    (Step : Program → Program → Prop) (Value Faulty : Program → Prop)
    (HasType : Program → Ty → Prop)
    (preservation : ∀ A, Preserves Step (HasType · A))
    (uniformEvaluation : ∀ e, (∀ f, ReflTransGen Step e f → ¬ Faulty f) →
      (∀ e', ReflTransGen Step e e' → ∃ e'', Step e' e'') ∨
        ∃ v, ReflTransGen Step e v ∧ Value v)
    (faultyUntypable : ∀ {f A}, Faulty f → ¬ HasType f A)
    {e : Program} {A : Ty} (he : HasType e A) :
    ((∀ e', ReflTransGen Step e e' → ∃ e'', Step e' e'') ∨
      ∃ v, ReflTransGen Step e v ∧ Value v ∧ HasType v A) ∧
      (∀ f, ReflTransGen Step e f → ¬ Faulty f) := by
  have reachable_hasType : ∀ {e'}, ReflTransGen Step e e' → HasType e' A :=
    fun h => Relation.preserves_reflTransGen_iff.mpr (preservation A) h he
  have noFault : ∀ f, ReflTransGen Step e f → ¬ Faulty f :=
    fun _ h hf => faultyUntypable hf (reachable_hasType h)
  refine ⟨?_, noFault⟩
  exact (uniformEvaluation e noFault).imp id fun ⟨v, h, hv⟩ => ⟨v, h, hv, reachable_hasType h⟩

end Cslib.Languages.TypeSafety
