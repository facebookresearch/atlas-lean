/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Language
public import Mathlib.Data.List.Infix
public import Mathlib.Order.BooleanSubalgebra

@[expose] public section

namespace Cslib.LocallyTestableWanted

/-- The universe `A⁺` of nonempty words over `A`. -/
public def nonemptyWords (A : Type*) : Language A :=
  {w | w ≠ []}

/-- The languages `{x}`, `xA*`, `A*x` and `A*xA*`, for nonempty `x`.
The last form uses contiguous infixes. -/
public def localGenerators (A : Type*) : Set (Language A) :=
  {L | ∃ x : List A, x ≠ [] ∧
    (L = {x} ∨ L = {w | x <+: w} ∨ L = {w | x <:+ w} ∨ L = {w | x <:+: w})}

/-- Define the locally testable and positively locally testable predicates on languages over `A`.
The first predicate holds exactly for finite Boolean combinations of `{x}`, `xA*`, `A*x` and
`A*xA*` with `x ∈ A⁺`. The second holds exactly for finite positive Boolean combinations of the
same languages, using union and intersection without negation. Empty unions and intersections
are allowed, with values `∅` and `A⁺`. Restriction to `A⁺` makes complements relative to nonempty
words. The two closures use only finitary operations; no finiteness assumption on `A` is needed.

Source: J.-É. Pin, "Syntactic semigroups", §5.3, in G. Rozenberg and A. Salomaa (eds.),
*Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746. -/
public def_wanted locally_testable_languages (A : Type*) :
    {predicates : (Language A → Prop) × (Language A → Prop) //
      ∀ L : Language A,
        (predicates.1 L ↔
          ∃ K : Language A, K ∈ BooleanSubalgebra.closure (localGenerators A) ∧
            L = K ⊓ nonemptyWords A) ∧
        (predicates.2 L ↔
          L ∈ latticeClosure (localGenerators A ∪ {⊥, nonemptyWords A}))}

end Cslib.LocallyTestableWanted
