/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.RiceApplications
public import Mathlib.Computability.Reduce

@[expose] public section

set_option autoImplicit false

namespace Cslib.EmptinessCompleteWanted

open Cslib.Decidability
open Nat.Partrec (Code)

/-- The indices of programs that halt on no input, using the standard bijective
numbering of partial recursive codes, as in `Cslib.Decidability.haltingSet`. -/
def emptinessIndexSet (e : ℕ) : Prop :=
  EmptyCode (Denumerable.ofNat Code e)

/-- **The emptiness index set is Π⁰₁-complete under many-one reductions.** It is
in `IsPi 1`, is co-recursively enumerable, and every `IsPi 1` predicate on the
natural numbers reduces to it by a total computable function.

Source: Arnold W. Miller, *Lecture Notes in Computability Theory*,
December 3, 2008, Section 40, Proposition 40.1. -/
theorem_wanted emptiness_complete :
  IsPi 1 emptinessIndexSet ∧
    TM2CoRecognizable emptinessIndexSet ∧
    ∀ B : ℕ → Prop, IsPi 1 B → ManyOneReducible B emptinessIndexSet

end Cslib.EmptinessCompleteWanted
