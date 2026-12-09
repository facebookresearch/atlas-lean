/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy

@[expose] public section

set_option autoImplicit false

namespace Cslib.SupInterpretationWanted

open Nat.Partrec (Code)
open Denumerable

/-- Indices of partial recursive functions bounded by `F` wherever they are defined. -/
def SupInterpretationIndices (F : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ z y, y ∈ (ofNat Code x).eval z → y ≤ F z

/-- For every total computable function `F`, the indices of partial recursive functions
bounded by `F` wherever they are defined form a Π⁰₁-complete set: the set is in Π⁰₁,
the complement of the halting set many-one reduces to it by a total computable function,
and no multi-stack machine decides membership.

Source: R. Péchoux, *Synthesis of sup-interpretations: a survey*,
Theoretical Computer Science 467:30–52 (2013), doi:10.1016/j.tcs.2012.11.003;
arXiv:1210.7136v1, Definition 2 and Theorem 4. -/
theorem_wanted sup_interpretation_pi_one_complete :
  ∀ F : ℕ → ℕ, Computable F →
    Cslib.Decidability.IsPi 1 (SupInterpretationIndices F) ∧
    ManyOneReducible (fun x ↦ ¬ Cslib.Decidability.haltingSet x)
      (SupInterpretationIndices F) ∧
    ¬ Cslib.Decidability.TM2Decidable (SupInterpretationIndices F)

end Cslib.SupInterpretationWanted
