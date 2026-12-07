/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Circuit.Basic
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.DependsOn
public import CSLibExt.TheoryOfComputation.RangeAvoidance

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits Cslib.SearchProblemsWanted
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- Avoid is the unrestricted instance of `classAvoid`. -/
noncomputable def avoid {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] : SearchRel :=
  classAvoid ι (fun _ _ => Set.univ)

/-- For a fixed `k`, each output of an `NC⁰_k` circuit depends semantically on at most `k`
input coordinates. The supporting set is chosen separately for each output. -/
def nc0Class {σ : Signature.{0}} (ι : Interpretation σ Bool) (k : ℕ) : CircuitClass σ :=
  fun n m => { C | ∀ j : Fin m, ∃ S : Finset (Fin n),
    S.card ≤ k ∧ DependsOn (fun x => C.eval ι x j) (S : Set (Fin n)) }

end Cslib.RangeAvoidanceWanted
