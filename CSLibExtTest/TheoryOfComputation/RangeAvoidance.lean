/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.RangeAvoidance

/-!
# Tests for range avoidance totality

Unrestricted range avoidance (`𝒞` the class of all circuits) is total on valid instances,
and the minimal-stretch case `m = n + 1` applies to a concrete one-input two-output wiring
circuit. In both cases every output coordinate is computed by a single-output circuit in the
class, obtained by selecting that coordinate.
-/

open Cslib.RangeAvoidanceWanted
open Cslib.Circuits
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

namespace CSLibExtTest.TheoryOfComputation.RangeAvoidance

/-- Every circuit's outputs lie in the unrestricted class: coordinate `j` is computed by the
single-output circuit selecting output `j`. -/
private theorem outputsIn_univ {σ : Signature.{0}} (ι : Interpretation σ Bool) {n m : ℕ}
    (C : Circuit σ n m) : OutputsIn ι (fun _ _ => Set.univ) C := by
  intro j
  refine ⟨C.comapOutputs (fun _ => j), Set.mem_univ _, ?_⟩
  intro x
  funext k
  simp

example {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I) (hstretch : I.n < I.m) :
    ∃ y : List Bool, classAvoid ι (fun _ _ => Set.univ) s y = true :=
  range_avoidance_total ι _ s I hdecode hstretch (outputsIn_univ ι I.circuit)

example {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I)
    (hI : I = ⟨1, 2, Circuit.wiring σ fun _ => 0⟩) :
    ∃ y : List Bool, classAvoid ι (fun _ _ => Set.univ) s y = true := by
  subst hI
  refine range_avoidance_total ι _ s _ hdecode ?_ (outputsIn_univ ι _)
  change (1:ℕ) < 2
  decide

end CSLibExtTest.TheoryOfComputation.RangeAvoidance
