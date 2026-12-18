/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import CSLibExt.Computability.Circuit.CircuitClass

/-!
# Instances of range avoidance

An instance of the range avoidance problem is a circuit together with its numbers of inputs and
outputs. Restricting range avoidance to a circuit class asks that each output coordinate of the
circuit be computed by a single-output circuit of the class.

## Main definitions

* `AvoidInstance σ`: a circuit over the signature `σ` with its input and output lengths.
* `OutputsIn ι 𝒞 C`: each output coordinate of `C` is computed by a single-output circuit in `𝒞`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits

/-- A circuit together with its input and output lengths, before checking positive stretch. -/
structure AvoidInstance (σ : Signature.{0}) where
  n : ℕ
  m : ℕ
  circuit : Circuit σ n m

attribute [nolint docBlame] AvoidInstance.n AvoidInstance.m AvoidInstance.circuit

/-- Each output coordinate is computed by a single-output circuit in the given class. -/
def OutputsIn {σ : Signature.{0}} (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ)
    {n m : ℕ} (C : Circuit σ n m) : Prop :=
  ∀ j : Fin m, ∃ D : Circuit σ n 1,
    D ∈ 𝒞 n 1 ∧ D.Computes ι (single (fun x => C.eval ι x j))

end Cslib.RangeAvoidanceWanted
