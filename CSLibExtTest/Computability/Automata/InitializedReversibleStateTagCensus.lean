/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.InitializedReversibleStateTagCensus
public meta import CSLibExt.Computability.Automata.InitializedReversibleStateTagCensus

open StateTags
example : Realizes (id : Bool → Bool) false (fun _ => false) := ⟨Equiv.refl _,fun _ => rfl⟩
