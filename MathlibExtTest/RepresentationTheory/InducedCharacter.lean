/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.InducedCharacter

-- Characters of representations of a subgroup are class functions.
example {G W : Type} [Group G] (S : Subgroup G) [AddCommGroup W] [Module ℚ W]
    (ρ : Representation ℚ S W) (s y : S) :
    LinearMap.trace ℚ W (ρ (s * y * s⁻¹)) = LinearMap.trace ℚ W (ρ y) :=
  Representation.InducedCharacter.trace_conj_eq ρ s y
