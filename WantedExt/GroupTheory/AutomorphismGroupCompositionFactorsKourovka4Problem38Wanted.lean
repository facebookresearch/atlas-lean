/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Automorphism groups of class-two groups of prime exponent (Kourovka Notebook Problem 4.38)

Kourovka Notebook, Archive of Solved Problems, Problem 4.38 (V. D. Mazurov): classify the
composition factors of automorphism groups of finite (nilpotent of class `2`) groups of prime
exponent.

This module re-exports the proved statement from
`MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38`, along with its
other imports `Mathlib.GroupTheory.Nilpotent` and
`WantedExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57Wanted`.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import WantedExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57Wanted
public import MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.38 (V. D.
Mazurov). UnsolvedMath record UM-00700246 (`KOU-4.38`), dataset ulamai/UnsolvedMath v1.8.0.

The answer recorded in the Archive, "any finite simple group can be such a composition factor", is
stated: every finite simple group `S` is a composition factor of `Aut(G)` for some finite group `G`
of prime exponent `p` (`g^p = 1`) and nilpotency class exactly `2` (`γ₃(G) = 1 ≠ γ₂(G)`, Mathlib's
`lowerCentralSeries` indexed from `γ₁ = ⊤`). A composition factor of a finite group `Q` is a simple
homomorphic image of a subnormal subgroup of `Q` (`IsCompositionFactor` of the Kourovka 11.57 entry,
reused here); the prime may depend on `S`.
-/
