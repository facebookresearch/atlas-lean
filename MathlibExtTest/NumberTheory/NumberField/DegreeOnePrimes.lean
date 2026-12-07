/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.DegreeOnePrimes

open NumberField MetaMathlibExt.DegreeOnePrimes

-- Assuming Chebotarev, `ℚ` has places of degree one above infinitely many primes.
example (hCheb : MetaMathlibExt.UniformBoundModL.ChebotarevDensity) :
    {p : ℕ | p.Prime ∧ ∃ r : 𝓞 ℚ →+* ZMod p, Function.Surjective r}.Infinite :=
  infinite_primes_surjective hCheb ℚ

-- Some finite extension of `ℚ` inside `ℂ` splits `X^4 - 1` over its ring of integers.
example : ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ⊥ ≤ K ∧
    ∃ s : Multiset (𝓞 K), (Polynomial.X ^ 4 - 1 : Polynomial (𝓞 K)) =
      (s.map fun ζ ↦ Polynomial.X - Polynomial.C ζ).prod :=
  exists_roots_of_unity ⊥ (by norm_num)
