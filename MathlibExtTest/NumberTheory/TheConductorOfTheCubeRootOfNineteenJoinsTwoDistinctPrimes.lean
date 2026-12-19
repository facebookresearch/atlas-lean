/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheConductorOfTheCubeRootOfNineteenJoinsTwoDistinctPrimes

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K)
    (A : a ^ 2 = 3 * b - a - 1) (B : b ^ 2 = 4 + 2 * a + b) (C : a * b = 6 + b)
    (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) :
    (conductor ℤ a).absNorm = 9 ∧ ¬(conductor ℤ a).IsPrincipal := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n,np,_⟩ :=
    the_conductor_of_the_cube_root_of_nineteen_joins_two_distinct_primes a b A B C e E
  exact ⟨n,np⟩
