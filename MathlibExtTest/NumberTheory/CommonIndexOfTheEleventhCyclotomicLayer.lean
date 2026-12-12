/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommonIndexOfTheEleventhCyclotomicLayer

open NumberField MetaMathlibExt

example (K : IntermediateField ℚ (CyclotomicField 121 ℚ)) (d : Module.finrank ℚ K = 11)
    (e : (𝓞 K ⧸ Ideal.span {((3 : 𝓞 K) ^ 18)}) ≃+* (Fin 11 → ZMod (3 ^ 18)))
    (s : ∀ p : ℕ, p.Prime → p ≠ 3 → ∃ a : 𝓞 K,
      ¬p ∣ (Algebra.adjoin ℤ {a}).toSubmodule.toAddSubgroup.index) :
    Nat.setGcd (Set.range (fun a : 𝓞 K ↦
      (Algebra.adjoin ℤ {a}).toSubmodule.toAddSubgroup.index)) = 129140163 :=
  (common_index_degree_eleven_conductor_121 K d e s).1
