/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Nullstellensatz

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms

/-! **Analytic Nullstellensatz.** `I(Z(𝔞)) = √𝔞` for every ideal of convergent germs at the origin
of `ℂⁿ`. -/

example {n : ℕ} (𝔞 : Ideal (holomorphicGerms n)) : vanishingIdeal (zeroSet 𝔞) = 𝔞.radical :=
  vanishingIdeal_zeroSet_eq_radical 𝔞

/-! For a prime ideal, the vanishing ideal of its zero set is the ideal itself. -/

example {n : ℕ} (𝔭 : Ideal (holomorphicGerms n)) [𝔭.IsPrime] : vanishingIdeal (zeroSet 𝔭) = 𝔭 :=
  vanishingIdeal_zeroSet_of_isPrime inferInstance

/-! If `g` vanishes wherever `f` does, then `f` divides a power of `g`. -/

example {n : ℕ} {f g : holomorphicGerms n} (hg : VanishesOn g (zeroSet (Ideal.span {f}))) :
    ∃ m : ℕ, f ∣ g ^ m := by
  obtain ⟨m, hm⟩ := exists_pow_mem_of_vanishesOn hg
  exact ⟨m, Ideal.mem_span_singleton.1 hm⟩

/-! For an irreducible germ `f`, a germ vanishing on its zero set is divisible by `f`. -/

example {n : ℕ} {f g : holomorphicGerms n} (hf : Irreducible f)
    (hg : VanishesOn g (zeroSet (Ideal.span {f}))) : f ∣ g := by
  have hprime : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime hf.ne_zero).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hf)
  have : g ∈ Ideal.span {f} := (vanishingIdeal_zeroSet_of_isPrime hprime) ▸ hg
  exact Ideal.mem_span_singleton.1 this

end MathlibExtTest.SeveralComplexVariables
