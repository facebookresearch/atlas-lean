/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.SemilocalRadical

/-!
# Tests for the Jacobson radical of a semilocal subring of $\mathbb{Q}$ and Lemma 17
-/

set_option autoImplicit false

@[expose] public section

namespace SemilocalRadicalTest

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The set $\Delta = \{2, 3\}$. -/
abbrev Δ₂₃ : Set Nat.Primes := {⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩}

/-- The prime $3$. -/
abbrev p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- $6 \in 2\mathbb{Z}_{(2)} \cap 3\mathbb{Z}_{(3)}$. -/
theorem six_mem_idealAtPrimes : (6 : ℚ) ∈ Rat.idealAtPrimes Δ₂₃ := by
  intro p hp
  rcases hp with rfl | rfl
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact_mod_cast (padicNorm.int_lt_one_iff (p := 2) 6).2 (by decide)
  · exact_mod_cast (padicNorm.int_lt_one_iff (p := 3) 6).2 (by decide)

/-- $6$ lies in the Jacobson radical of $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}$. -/
example : (⟨6, Rat.idealAtPrimes_subset_integralAtPrimes _ six_mem_idealAtPrimes⟩ :
    Rat.integralAtPrimesSubring Δ₂₃) ∈
      Ideal.jacobson (⊥ : Ideal (Rat.integralAtPrimesSubring Δ₂₃)) :=
  (Rat.mem_jacobson_integralAtPrimesSubring_iff Δ₂₃ ⟨_, Or.inl rfl⟩ _).2 six_mem_idealAtPrimes

/-- $1$ is not in the Jacobson radical of $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}$. -/
example : (1 : Rat.integralAtPrimesSubring Δ₂₃) ∉
    Ideal.jacobson (⊥ : Ideal (Rat.integralAtPrimesSubring Δ₂₃)) := by
  rw [Rat.mem_jacobson_integralAtPrimesSubring_iff Δ₂₃ ⟨_, Or.inl rfl⟩]
  intro h
  have := h ⟨3, Nat.prime_three⟩ (Or.inr rfl)
  simp at this

/-- $1/6$ is not in $\tilde R$ for $R = \mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}$: its inverse $6$ is
in $J(R)$. -/
example : (1 / 6 : ℚ) ∉ {x : ℚ | ∀ y ∈ Rat.idealAtPrimes Δ₂₃, x * y ≠ 1} :=
  fun h => h 6 six_mem_idealAtPrimes (by norm_num)

/-- Every integer lies in $\tilde R = \mathbb{Z}_{(3)}$ for $R = \mathbb{Z}_{(3)}$. -/
example (m : ℤ) : (m : ℚ) ∈
    {x : ℚ | ∀ y ∈ Rat.idealAtPrimes {p₃}, x * y ≠ 1} := by
  rw [Rat.setOf_forall_mul_ne_one_eq_integralAtPrimes_singleton]
  exact Rat.intCast_mem_integralAtPrimes _ m

/-- The same with the Jacobson radical of $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}$: integers are
in $\tilde R = \mathbb{Z}_{(2)} \cup \mathbb{Z}_{(3)}$. -/
example (m : ℤ) : (m : ℚ) ∈ {x : ℚ | ¬∃ y ∈ ((↑) : Rat.integralAtPrimesSubring Δ₂₃ → ℚ) ''
    (Ideal.jacobson (⊥ : Ideal (Rat.integralAtPrimesSubring Δ₂₃)) :
      Set (Rat.integralAtPrimesSubring Δ₂₃)), x * y = 1} := by
  rw [Rat.setOf_not_exists_mem_jacobson_mul_eq_one_eq_iUnion ⟨_, Or.inl rfl⟩]
  exact Set.mem_biUnion (Or.inl rfl) (Rat.intCast_mem_integralAtPrimes _ m)

/-- With $J = \mathbb{Q}$ (Diophantine), the set of $x$ with an inverse in $J$ is Diophantine. -/
example : MetaMathlibExt.IsDiophantineSet (RingHom.id ℚ)
    {x : ℚ | ¬∃ y ∈ (Set.univ : Set ℚ), x * y = 1}ᶜ := by
  refine MetaMathlibExt.isDiophantineSet_compl_setOf_not_exists_mul_eq_one _ ?_
  have := MetaMathlibExt.isDiophantine_univ (RingHom.id ℚ) 1
  simpa [MetaMathlibExt.IsDiophantineSet] using this

#check @MetaMathlibExt.isDiophantineSet_compl_setOf_not_exists_mul_eq_one
#check @Rat.isDiophantineSet_compl_setOf_not_exists_mem_jacobson_mul_eq_one
#check @Rat.isUnit_integralAtPrimesSubring_iff
#check @Rat.mem_jacobson_integralAtPrimesSubring_iff
#check @Rat.image_jacobson_integralAtPrimesSubring
#check @Rat.setOf_forall_mul_ne_one_eq_iUnion
#check @Rat.setOf_not_exists_mem_jacobson_mul_eq_one_eq_iUnion
#check @Rat.setOf_forall_mul_ne_one_eq_integralAtPrimes_singleton
#check @Rat.setOf_not_exists_mem_jacobson_mul_eq_one_singleton

end SemilocalRadicalTest
