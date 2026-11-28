/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients

/-!
# Tests for the quotients of the ramification filtration

Exercises for `MathlibExt.RingTheory.RamificationInertia.RamificationQuotients`: the ratio
`σ(ϖ)/ϖ`, the maps `θ_0` and `θ_n`, their independence of the uniformizer, their kernels, the
embeddings of `G_0 / G_1` and `G_n / G_{n+1}`, and the consequences for finite groups.
-/

open IsLocalRing IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B] {ϖ : B}

-- The ratio of `σ` multiplies `ϖ` to `σ • ϖ`, and is `1` for the identity.
example (hϖ : Irreducible ϖ) (σ : G) : ϖ * (uniformizerRatio hϖ σ : B) = σ • ϖ :=
  mul_uniformizerRatio hϖ σ

example (hϖ : Irreducible ϖ) : uniformizerRatio hϖ (1 : G) = 1 := by simp

-- The cocycle rule specializes, for `σ` fixing the ratio of `τ`, to multiplicativity.
example (hϖ : Irreducible ϖ) (σ τ : G)
    (h : σ • (uniformizerRatio hϖ τ : B) = uniformizerRatio hϖ τ) :
    (uniformizerRatio hϖ (σ * τ) : B) = uniformizerRatio hϖ τ * uniformizerRatio hϖ σ := by
  rw [val_uniformizerRatio_mul, h]

-- An element of `G_1` has ratio in `1 + 𝔪_B`.
example (hϖ : Irreducible ϖ) (σ : G) (hσ : σ ∈ Ideal.ramificationGroup G (maximalIdeal B) 1) :
    (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ 1 :=
  Ideal.uniformizerRatio_sub_one_mem hϖ (n := 1) hσ

-- `θ_0` sends the identity to `1` and does not depend on the uniformizer.
example (hϖ : Irreducible ϖ) :
    Ideal.ramificationGroupZeroResidueHom (G := G) hϖ 1 = 1 :=
  map_one _

example (hϖ : Irreducible ϖ) {ϖ' : B} (hϖ' : Irreducible ϖ')
    (σ : Ideal.ramificationGroup G (maximalIdeal B) 0) :
    Ideal.ramificationGroupZeroResidueHom hϖ σ = Ideal.ramificationGroupZeroResidueHom hϖ' σ := by
  rw [Ideal.ramificationGroupZeroResidueHom_eq hϖ hϖ']

-- Every element of `G_1` is in the kernel of `θ_0`.
example (hϖ : Irreducible ϖ) (σ : Ideal.ramificationGroup G (maximalIdeal B) 0)
    (hσ : (σ : G) ∈ Ideal.ramificationGroup G (maximalIdeal B) 1) :
    Ideal.ramificationGroupZeroResidueHom hϖ σ = 1 :=
  Ideal.ramificationGroup_one_subgroupOf_le_ker hϖ (Subgroup.mem_subgroupOf.mpr hσ)

-- `θ_1` does not depend on the uniformizer, and kills `G_2`.
example (hϖ : Irreducible ϖ) {ϖ' : B} (hϖ' : Irreducible ϖ') :
    Ideal.ramificationGroupGradedHom (G := G) hϖ (n := 1) le_rfl =
      Ideal.ramificationGroupGradedHom hϖ' le_rfl :=
  Ideal.ramificationGroupGradedHom_eq hϖ hϖ' le_rfl

example (hϖ : Irreducible ϖ) (σ : Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ))
    (hσ : (σ : G) • ϖ - ϖ ∈ maximalIdeal B ^ 3) :
    Ideal.ramificationGroupGradedHom hϖ le_rfl σ = 1 :=
  (Ideal.ramificationGroupGradedHom_eq_one_iff hϖ le_rfl σ).mpr hσ

section Generator

variable {A : Type*} [CommRing A] [Algebra A B]
  [SMulCommClass (Ideal.ramificationGroup G (maximalIdeal B) 0) A B]

-- With the generator hypothesis, `G_1` is read off `σ(ϖ)/ϖ ≡ 1 mod 𝔪_B`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (σ : G)
    (hσ : σ ∈ Ideal.ramificationGroup G (maximalIdeal B) 0) :
    σ ∈ Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ) ↔
      (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ 1 :=
  Ideal.mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem hϖ hgen hσ 1

-- The kernel of `θ_0` is `G_1`, and `G_0 / G_1` embeds into `k_Bˣ`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (σ : Ideal.ramificationGroup G (maximalIdeal B) 0)
    (h : Ideal.ramificationGroupZeroResidueHom hϖ σ = 1) :
    (σ : G) ∈ Ideal.ramificationGroup G (maximalIdeal B) 1 := by
  rw [← MonoidHom.mem_ker, Ideal.ker_ramificationGroupZeroResidueHom hϖ hgen] at h
  exact h

example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (Ideal.ramificationQuotientZeroHom (G := G) hϖ) :=
  Ideal.ramificationQuotientZeroHom_injective hϖ hgen

-- `G_2 / G_3` embeds into `𝔪_B ^ 2 / 𝔪_B ^ 3`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (Ideal.ramificationQuotientHom (G := G) hϖ (n := 2) (by norm_num)) :=
  Ideal.ramificationQuotientHom_injective hϖ _ hgen

-- For finite `G`: `G_0 / G_1` is cyclic of order prime to `p`, and `G_1 / G_2` is a `p`-group.
example [Finite G] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    IsCyclic (Ideal.ramificationGroup G (maximalIdeal B) 0 ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) 0)) :=
  Ideal.isCyclic_ramificationQuotientZero hϖ hgen

example [Finite G] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField B) p] :
    ¬ p ∣ Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0 ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) 0)) :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).mp
    (Ideal.coprime_card_ramificationQuotientZero hϖ hgen p).symm

example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ)
    [CharP (ResidueField B) p] :
    IsPGroup p (Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ) ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) ((1 : ℕ) + 1)).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ))) :=
  Ideal.isPGroup_ramificationQuotient hϖ le_rfl hgen p

-- The exponent bound itself: every element of `G_1 / G_2` is killed by `p`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ)
    [CharP (ResidueField B) p]
    (x : Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ) ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) ((1 : ℕ) + 1)).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ))) :
    x ^ p = 1 :=
  Ideal.pow_eq_one_ramificationQuotient hϖ le_rfl hgen p x

-- For a finite group acting faithfully, `G_1` is a `p`-group and some `G_N` is trivial.
example [Finite G] [FaithfulSMul G B] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (p : ℕ) [CharP (ResidueField B) p] :
    IsPGroup p (Ideal.ramificationGroup G (maximalIdeal B) 1) :=
  Ideal.isPGroup_ramificationGroup_one hϖ hgen p

-- `σ ∈ G_1` gives `σ ^ p ∈ G_2`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ)
    [CharP (ResidueField B) p] (σ : G) (hσ : σ ∈ Ideal.ramificationGroup G (maximalIdeal B) 1) :
    σ ^ p ∈ Ideal.ramificationGroup G (maximalIdeal B) 2 :=
  Ideal.pow_mem_ramificationGroup_succ hϖ (n := 1) le_rfl hgen p hσ

end Generator

-- For a finite residue field, `G_0 / G_1` embeds into `k_Bˣ` with no generator hypothesis.
example [Finite (ResidueField B)] (hϖ : Irreducible ϖ) :
    Function.Injective (Ideal.ramificationQuotientZeroHom (G := G) hϖ) :=
  Ideal.ramificationQuotientZeroHom_injective_of_finite hϖ

example [Finite G] [FaithfulSMul G B] :
    ∃ N : ℕ, Ideal.ramificationGroup G (maximalIdeal B) N = ⊥ :=
  Ideal.exists_ramificationGroup_eq_bot
