/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotientUnits

/-!
# Tests for the embeddings of the ramification quotients into the unit filtration

Exercises for `MathlibExt.RingTheory.RamificationInertia.RamificationQuotientUnits`: the maps
`G_n → U^n / U^{n+1}` and `G_n / G_{n+1} → U^n / U^{n+1}`, their independence of the uniformizer,
their kernels, injectivity, the form of Fontaine–Ouyang's Proposition 1.64, and the compatibility
with the maps of `RamificationQuotients`.
-/

open IsLocalRing
open IsDiscreteValuationRing (principalUnitsQuotientEquiv uniformizerRatio)

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B] {ϖ : B}

-- Equality in `U^1 / U^2` is congruence modulo `𝔪_B ^ 2`.
example (u v : principalUnits B 1)
    (h : ((u : Bˣ) : B) - ((v : Bˣ) : B) ∈ maximalIdeal B ^ 2) :
    (u : principalUnits B 1 ⧸ (principalUnits B (1 + 1)).subgroupOf (principalUnits B 1)) = v :=
  (principalUnits_mk_eq_mk_iff u v).mpr h

-- The ratio of an element of `G_2` lies in `U^2`.
example (hϖ : Irreducible ϖ) (σ : G) (hσ : σ ∈ Ideal.ramificationGroup G (maximalIdeal B) 2) :
    uniformizerRatio hϖ σ ∈ principalUnits B 2 :=
  Ideal.uniformizerRatio_mem_principalUnits hϖ (n := 2) hσ

-- The map `G_0 → U^0 / U^1` sends the identity to `1`, and does not depend on the uniformizer.
example (hϖ : Irreducible ϖ) : Ideal.ramificationGroupUnitsHom (G := G) hϖ 0 1 = 1 :=
  map_one _

example (hϖ : Irreducible ϖ) {ϖ' : B} (hϖ' : Irreducible ϖ') (n : ℕ)
    (σ : Ideal.ramificationGroup G (maximalIdeal B) n) :
    Ideal.ramificationGroupUnitsHom hϖ n σ = Ideal.ramificationGroupUnitsHom hϖ' n σ := by
  rw [Ideal.ramificationGroupUnitsHom_eq hϖ hϖ']

-- An element moving `ϖ` by an element of `𝔪_B ^ 3` is in the kernel of `G_1 → U^1 / U^2`.
example (hϖ : Irreducible ϖ) (σ : Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ))
    (hσ : (σ : G) • ϖ - ϖ ∈ maximalIdeal B ^ 3) :
    Ideal.ramificationGroupUnitsHom hϖ 1 σ = 1 :=
  (Ideal.ramificationGroupUnitsHom_eq_one_iff hϖ 1 σ).mpr hσ

-- For `n ≥ 1`, composing with `U^n / U^{n+1} ≃* 𝔪_B ^ n / 𝔪_B ^ (n + 1)` gives `θ_n`.
example (hϖ : Irreducible ϖ) (x : Ideal.ramificationGroup G (maximalIdeal B) (2 : ℕ) ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) ((2 : ℕ) + 1)).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) (2 : ℕ))) :
    principalUnitsQuotientEquiv (by norm_num) (Ideal.ramificationQuotientUnitsHom hϖ 2 x) =
      Ideal.ramificationQuotientHom hϖ (by norm_num) x :=
  Ideal.principalUnitsQuotientEquiv_ramificationQuotientUnitsHom hϖ _ x

section Generator

variable {A : Type*} [CommRing A] [Algebra A B]
  [SMulCommClass (Ideal.ramificationGroup G (maximalIdeal B) 0) A B]

-- With the generator hypothesis, the kernel of `G_1 → U^1 / U^2` is `G_2`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (σ : Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ))
    (h : Ideal.ramificationGroupUnitsHom hϖ 1 σ = 1) :
    (σ : G) ∈ Ideal.ramificationGroup G (maximalIdeal B) ((1 : ℕ) + 1) := by
  rw [← MonoidHom.mem_ker, Ideal.ker_ramificationGroupUnitsHom hϖ 1 hgen] at h
  exact h

-- `G_0 / G_1` embeds into `U^0 / U^1`, and `G_3 / G_4` into `U^3 / U^4`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (Ideal.ramificationQuotientUnitsHom (G := G) hϖ 0) :=
  Ideal.ramificationQuotientUnitsHom_injective hϖ 0 hgen

example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (Ideal.ramificationQuotientUnitsHom (G := G) hϖ 3) :=
  Ideal.ramificationQuotientUnitsHom_injective hϖ 3 hgen

-- The form of Fontaine–Ouyang, Proposition 1.64, map `(1.34)`: for each `i`, an injective map
-- `G_i / G_{i+1} → U^i / U^{i+1}` sending the class of `σ` to the class of `σ(ϖ')/ϖ'` for every
-- uniformizer `ϖ'`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (i : ℕ) :
    ∃ θ : Ideal.ramificationGroup G (maximalIdeal B) i ⧸
          (Ideal.ramificationGroup G (maximalIdeal B) (i + 1)).subgroupOf
            (Ideal.ramificationGroup G (maximalIdeal B) i) →*
        principalUnits B i ⧸ (principalUnits B (i + 1)).subgroupOf (principalUnits B i),
      Function.Injective θ ∧
        ∀ {ϖ' : B} (hϖ' : Irreducible ϖ') (σ : Ideal.ramificationGroup G (maximalIdeal B) i),
          θ σ = ((⟨uniformizerRatio hϖ' (σ : G),
              Ideal.uniformizerRatio_mem_principalUnits hϖ' σ.2⟩ : principalUnits B i) :
            principalUnits B i ⧸ (principalUnits B (i + 1)).subgroupOf (principalUnits B i)) :=
  ⟨Ideal.ramificationQuotientUnitsHom hϖ i,
    Ideal.ramificationQuotientUnitsHom_injective hϖ i hgen,
    fun hϖ' σ => by
      rw [Ideal.ramificationQuotientUnitsHom_mk, Ideal.ramificationGroupUnitsHom_eq hϖ hϖ',
        Ideal.ramificationGroupUnitsHom_apply]⟩

end Generator
