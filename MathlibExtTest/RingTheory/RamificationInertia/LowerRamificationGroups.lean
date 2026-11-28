/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.LowerRamificationGroups

/-!
# Tests for the lower ramification groups

Exercises for `MathlibExt.RingTheory.RamificationInertia.LowerRamificationGroups`: the
normalizations `G_{-1} = G` and `G_0 = Ideal.inertia`, the decreasing property, the test
through a generator in ideal and valuation form, the subgroup statement, and the residue
action of a group acting on a local ring.
-/

open IsLocalRing Pointwise

section Generic

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B]

-- `G_{-1}` contains every element.
example (P : Ideal B) (σ : G) : σ ∈ Ideal.ramificationGroup G P (-1) := by
  rw [Ideal.ramificationGroup_neg_one]
  exact Subgroup.mem_top σ

-- `G_0` is Mathlib's inertia subgroup.
example (P : Ideal B) (σ : G) :
    σ ∈ Ideal.ramificationGroup G P 0 ↔ ∀ b : B, σ • b - b ∈ P := by
  rw [Ideal.ramificationGroup_zero, Ideal.mem_inertia]

-- `G_2 ≤ G_1 ≤ G_0`.
example (P : Ideal B) : Ideal.ramificationGroup G P 2 ≤ Ideal.ramificationGroup G P 0 :=
  Ideal.ramificationGroup_antitone G P (by norm_num)

-- The test through a generator at index `1`: membership in `G_1` is read off `σ • x - x`.
example {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (P : Ideal B) (σ : G) :
    σ ∈ Ideal.ramificationGroup G P 1 ↔ σ • x - x ∈ P ^ 2 :=
  Ideal.mem_ramificationGroup_iff_of_adjoin_eq_top hx P 1 σ

-- The identity lies in every ramification group, by the generator test.
example {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (P : Ideal B) (i : ℤ) :
    (1 : G) ∈ Ideal.ramificationGroup G P i := by
  rw [Ideal.mem_ramificationGroup_iff_of_adjoin_eq_top hx, one_smul, sub_self]
  exact Ideal.zero_mem _

-- Ramification groups of a subgroup: an element of `H` lies in `H_i` iff it lies in `G_i`.
example (H : Subgroup G) (P : Ideal B) (i : ℤ) (h : H) :
    h ∈ Ideal.ramificationGroup H P i ↔ (h : G) ∈ Ideal.ramificationGroup G P i := by
  rw [Ideal.ramificationGroup_subgroup, Subgroup.mem_subgroupOf]

-- The higher ramification groups of `G` are those of `G_0`.
example (P : Ideal B) :
    (Ideal.ramificationGroup (Ideal.ramificationGroup G P 0) P 1).map
        (Ideal.ramificationGroup G P 0).subtype = Ideal.ramificationGroup G P 1 :=
  Ideal.map_ramificationGroup_ramificationGroup_zero P (by norm_num)

end Generic

section DVR

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B]

-- Valuation form at index `1`: `σ ∈ G_1 ↔ v_B(σ • x - x) ≥ 2`.
example {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (σ : G) :
    σ ∈ Ideal.ramificationGroup G (maximalIdeal B) 1 ↔
      (2 : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ • x - x) := by
  rw [Ideal.mem_ramificationGroup_maximalIdeal_iff_le_addVal hx]
  rfl

-- A uniformizer has valuation at least one, read through the maximal ideal.
example {ϖ : B} (hϖ : Irreducible ϖ) : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal B ϖ := by
  have h : ϖ ∈ maximalIdeal B ^ 1 := by
    rw [pow_one, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self ϖ
  simpa using (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal 1 ϖ).mp h

end DVR

section Local

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
  {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  (p : Ideal A) [(maximalIdeal B).LiesOver p]

-- Every element of `G` stabilizes the maximal ideal.
example (σ : G) : σ ∈ MulAction.stabilizer G (maximalIdeal B) := by
  rw [IsLocalRing.stabilizer_maximalIdeal]
  exact Subgroup.mem_top σ

-- An element of `G_0` acts trivially on the residue ring.
example (σ : G) (hσ : σ ∈ Ideal.ramificationGroup G (maximalIdeal B) 0) :
    IsLocalRing.residueAutHom (B := B) G p σ = 1 := by
  rw [← MonoidHom.mem_ker, IsLocalRing.ker_residueAutHom]
  exact hσ

-- For finite `G` with invariants `A`, `G ⧸ G_0` is the group of residue automorphisms.
example [Finite G] [Algebra.IsInvariant A B G] :
    Nonempty (G ⧸ Ideal.ramificationGroup G (maximalIdeal B) 0 ≃*
      ((B ⧸ maximalIdeal B) ≃ₐ[A ⧸ p] (B ⧸ maximalIdeal B))) :=
  ⟨IsLocalRing.quotientRamificationGroupZeroEquiv G p⟩

-- The class of `σ` acts on residues by `σ`.
example [Finite G] [Algebra.IsInvariant A B G] (σ : G) (b : B) :
    IsLocalRing.quotientRamificationGroupZeroEquiv G p
        (σ : G ⧸ Ideal.ramificationGroup G (maximalIdeal B) 0)
        (Ideal.Quotient.mk (maximalIdeal B) b) =
      Ideal.Quotient.mk (maximalIdeal B) (σ • b) := by
  rw [IsLocalRing.quotientRamificationGroupZeroEquiv_apply,
    IsLocalRing.residueAutHom_apply_mk]

end Local
