/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotientStructure

/-!
# Tests for the structure of the quotients of the ramification filtration

Exercises for `MathlibExt.RingTheory.RamificationInertia.RamificationQuotientStructure`: the
commutativity of `G_n / G_{n+1}`, the image of `θ_0`, and the page-level structure theorem.
-/

open IsLocalRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B] {ϖ : B}
  {A : Type*} [CommRing A] [Algebra A B]
  [SMulCommClass (Ideal.ramificationGroup G (maximalIdeal B) 0) A B]

-- `G_1 / G_2` is commutative.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (x y : Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ) ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) ((1 : ℕ) + 1)).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ))) :
    x * y = y * x :=
  Ideal.ramificationQuotient_mul_comm hϖ le_rfl hgen x y

-- Every `N`-th root of unity of the residue field is a value of `θ_0`.
example [Finite G] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (ζ : (ResidueField B)ˣ)
    (hζ : ζ ^ Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0 ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) 0)) = 1) :
    ∃ x, Ideal.ramificationQuotientZeroHom (G := G) hϖ x = ζ := by
  have h : ζ ∈ (Ideal.ramificationQuotientZeroHom (G := G) hϖ).range := by
    rw [Ideal.range_ramificationQuotientZeroHom_eq_rootsOfUnity hϖ hgen, mem_rootsOfUnity]
    exact hζ
  exact h

-- From the structure theorem: `G_1 / G_2` is a product of cyclic groups of order `p`, and
-- `G_2 / G_3` has `p`-power order.
example [Finite G] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField B) p] :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ) ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) ((1 : ℕ) + 1)).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) (1 : ℕ)) ≃*
          (ι → Multiplicative (ZMod p))) :=
  ((Ideal.ramificationQuotient_structure hϖ hgen p).2 1 le_rfl).2.2

example [Finite G] (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField B) p] :
    ∃ k : ℕ, Nat.card (Ideal.ramificationGroup G (maximalIdeal B) (2 : ℕ) ⧸
      (Ideal.ramificationGroup G (maximalIdeal B) ((2 : ℕ) + 1)).subgroupOf
        (Ideal.ramificationGroup G (maximalIdeal B) (2 : ℕ))) = p ^ k :=
  ((Ideal.ramificationQuotient_structure hϖ hgen p).2 2 (by norm_num)).2.1
