/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.LowerRamificationGroups

/-!
# The function `i_G`

Let `B` be a discrete valuation ring with normalized additive valuation `v_B = addVal B`, let a
group `G` act on `B` by ring automorphisms, and let `x : B`. The function
`IsDiscreteValuationRing.iG x : G → ℕ∞` is `σ ↦ v_B(σ • x - x)`. This is (1.37) of J.-M. Fontaine
and Y. Ouyang, *Theory of p-adic Galois Representations*, for `L / K` a finite Galois extension of
local fields, `G = Gal(L / K)` acting on `B = 𝒪_L` and `x` a generator of `𝒪_L` as an
`𝒪_K`-algebra.

When `G` fixes the image of a commutative ring `A` and `x` generates `B` as an `A`-algebra:

* `IsDiscreteValuationRing.iG_one`: `i_G(1) = ∞`;
* `IsDiscreteValuationRing.le_iG_iff_mem_ramificationGroup`: `i_G(σ) ≥ i + 1` if and only if
  `σ ∈ G_i`, for every integer `i ≥ -1`;
* `IsDiscreteValuationRing.iG_eq_iInf` and `IsDiscreteValuationRing.iG_eq_iG`: `i_G(σ)` is the
  least `v_B(σ • b - b)` over `b : B`, so it does not depend on the generator `x`;
* `IsDiscreteValuationRing.iG_conj`: `i_G(τ σ τ⁻¹) = i_G(σ)`;
* `IsDiscreteValuationRing.min_iG_le_iG_mul`: `i_G(σ τ) ≥ min (i_G(σ)) (i_G(τ))`.

For every `x : B`, `i_G(σ⁻¹) = i_G(σ)` (`IsDiscreteValuationRing.iG_inv`).

The property `i_G(σ) ≥ 0` holds by the type `ℕ∞`. The lemma
`IsDiscreteValuationRing.addVal_smul` (`G` preserves `v_B`) is used throughout.

## Scope

The setting is a discrete valuation ring with a group action and a generator over a ring fixed by
the group; the page's setting (a finite Galois extension of complete discretely valued fields with
perfect residue fields of characteristic `p`) is one instance. The existence of a generator is not
part of this file.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.1,
  p. 22 (the generator `x`); §1.3.3, p. 25, the function `i_G` (1.37) and its properties
  (i)–(iv).
-/

@[expose] public section

open IsLocalRing Pointwise

namespace IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B]

/-- A group acting on a discrete valuation ring `B` by ring automorphisms preserves the
normalized additive valuation: `addVal B (σ • y) = addVal B y`. -/
theorem addVal_smul (σ : G) (y : B) : addVal B (σ • y) = addVal B y := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [← mem_maximalIdeal_pow_iff_le_addVal, ← mem_maximalIdeal_pow_iff_le_addVal,
    ← smul_maximalIdeal_pow σ n, Ideal.smul_mem_pointwise_smul_iff, smul_maximalIdeal_pow]

variable (x : B)

/-- **The function `i_G`** (Fontaine–Ouyang, (1.37)). For a group `G` acting on a discrete
valuation ring `B` by ring automorphisms and `x : B`, `iG x σ` is the normalized additive valuation
`v_B(σ • x - x) ∈ ℕ∞` of `σ • x - x`. The source takes `x` a generator of `𝒪_L` as an
`𝒪_K`-algebra. -/
noncomputable def iG (σ : G) : ℕ∞ :=
  addVal B (σ • x - x)

theorem iG_def (σ : G) : iG x σ = addVal B (σ • x - x) := rfl

/-- `i_G(1) = ∞` (Fontaine–Ouyang, (1.37), property (i)). -/
@[simp]
theorem iG_one : iG x (1 : G) = ⊤ := by
  rw [iG_def, one_smul, sub_self, addVal_zero]

variable {x}

/-- **`i_G` and the ramification groups** (Fontaine–Ouyang, (1.37), property (ii)). Let `G` act
on the discrete valuation ring `B` fixing the image of a commutative ring `A`, and let `x`
generate `B` as an `A`-algebra. For every integer `i ≥ -1` and `σ : G`, `i_G(σ) ≥ i + 1` if and
only if `σ` lies in the `i`-th lower ramification group `G_i` at the maximal ideal. The statement
is written with the exponent `(i + 1).toNat`, which is `i + 1` for `i ≥ -1`. -/
theorem le_iG_iff_mem_ramificationGroup {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass G A B] (hx : Algebra.adjoin A {x} = ⊤) (i : ℤ) (σ : G) :
    ((i + 1).toNat : ℕ∞) ≤ iG x σ ↔ σ ∈ Ideal.ramificationGroup G (maximalIdeal B) i :=
  (Ideal.mem_ramificationGroup_maximalIdeal_iff_le_addVal hx i σ).symm

/-- Let `G` act on the discrete valuation ring `B` fixing the image of a commutative ring `A`,
and let `x` generate `B` as an `A`-algebra. Then `i_G(σ) ≤ v_B(σ • b - b)` for every `b : B`. -/
theorem iG_le_addVal {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    (hx : Algebra.adjoin A {x} = ⊤) (σ : G) (b : B) : iG x σ ≤ addVal B (σ • b - b) := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [iG_def, ← mem_maximalIdeal_pow_iff_le_addVal] at hn
  rw [← mem_maximalIdeal_pow_iff_le_addVal]
  exact (Ideal.forall_smul_sub_mem_iff_of_adjoin_eq_top hx _ σ).mpr hn b

/-- **`i_G` as a minimum** (Fontaine–Ouyang, §1.3.3, the independence of `x` in (1.37)). Let `G`
act on the discrete valuation ring `B` fixing the image of a commutative ring `A`, and let `x`
generate `B` as an `A`-algebra. Then `i_G(σ)` is the infimum of `v_B(σ • b - b)` over `b : B`. -/
theorem iG_eq_iInf {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    (hx : Algebra.adjoin A {x} = ⊤) (σ : G) : iG x σ = ⨅ b : B, addVal B (σ • b - b) :=
  le_antisymm (le_iInf (iG_le_addVal hx σ)) (iInf_le _ x)

/-- **`i_G` does not depend on the generator.** Let `G` act on the discrete valuation ring `B`
fixing the image of a commutative ring `A`, and let `x` and `y` both generate `B` as an
`A`-algebra. Then `i_G` computed with `x` and with `y` agree. -/
theorem iG_eq_iG {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] {y : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (σ : G) :
    iG x σ = iG y σ := by
  rw [iG_eq_iInf hx, iG_eq_iInf hy]

/-- **`i_G` is a class function** (Fontaine–Ouyang, (1.37), property (iii)). Let `G` act on the
discrete valuation ring `B` fixing the image of a commutative ring `A`, and let `x` generate `B`
as an `A`-algebra. Then `i_G(τ σ τ⁻¹) = i_G(σ)` for all `σ τ : G`. -/
theorem iG_conj {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    (hx : Algebra.adjoin A {x} = ⊤) (σ τ : G) : iG x (τ * σ * τ⁻¹) = iG x σ := by
  have key : ∀ σ τ : G, iG x σ ≤ iG x (τ * σ * τ⁻¹) := fun σ τ => by
    have e : (τ * σ * τ⁻¹) • x - x = τ • (σ • (τ⁻¹ • x) - τ⁻¹ • x) := by
      rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
    simp only [iG_def]
    rw [e, addVal_smul]
    exact iG_le_addVal hx σ _
  refine le_antisymm ?_ (key σ τ)
  have := key (τ * σ * τ⁻¹) τ⁻¹
  rwa [inv_inv, show τ⁻¹ * (τ * σ * τ⁻¹) * τ = σ by group] at this

/-- **`i_G` of a product** (Fontaine–Ouyang, (1.37), property (iv)). For a group `G` acting on the
discrete valuation ring `B` and `x : B`, `min (i_G(σ)) (i_G(τ)) ≤ i_G(σ τ)`. -/
theorem min_iG_le_iG_mul (x : B) (σ τ : G) : min (iG x σ) (iG x τ) ≤ iG x (σ * τ) := by
  have e : (σ * τ) • x - x = σ • (τ • x - x) + (σ • x - x) := by
    rw [mul_smul, smul_sub]
    ring
  simp only [iG_def]
  rw [e, min_comm]
  calc min (addVal B (τ • x - x)) (addVal B (σ • x - x))
      = min (addVal B (σ • (τ • x - x))) (addVal B (σ • x - x)) := by rw [addVal_smul]
    _ ≤ _ := addVal_add

/-- **`i_G` of an inverse.** For a group `G` acting on a discrete valuation ring `B` by ring
automorphisms and `x : B`, `i_G(σ⁻¹) = i_G(σ)` for every `σ : G`. -/
theorem iG_inv (x : B) (σ : G) : iG x σ⁻¹ = iG x σ := by
  have e : σ⁻¹ • x - x = -(σ⁻¹ • (σ • x - x)) := by
    rw [smul_sub, inv_smul_smul, neg_sub]
  rw [iG_def, iG_def, e, (addVal B).map_neg, addVal_smul]

end IsDiscreteValuationRing
