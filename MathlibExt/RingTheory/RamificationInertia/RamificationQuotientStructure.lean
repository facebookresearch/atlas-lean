/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Structure of the quotients of the ramification filtration

Let `B` be a discrete valuation ring with maximal ideal `𝔪_B` and residue field `k_B`, let a
group `G` act on `B` by ring automorphisms, let `G_i = Ideal.ramificationGroup G 𝔪_B i` be the
lower ramification groups, and let `ϖ` be a uniformizer generating `B` as an algebra over a ring
`A` on which `G_0` acts trivially (the hypothesis of
`Ideal.ramificationQuotientZeroHom_injective`; in the setting of Fontaine–Ouyang it holds because
`L/L_0` is totally ramified, proof of Proposition 1.62, p. 22). This file completes the structure
of the quotients `G_i / G_{i+1}` (J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois
Representations*, 2022 version (preface dated May 24, 2022), §1.3.1, p. 23, Proposition 1.64 (1)
and (2)):

* `Ideal.ramificationQuotient_mul_comm`: for `n ≥ 1`, `G_n / G_{n+1}` is commutative, since it
  embeds into the additive group `𝔪_B ^ n / 𝔪_B ^ (n + 1)`;
* `Ideal.range_ramificationQuotientZeroHom_eq_rootsOfUnity`: for finite `G`, the image of
  `θ_0 : G_0 / G_1 ↪ k_Bˣ` is exactly the group `μ_N(k_B)` of `N`-th roots of unity, where
  `N` is the order of `G_0 / G_1` (Fontaine–Ouyang, p. 23: "Im θ0 = µN (kL )");
* `Ideal.ramificationQuotient_structure`: the statement of Proposition 1.64 (1) and (2) as a
  whole, combining these with the results of
  `MathlibExt.RingTheory.RamificationInertia.RamificationQuotients`.
-/

@[expose] public section

open IsLocalRing

/-- A finite commutative group in which every element `x` satisfies `x ^ p = 1`, for a prime
`p`, is isomorphic to a product of copies of the cyclic group of order `p`. -/
private theorem exists_mulEquiv_pi_zmod_of_pow_eq_one {Q : Type*} [CommGroup Q] [Finite Q]
    (p : ℕ) [hp : Fact p.Prime] (h : ∀ x : Q, x ^ p = 1) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Q ≃* (ι → Multiplicative (ZMod p))) := by
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  have hy : (fun j => Multiplicative.ofAdd (1 : ZMod (n j))) ^ p = 1 := by
    have := congrArg e (h (e.symm fun j => Multiplicative.ofAdd (1 : ZMod (n j))))
    rwa [map_pow, MulEquiv.apply_symm_apply, map_one] at this
  have hnp : ∀ i, n i = p := by
    intro i
    have hi := congrFun hy i
    rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero_iff (ZMod (n i)) (n i)] at hi
    exact (hp.out.eq_one_or_self_of_dvd _ hi).resolve_left (hn i).ne'
  obtain rfl : n = fun _ => p := funext hnp
  exact ⟨ι, hι, ⟨e⟩⟩

namespace Ideal

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B] {ϖ : B}

/-- **`G_n / G_{n+1}` is commutative** for `n ≥ 1` (Fontaine–Ouyang, Proposition 1.64 (2),
"abelian"), for a group `G` acting on a discrete valuation ring `B` by ring automorphisms, with a
uniformizer `ϖ` generating `B` as an algebra over a ring `A` on which `G_0` acts trivially: the
quotient embeds into the additive group `𝔪_B ^ n / 𝔪_B ^ (n + 1)` through `θ_n`. -/
theorem ramificationQuotient_mul_comm (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤)
    (x y : ramificationGroup G (maximalIdeal B) n ⧸
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n)) :
    x * y = y * x :=
  ramificationQuotientHom_injective hϖ hn hgen (by rw [map_mul, map_mul, mul_comm])

/-- **The image of `θ_0` is the group of `N`-th roots of unity** (Fontaine–Ouyang, §1.3.1, p. 23:
"Im θ0 = µN (kL )"), for a finite group `G` acting on a discrete valuation ring `B` by ring
automorphisms, with a uniformizer `ϖ` generating `B` as an algebra over a ring `A` on which `G_0`
acts trivially, and `N` the order of `G_0 / G_1`: the image of the embedding
`θ_0 : G_0 / G_1 ↪ k_Bˣ` is `{ε ∈ k_Bˣ | ε ^ N = 1}`. -/
theorem range_ramificationQuotientZeroHom_eq_rootsOfUnity [Finite G] (hϖ : Irreducible ϖ)
    {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    (ramificationQuotientZeroHom (G := G) hϖ).range =
      rootsOfUnity (Nat.card (ramificationGroup G (maximalIdeal B) 0 ⧸
        (ramificationGroup G (maximalIdeal B) 1).subgroupOf
          (ramificationGroup G (maximalIdeal B) 0))) (IsLocalRing.ResidueField B) := by
  have hle : (ramificationQuotientZeroHom (G := G) hϖ).range ≤ rootsOfUnity (Nat.card
      (ramificationGroup G (maximalIdeal B) 0 ⧸ (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0))) (IsLocalRing.ResidueField B) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  have : NeZero (Nat.card (ramificationGroup G (maximalIdeal B) 0 ⧸
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0))) := ⟨Nat.card_pos.ne'⟩
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [← Nat.card_congr (MonoidHom.ofInjective
    (ramificationQuotientZeroHom_injective hϖ hgen)).toEquiv]
  exact card_rootsOfUnity _ _

/-- **Ramification quotients for a monogenic group action on a discrete valuation ring.**
(Fontaine–Ouyang, §1.3.1, p. 23, Proposition 1.64 (1) and (2)). Let a finite group `G` act on a
discrete valuation ring `B` by ring automorphisms, let the residue field `k_B` have prime
characteristic `p`, and let `ϖ` be a uniformizer generating `B` as an algebra over a ring `A` on
which `G_0` acts trivially. Then:

1. `G_0 / G_1` is cyclic of order prime to `p`, and `θ_0` maps it isomorphically onto the group
   `μ_N(k_B)` of `N`-th roots of unity of `k_B`, `N` the order of `G_0 / G_1`, a subgroup of the
   roots of unity of `k_B`;
2. for `n ≥ 1`, `G_n / G_{n+1}` is an abelian group of `p`-power order, and is isomorphic to a
   direct product of cyclic groups of order `p`. -/
theorem ramificationQuotient_structure [Finite G] (hϖ : Irreducible ϖ) {A : Type*} [CommRing A]
    [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField B) p] :
    (IsCyclic (ramificationGroup G (maximalIdeal B) 0 ⧸
        (ramificationGroup G (maximalIdeal B) 1).subgroupOf
          (ramificationGroup G (maximalIdeal B) 0)) ∧
      (Nat.card (ramificationGroup G (maximalIdeal B) 0 ⧸
        (ramificationGroup G (maximalIdeal B) 1).subgroupOf
          (ramificationGroup G (maximalIdeal B) 0))).Coprime p ∧
      Function.Injective (ramificationQuotientZeroHom (G := G) hϖ) ∧
      (ramificationQuotientZeroHom (G := G) hϖ).range =
        rootsOfUnity (Nat.card (ramificationGroup G (maximalIdeal B) 0 ⧸
          (ramificationGroup G (maximalIdeal B) 1).subgroupOf
            (ramificationGroup G (maximalIdeal B) 0))) (IsLocalRing.ResidueField B)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ x y : ramificationGroup G (maximalIdeal B) n ⧸
          (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
            (ramificationGroup G (maximalIdeal B) n), x * y = y * x) ∧
      (∃ k : ℕ, Nat.card (ramificationGroup G (maximalIdeal B) n ⧸
          (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
            (ramificationGroup G (maximalIdeal B) n)) = p ^ k) ∧
      ∃ (ι : Type) (_ : Fintype ι), Nonempty (ramificationGroup G (maximalIdeal B) n ⧸
          (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
            (ramificationGroup G (maximalIdeal B) n) ≃* (ι → Multiplicative (ZMod p))) := by
  refine ⟨⟨isCyclic_ramificationQuotientZero hϖ hgen,
    coprime_card_ramificationQuotientZero hϖ hgen p, ramificationQuotientZeroHom_injective hϖ hgen,
    range_ramificationQuotientZeroHom_eq_rootsOfUnity hϖ hgen⟩, fun n hn => ?_⟩
  let _ : CommGroup (ramificationGroup G (maximalIdeal B) n ⧸
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n)) :=
    { (inferInstance : Group _) with mul_comm := ramificationQuotient_mul_comm hϖ hn hgen }
  exact ⟨ramificationQuotient_mul_comm hϖ hn hgen,
    IsPGroup.iff_card.mp (isPGroup_ramificationQuotient hϖ hn hgen p),
    exists_mulEquiv_pi_zmod_of_pow_eq_one p (pow_eq_one_ramificationQuotient hϖ hn hgen p)⟩

end Ideal
