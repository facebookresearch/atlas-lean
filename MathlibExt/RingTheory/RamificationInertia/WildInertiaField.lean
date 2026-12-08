/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.InertiaDecompositionFields
public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Index

/-!
# Ramification index prime to `p` and the wild inertia field

Let `L / K` be a finite Galois extension with Galois group `G`, let `A ⊆ B` be Dedekind domains
on which `G` acts as in `Ideal.ramificationIdx_eq_one_iff_le_inertiaField`, and suppose moreover
that `B` is a discrete valuation ring whose residue field has prime characteristic `p`, with
lower ramification groups `G_i = Ideal.ramificationGroup G 𝔪_B i`. Write `L_0` and `L_1` for the
fixed fields of the inertia group `G_0` and of the wild inertia group `G_1`.

For an intermediate field `E` with ring of integers `C_E` and the prime `𝔓_E` of `C_E` below
`𝔪_B`, the ramification index `e(𝔓_E | 𝔭)` is prime to `p` exactly when `E ⊆ L_1`. Together with
`Ideal.ramificationIdx_eq_one_iff_le_inertiaField` (`e(𝔓_E | 𝔭) = 1` exactly when `E ⊆ L_0`),
this says that `L_0` is the largest subextension with ramification index `1` and `L_1` the
largest with ramification index prime to `p`, the maximal tamely ramified subextension. This is
Fontaine–Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24,
2022), §1.3.1, p. 23, Remark 1.65 (a), with `L_0` and `L_1` as in Definition 1.60, p. 22.

The proof follows the source: `e(𝔓_E | 𝔭)` is the index of `G_0 ∩ H` in `G_0`, where `H` fixes
`E` (`Ideal.ramificationIdx_mul_card_inertia_subgroupOf`), and `G_1` is a normal `p`-subgroup of
`G_0` of index prime to `p` (Proposition 1.64 (1) and (3)). A normal `p`-subgroup lies in every
subgroup of index prime to `p` (`Subgroup.le_of_coprime_index_of_isPGroup`), and conversely a
subgroup containing `G_1` has index dividing `(G_0 : G_1)`.

As in `MathlibExt.RingTheory.RamificationInertia.RamificationQuotients`, the statement about
`L_1` assumes that a uniformizer `ϖ` generates `B` as an algebra over a ring `A₀` on which `G_0`
acts trivially; in the source this holds because `L / L_0` is totally ramified (proof of
Proposition 1.62, p. 22). `Ideal.adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero`
(`MathlibExt.RingTheory.DiscreteValuationRing.InertiaAdjoinUniformizer`) shows that, for finite
`G` and a finite injective local homomorphism `A₀ → B` from a discrete valuation ring `A₀` such
that `G_0` acts by `A₀`-algebra automorphisms with invariant ring `A₀`, when the residue field of
`B` is separable over that of `A₀`, every uniformizer `ϖ` satisfies `Algebra.adjoin A₀ {ϖ} = ⊤`
(the case `G₀ = G_0` of `IsDiscreteValuationRing.adjoin_uniformizer_eq_top_of_inertia_eq_top`).
Not covered: the source's setting of complete discretely valued fields with perfect residue fields,
which is replaced here by the hypotheses above (separable residue field extensions included).

## Main results

* `Subgroup.le_of_coprime_index_of_isPGroup`: a normal `p`-subgroup lies in every subgroup of
  index prime to `p`.
* `Ideal.coprime_ramificationIdx_iff_le_fixedField_ramificationGroup_one`: `e(𝔓_E | 𝔭)` is prime
  to `p` if and only if `E ⊆ L_1`.
-/

@[expose] public section

open IsLocalRing

namespace Subgroup

/-- **A normal $p$-subgroup lies in every subgroup of index prime to $p$.** Let $p$ be a prime,
$G$ a group, $N$ a normal subgroup of $G$ that is a $p$-group, and $K$ a subgroup of $G$ whose
index is prime to $p$. Then $N \le K$. Indeed $N$ acts on the finite set $G/K$, whose size is
prime to $p$, so it fixes a coset $gK$; then $g^{-1} N g \le K$, and $g^{-1} N g = N$. -/
theorem le_of_coprime_index_of_isPGroup {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {N K : Subgroup G} [hNn : N.Normal] (hN : IsPGroup p N) (hK : K.index.Coprime p) :
    N ≤ K := by
  have hK0 : K.index ≠ 0 := by
    rintro h
    rw [h, Nat.coprime_zero_left] at hK
    exact (Fact.out : p.Prime).one_lt.ne' hK
  have : K.FiniteIndex := ⟨hK0⟩
  have hndvd : ¬ p ∣ Nat.card (G ⧸ K) := fun h =>
    (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hK.symm h
  obtain ⟨q, hq⟩ := hN.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ K) hndvd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  intro x hx
  have hy : (g * x * g⁻¹)⁻¹ ∈ N := N.inv_mem (hNn.conj_mem x hx g)
  have h := hq ⟨_, hy⟩
  change (((g * x * g⁻¹)⁻¹ * g : G) : G ⧸ K) = (g : G ⧸ K) at h
  rw [QuotientGroup.eq] at h
  simpa [mul_assoc] using h

end Subgroup

namespace Ideal

/-- **Ramification index prime to $p$ and the wild inertia field.**
Let $L/K$ be a finite Galois extension with Galois group $G$. Let $A$ and $B$ be Dedekind domains
with $B$ a finite torsion-free $A$-algebra, and let $G$ act on $B$ by ring automorphisms as a
Galois group of $B$ over $A$. Suppose that $B$ is a discrete valuation ring with maximal ideal
$\mathfrak m_B$, whose residue field has prime characteristic $p$, and let
$G_i \subseteq G$ be the lower ramification groups at $\mathfrak m_B$. Let $E$ be an
intermediate field of $L/K$ and $H \le G$ the subgroup fixing $E$ pointwise; let $C$ be a
Dedekind domain with an injective ring map $C \to E$ whose image is the integral closure of $A$
in $E$, such that $B$ is a finite torsion-free $C$-algebra compatibly with $A$ and $H$ is a
Galois group of $B$ over $C$. Let $\mathfrak p$ and $\mathfrak P_E$ be maximal ideals of $A$ and
$C$ below $\mathfrak m_B$, with $\mathfrak P_E$ over $\mathfrak p$, and suppose the residue
field extensions of the primes of $B$ over $\mathfrak p$ and over $\mathfrak P_E$ are separable.
Suppose finally that a uniformizer $\varpi$ of $B$ generates $B$ as an algebra over a ring
$A_0$ on which $G_0$ acts trivially. Then the ramification index
$e(\mathfrak P_E \mid \mathfrak p)$ is prime to $p$ if and only if $E \subseteq L^{G_1}$, the
fixed field of the wild inertia group. -/
theorem coprime_ramificationIdx_iff_le_fixedField_ramificationGroup_one
    {K L : Type*} {B : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [MulSemiringAction Gal(L/K) B]
    [FaithfulSMul Gal(L/K) B]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A B]
    [IsGalois K L] [FiniteDimensional K L]
    (p : Ideal A) [p.IsMaximal]
    (E : IntermediateField K L)
    (C_E : Type*) [CommRing C_E] [IsDedekindDomain C_E] [Algebra A C_E]
    [Algebra A ↥E] [Algebra C_E ↥E] [IsIntegralClosure C_E A ↥E]
    (P_E : Ideal C_E) [P_E.IsMaximal] [P_E.LiesOver p]
    [Algebra C_E B] [IsScalarTower A C_E B]
    [Module.Finite A B] [Module.IsTorsionFree A B]
    [Module.Finite C_E B] [Module.IsTorsionFree C_E B]
    [Module.IsTorsionFree A C_E]
    [(maximalIdeal B).LiesOver p] [(maximalIdeal B).LiesOver P_E]
    [Algebra.HasSeparableResidueFieldsAt A B p]
    [Algebra.HasSeparableResidueFieldsAt C_E B P_E]
    [IsGaloisGroup Gal(L/K) A B]
    [IsGaloisGroup (↥E.fixingSubgroup) C_E B]
    {ϖ : B} (hϖ : Irreducible ϖ) {A₀ : Type*} [CommRing A₀] [Algebra A₀ B]
    [SMulCommClass (ramificationGroup Gal(L/K) (maximalIdeal B) 0) A₀ B]
    (hgen : Algebra.adjoin A₀ {ϖ} = ⊤) (q : ℕ) [Fact q.Prime]
    [CharP (IsLocalRing.ResidueField B) q] :
    (P_E.ramificationIdx A).Coprime q ↔
      E ≤ IntermediateField.fixedField (ramificationGroup Gal(L/K) (maximalIdeal B) 1) := by
  set G₀ := ramificationGroup Gal(L/K) (maximalIdeal B) 0
  set G₁ := ramificationGroup Gal(L/K) (maximalIdeal B) 1
  set H := E.fixingSubgroup
  have htower := ramificationIdx_mul_card_inertia_subgroupOf (maximalIdeal B) p E C_E P_E
  rw [← ramificationGroup_zero Gal(L/K) (maximalIdeal B)] at htower
  have hcard : Nat.card (G₀.subgroupOf H) = Nat.card (H.subgroupOf G₀) :=
    Nat.card_congr
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have he : P_E.ramificationIdx A = (H.subgroupOf G₀).index := by
    have h2 := (H.subgroupOf G₀).card_mul_index
    rw [hcard] at htower
    refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H.subgroupOf G₀)) ?_
    rw [h2, mul_comm, htower]
  rw [he, IntermediateField.le_fixedField_iff_le_fixingSubgroup]
  have hN : IsPGroup q (G₁.subgroupOf G₀) :=
    (isPGroup_ramificationGroup_one hϖ hgen q).comap_of_injective _
      (Subgroup.subtype_injective _)
  have hNidx : (G₁.subgroupOf G₀).index.Coprime q :=
    coprime_card_ramificationQuotientZero hϖ hgen q
  have h10 : G₁ ≤ G₀ := ramificationGroup_antitone Gal(L/K) _ (by norm_num)
  constructor
  · intro hK x hx
    exact Subgroup.le_of_coprime_index_of_isPGroup hN hK
      (show (⟨x, h10 hx⟩ : G₀) ∈ G₁.subgroupOf G₀ from hx)
  · intro hle
    exact Nat.Coprime.coprime_dvd_left (Subgroup.index_dvd_of_le fun x hx => hle hx) hNidx

end Ideal
