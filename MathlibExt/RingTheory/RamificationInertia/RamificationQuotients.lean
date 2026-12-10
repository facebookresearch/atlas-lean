/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.LowerRamificationGroups
public import MathlibExt.RingTheory.RamificationInertia.TameInertiaCharacter
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Quotients of the ramification filtration

Let `B` be a discrete valuation ring with maximal ideal `𝔪_B` and residue field `k_B`, let a
group `G` act on `B` by ring automorphisms, and let `G_i = Ideal.ramificationGroup G 𝔪_B i` be the
lower ramification groups. For a uniformizer `ϖ` and `σ : G`, the element `σ • ϖ` is again a
uniformizer, so `σ • ϖ = ϖ * u` for a unique unit `u = uniformizerRatio hϖ σ`, the ratio
`σ(ϖ)/ϖ`.

This file builds the maps `σ ↦ σ(ϖ)/ϖ` of Fontaine–Ouyang, *Theory of p-adic Galois
Representations*, §1.3.1, p. 23, Proposition 1.64, the map `(1.34)`, with the targets of
Proposition 1.63 already substituted:

* `θ_0 : G_0 →* k_Bˣ`, `σ ↦ σ(ϖ)/ϖ mod 𝔪_B`;
* `θ_n : G_n →* 𝔪_B ^ n / 𝔪_B ^ (n + 1)` for `n ≥ 1`, `σ ↦ σ(ϖ)/ϖ - 1 mod 𝔪_B ^ (n + 1)`, into
  the additive group (written multiplicatively), in Mathlib's form
  `↥(𝔪_B ^ n) ⧸ (𝔪_B • ⊤ : Submodule B ↥(𝔪_B ^ n))` of `𝔪_B ^ n / 𝔪_B ^ (n + 1)`.

Both are group homomorphisms, do not depend on the uniformizer, and contain `G_{n+1}` in their
kernel, with no further hypothesis. Their kernel is exactly `G_{n+1}` when `ϖ` generates `B` as an
algebra over a ring `A` fixed by `G_0` (Fontaine–Ouyang, Proposition 1.62 and its proof: after
replacing `G` by `G_0` the extension is totally ramified and `ϖ` generates `𝒪_L` over `𝒪_{L_0}`).
That generator is a hypothesis here.
`Ideal.adjoin_uniformizer_eq_top_of_isInvariant_ramificationGroup_zero`
(`MathlibExt.RingTheory.DiscreteValuationRing.InertiaAdjoinUniformizer`) derives it for finite
`G` and a finite injective local homomorphism `A₀ → B` from a discrete valuation ring `A₀` such
that `G_0` acts by `A₀`-algebra automorphisms with invariant ring `A₀`, when the residue field of
`B` is separable over that of `A₀`: then every uniformizer `ϖ` satisfies
`Algebra.adjoin A₀ {ϖ} = ⊤`. It is the case `G₀ = G_0` of
`IsDiscreteValuationRing.adjoin_uniformizer_eq_top_of_inertia_eq_top`, which proves the same for
any finite group `G₀` acting in this way whose inertia group is all of `G₀`. For
`n = 0` and a finite residue field the kernel is `G_1` with no generator hypothesis, through the
tame character of `Ideal.exists_monoidHom_inertia_residueFieldUnits_ker_iff_of_uniformizer`.

## Main results

* `IsDiscreteValuationRing.uniformizerRatio`, `IsDiscreteValuationRing.val_uniformizerRatio_mul`
  (the cocycle rule `u(στ) = σ(u(τ)) u(σ)`), and
  `IsDiscreteValuationRing.uniformizerRatio_sub_one_mem_iff`
  (`u(σ) - 1 ∈ 𝔪_B ^ n ↔ σ • ϖ - ϖ ∈ 𝔪_B ^ (n + 1)`).
* `Ideal.uniformizerRatio_sub_one_mem` and `Ideal.uniformizerRatio_sub_uniformizerRatio_mem`:
  for `σ ∈ G_n`, `u(σ) ∈ 1 + 𝔪_B ^ n`, and changing the uniformizer changes `u(σ)` by an
  element of `𝔪_B ^ (n + 1)`.
* `Ideal.mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem`: with the generator hypothesis,
  for `σ ∈ G_0`, `σ ∈ G_n ↔ σ(ϖ)/ϖ ≡ 1 mod 𝔪_B ^ n` (Fontaine–Ouyang, Proposition 1.62).
* `Ideal.ramificationGroupZeroResidueHom`, `Ideal.ramificationQuotientZeroHom` and
  `Ideal.ramificationQuotientZeroHom_injective`: `θ_0` and the embedding `G_0 / G_1 ↪ k_Bˣ`;
  `Ideal.ker_ramificationGroupZeroResidueHom_of_finite` and
  `Ideal.ramificationQuotientZeroHom_injective_of_finite` for a finite residue field.
* `Ideal.ramificationGroupGradedHom`, `Ideal.ramificationQuotientHom` and
  `Ideal.ramificationQuotientHom_injective`: `θ_n` and the embedding
  `G_n / G_{n+1} ↪ 𝔪_B ^ n / 𝔪_B ^ (n + 1)` for `n ≥ 1`.
* `Ideal.isCyclic_ramificationQuotientZero`, `Ideal.coprime_card_ramificationQuotientZero`,
  `Ideal.pow_eq_one_ramificationQuotient` and `Ideal.isPGroup_ramificationQuotient`: for finite `G`,
  `G_0 / G_1` is cyclic of order prime to the residue characteristic `p`; for any `G` and `n ≥ 1`,
  every element `x` of `G_n / G_{n+1}` satisfies `x ^ p = 1`, so `G_n / G_{n+1}` is a `p`-group
  (Fontaine–Ouyang, Proposition 1.64 (1), and (2) in part).
* `Ideal.exists_ramificationGroup_eq_bot`: for a finite group acting faithfully, `G_N = 1` for
  some `N` (Fontaine–Ouyang, Proposition 1.59, last assertion).
* `Ideal.pow_mem_ramificationGroup_succ` and `Ideal.isPGroup_ramificationGroup_one`: `σ ∈ G_n`
  (`n ≥ 1`) gives `σ ^ p ∈ G_{n+1}`; together with `G_N = 1` for large `N`, the wild inertia group
  `G_1` of a finite group acting faithfully is a `p`-group (Fontaine–Ouyang, Proposition 1.64 (3),
  first assertion).

Proved in other modules, with the generator hypothesis:
`MathlibExt.RingTheory.RamificationInertia.RamificationQuotientStructure` proves that
`G_n / G_{n+1}` is commutative for `n ≥ 1` (`Ideal.ramificationQuotient_mul_comm`), that for
finite `G` the image of `θ_0` is the group of `N`-th roots of unity of `k_B`, `N` the order of
`G_0 / G_1` (`Ideal.range_ramificationQuotientZeroHom_eq_rootsOfUnity`), and, for finite `G`,
residue characteristic `p` and `n ≥ 1`, that `G_n / G_{n+1}` is isomorphic to a product of
finitely many cyclic groups of order `p` (`Ideal.ramificationQuotient_structure`);
`MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement` proves, for a finite group
acting faithfully and residue characteristic `p`, that `G_1` has a cyclic complement in `G_0`
of order prime to `p` (`Ideal.exists_isComplement'_ramificationGroup_one`) and that `G_0` is
solvable (`Ideal.isSolvable_ramificationGroup_zero`). For the unit filtration `U^0 = Bˣ` and
`U^i = 1 + 𝔪_B ^ i` for `i ≥ 1`, `IsDiscreteValuationRing.unitFiltration_quotients`
(`MathlibExt.RingTheory.DiscreteValuationRing.PrincipalUnitsQuotient`, Proposition 1.63) gives
`Bˣ / U^1 ≅ k_Bˣ` and, for `n ≥ 1`, `U^n / U^{n+1} ≅ 𝔪_B ^ n / 𝔪_B ^ (n + 1)` and, for every
uniformizer, a `k_B`-linear isomorphism `k_B ≅ 𝔪_B ^ n / 𝔪_B ^ (n + 1)`.
-/

@[expose] public section

open IsLocalRing Pointwise

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B]

/-- For a group `G` acting on a commutative ring `B` by ring automorphisms, the image `σ • ϖ` of
an irreducible element `ϖ` under any `σ : G` is irreducible. -/
theorem Irreducible.smul_of_mulSemiringAction {ϖ : B} (hϖ : Irreducible ϖ) (σ : G) :
    Irreducible (σ • ϖ) :=
  hϖ.map (MulSemiringAction.toRingEquiv G B σ)

namespace Ideal

/-- In a commutative ring `R` with an ideal `I`, two elements `x y` of `I ^ n` have the same
class in `I ^ n / I ^ (n + 1)`, written in Mathlib's form `↥(I ^ n) ⧸ (I • ⊤)`, if and only if
`x - y ∈ I ^ (n + 1)`. -/
theorem powQuot_mk_eq_mk_iff {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (x y : ↥(I ^ n)) :
    (Submodule.Quotient.mk x : ↥(I ^ n) ⧸ (I • ⊤ : Submodule R ↥(I ^ n))) =
        Submodule.Quotient.mk y ↔ (x : R) - y ∈ I ^ (n + 1) := by
  rw [Submodule.Quotient.eq, Submodule.mem_smul_top_iff, Submodule.coe_sub, Ideal.smul_eq_mul,
    ← pow_succ']

/-- In a commutative ring `R` with an ideal `I`, an element `x` of `I ^ n` has class zero in
`I ^ n / I ^ (n + 1)`, written `↥(I ^ n) ⧸ (I • ⊤)`, if and only if `x ∈ I ^ (n + 1)`. -/
theorem powQuot_mk_eq_zero_iff {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ} (x : ↥(I ^ n)) :
    (Submodule.Quotient.mk x : ↥(I ^ n) ⧸ (I • ⊤ : Submodule R ↥(I ^ n))) = 0 ↔
      (x : R) ∈ I ^ (n + 1) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, ← pow_succ']

/-- Membership in a ramification group of nonnegative index `n : ℕ`:
`σ ∈ ramificationGroup G P n` if and only if `σ • b - b ∈ P ^ (n + 1)` for every `b : B`; this is
`Ideal.mem_ramificationGroup` at `(n : ℤ)` with the exponent normalized. -/
private theorem mem_ramificationGroup_natCast_iff {P : Ideal B} {n : ℕ} {σ : G} :
    σ ∈ ramificationGroup G P n ↔ ∀ b : B, σ • b - b ∈ P ^ (n + 1) := by
  rw [mem_ramificationGroup, Int.toNat_natCast_add_one]

end Ideal

namespace IsLocalRing

/-- If the residue field of a local ring `B` has characteristic `p`, then `p • z = 0` for every
`z` in `𝔪_B ^ n / 𝔪_B ^ (n + 1)`, written `↥(𝔪_B ^ n) ⧸ (𝔪_B • ⊤)`: this quotient has exponent
dividing `p`. -/
theorem nsmul_powQuot_eq_zero_of_charP [IsLocalRing B] (p : ℕ) [CharP (ResidueField B) p]
    {n : ℕ} (z : ↥(maximalIdeal B ^ n) ⧸ (maximalIdeal B • ⊤ : Submodule B ↥(maximalIdeal B ^ n))) :
    p • z = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Nat.cast_smul_eq_nsmul B, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

end IsLocalRing

namespace IsDiscreteValuationRing

variable [IsDomain B] [IsDiscreteValuationRing B] {ϖ : B}

/-- In a discrete valuation ring `B` with uniformizer `ϖ`, `ϖ * y ∈ 𝔪_B ^ (n + 1)` if and only
if `y ∈ 𝔪_B ^ n`. -/
theorem mul_mem_maximalIdeal_pow_succ_iff (hϖ : Irreducible ϖ) (y : B) (n : ℕ) :
    ϖ * y ∈ maximalIdeal B ^ (n + 1) ↔ y ∈ maximalIdeal B ^ n := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ',
    mul_dvd_mul_iff_left hϖ.ne_zero]

/-- **The ratio `σ(ϖ)/ϖ`.** For a discrete valuation ring `B` with uniformizer `ϖ` and a group
`G` acting on `B` by ring automorphisms, `uniformizerRatio hϖ σ` is the unit `u` of `B` with
`ϖ * u = σ • ϖ` (it exists because `σ • ϖ` is again a uniformizer, and it is unique by
`uniformizerRatio_eq_of_mul_eq`). -/
noncomputable def uniformizerRatio (hϖ : Irreducible ϖ) (σ : G) : Bˣ :=
  (associated_of_irreducible B hϖ (hϖ.smul_of_mulSemiringAction σ)).choose

/-- The defining identity `ϖ * uniformizerRatio hϖ σ = σ • ϖ`. -/
theorem mul_uniformizerRatio (hϖ : Irreducible ϖ) (σ : G) :
    ϖ * (uniformizerRatio hϖ σ : B) = σ • ϖ :=
  (associated_of_irreducible B hϖ (hϖ.smul_of_mulSemiringAction σ)).choose_spec

/-- Uniqueness of the ratio: any unit `u` with `ϖ * u = σ • ϖ` is `uniformizerRatio hϖ σ`. -/
theorem uniformizerRatio_eq_of_mul_eq (hϖ : Irreducible ϖ) {σ : G} {u : Bˣ}
    (hu : ϖ * (u : B) = σ • ϖ) : uniformizerRatio hϖ σ = u :=
  Units.ext (mul_left_cancel₀ hϖ.ne_zero ((mul_uniformizerRatio hϖ σ).trans hu.symm))

/-- The ratio of the identity is `1`. -/
@[simp]
theorem uniformizerRatio_one (hϖ : Irreducible ϖ) : uniformizerRatio hϖ (1 : G) = 1 :=
  uniformizerRatio_eq_of_mul_eq hϖ (by rw [Units.val_one, mul_one, one_smul])

/-- **The cocycle rule.** `σ(τ(ϖ))/ϖ = σ(τ(ϖ)/ϖ) · σ(ϖ)/ϖ`, that is,
`uniformizerRatio hϖ (σ * τ) = σ • uniformizerRatio hϖ τ * uniformizerRatio hϖ σ` in `B`. -/
theorem val_uniformizerRatio_mul (hϖ : Irreducible ϖ) (σ τ : G) :
    (uniformizerRatio hϖ (σ * τ) : B) =
      σ • (uniformizerRatio hϖ τ : B) * uniformizerRatio hϖ σ := by
  apply mul_left_cancel₀ hϖ.ne_zero
  rw [mul_uniformizerRatio hϖ (σ * τ), mul_smul, ← mul_uniformizerRatio hϖ τ, smul_mul',
    ← mul_uniformizerRatio hϖ σ]
  ring

/-- `σ(ϖ)/ϖ ≡ 1 mod 𝔪_B ^ n` if and only if `σ • ϖ - ϖ ∈ 𝔪_B ^ (n + 1)`, for every `σ : G` and
`n : ℕ` (the identity `v(σ(ϖ) - ϖ) = 1 + v(σ(ϖ)/ϖ - 1)` of Fontaine–Ouyang, proof of
Proposition 1.62). -/
theorem uniformizerRatio_sub_one_mem_iff (hϖ : Irreducible ϖ) (σ : G) (n : ℕ) :
    (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ n ↔
      σ • ϖ - ϖ ∈ maximalIdeal B ^ (n + 1) := by
  rw [← mul_mem_maximalIdeal_pow_succ_iff hϖ, mul_sub, mul_one, mul_uniformizerRatio]

end IsDiscreteValuationRing

namespace Ideal

open IsDiscreteValuationRing

variable [IsDomain B] [IsDiscreteValuationRing B] {ϖ : B}

/-- For `σ` in the ramification group `G_n` (`n : ℕ`) at the maximal ideal of a discrete
valuation ring `B`, `σ(ϖ)/ϖ ∈ 1 + 𝔪_B ^ n`. -/
theorem uniformizerRatio_sub_one_mem (hϖ : Irreducible ϖ) {n : ℕ} {σ : G}
    (hσ : σ ∈ ramificationGroup G (maximalIdeal B) n) :
    (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ n :=
  (uniformizerRatio_sub_one_mem_iff hϖ σ n).mpr (mem_ramificationGroup_natCast_iff.mp hσ ϖ)

/-- **Independence of the uniformizer.** For two uniformizers `ϖ, ϖ'` of a discrete valuation
ring `B` and `σ` in the ramification group `G_n` (`n : ℕ`) at `𝔪_B`, the ratios `σ(ϖ')/ϖ'` and
`σ(ϖ)/ϖ` differ by an element of `𝔪_B ^ (n + 1)`. -/
theorem uniformizerRatio_sub_uniformizerRatio_mem (hϖ : Irreducible ϖ) {ϖ' : B}
    (hϖ' : Irreducible ϖ') {n : ℕ} {σ : G} (hσ : σ ∈ ramificationGroup G (maximalIdeal B) n) :
    (uniformizerRatio hϖ' σ : B) - uniformizerRatio hϖ σ ∈ maximalIdeal B ^ (n + 1) := by
  obtain ⟨v, hv⟩ := associated_of_irreducible B hϖ hϖ'
  have h1 : ϖ * (v : B) * uniformizerRatio hϖ' σ =
      ϖ * uniformizerRatio hϖ σ * σ • (v : B) := by
    rw [hv, mul_uniformizerRatio, mul_uniformizerRatio, ← hv, smul_mul']
  have key : (v : B) * ((uniformizerRatio hϖ' σ : B) - uniformizerRatio hϖ σ) =
      (uniformizerRatio hϖ σ : B) * (σ • (v : B) - v) := by
    apply mul_left_cancel₀ hϖ.ne_zero
    linear_combination h1
  rw [← Ideal.unit_mul_mem_iff_mem _ v.isUnit, key]
  exact Ideal.mul_mem_left _ _ (mem_ramificationGroup_natCast_iff.mp hσ _)

/-- **Higher ramification groups through a uniformizer.** Let `B` be a discrete valuation ring
with uniformizer `ϖ`, let `G` act on `B` by ring automorphisms, and suppose `ϖ` generates `B` as
an algebra over a commutative ring `A` on which the inertia group `G_0` acts trivially. Then for
`σ ∈ G_0` and `n : ℕ`, `σ ∈ G_n` if and only if `σ(ϖ)/ϖ ≡ 1 mod 𝔪_B ^ n` (Fontaine–Ouyang,
Proposition 1.62, where the generator hypothesis is supplied by total ramification of `L/L_0`;
here it is a hypothesis). -/
theorem mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem (hϖ : Irreducible ϖ)
    {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) {σ : G} (hσ : σ ∈ ramificationGroup G (maximalIdeal B) 0)
    (n : ℕ) :
    σ ∈ ramificationGroup G (maximalIdeal B) n ↔
      (uniformizerRatio hϖ σ : B) - 1 ∈ maximalIdeal B ^ n := by
  rw [uniformizerRatio_sub_one_mem_iff, mem_ramificationGroup_natCast_iff]
  simpa only [Subgroup.smul_def] using
    forall_smul_sub_mem_iff_of_adjoin_eq_top (G := ramificationGroup G (maximalIdeal B) 0) hgen
      (maximalIdeal B ^ (n + 1)) ⟨σ, hσ⟩

/-! ### The map `θ_0 : G_0 → k_Bˣ` -/

/-- **The map `θ_0`.** For a discrete valuation ring `B` with uniformizer `ϖ` and a group `G`
acting on `B` by ring automorphisms, `ramificationGroupZeroResidueHom hϖ` is the group
homomorphism from the inertia group `G_0` to the units of the residue field sending `σ` to the
residue of `σ(ϖ)/ϖ` (Fontaine–Ouyang, Proposition 1.64, map `(1.34)` for `i = 0`, composed with
`U_L / U_L^1 = k_L^×` of Proposition 1.63 (1)). -/
noncomputable def ramificationGroupZeroResidueHom (hϖ : Irreducible ϖ) :
    ramificationGroup G (maximalIdeal B) 0 →* (ResidueField B)ˣ where
  toFun σ := Units.map (residue B).toMonoidHom (uniformizerRatio hϖ (σ : G))
  map_one' := by simp
  map_mul' σ τ := by
    have hσ : (σ : G) ∈ ramificationGroup G (maximalIdeal B) ((0 : ℕ) : ℤ) := σ.2
    have hτ : residue B ((σ : G) • (uniformizerRatio hϖ (τ : G) : B)) =
        residue B (uniformizerRatio hϖ (τ : G)) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      simpa using mem_ramificationGroup_natCast_iff.mp hσ (uniformizerRatio hϖ (τ : G) : B)
    ext
    simp only [Subgroup.coe_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
      val_uniformizerRatio_mul, map_mul, RingHom.toMonoidHom_eq_coe, hτ]
    ring

/-- `θ_0(σ)` is the residue of `σ(ϖ)/ϖ`. -/
theorem val_ramificationGroupZeroResidueHom (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G (maximalIdeal B) 0) :
    (ramificationGroupZeroResidueHom hϖ σ : ResidueField B) =
      residue B (uniformizerRatio hϖ (σ : G)) :=
  rfl

/-- **`θ_0` does not depend on the uniformizer.** -/
theorem ramificationGroupZeroResidueHom_eq (hϖ : Irreducible ϖ) {ϖ' : B}
    (hϖ' : Irreducible ϖ') :
    ramificationGroupZeroResidueHom (G := G) hϖ = ramificationGroupZeroResidueHom hϖ' := by
  refine MonoidHom.ext fun σ => Units.ext ?_
  rw [val_ramificationGroupZeroResidueHom, val_ramificationGroupZeroResidueHom, ← sub_eq_zero,
    ← map_sub, residue_eq_zero_iff]
  have hσ : (σ : G) ∈ ramificationGroup G (maximalIdeal B) ((0 : ℕ) : ℤ) := σ.2
  simpa using uniformizerRatio_sub_uniformizerRatio_mem hϖ' hϖ hσ

/-- `θ_0(σ) = 1` if and only if `σ • ϖ - ϖ ∈ 𝔪_B ^ 2`. -/
theorem ramificationGroupZeroResidueHom_eq_one_iff (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G (maximalIdeal B) 0) :
    ramificationGroupZeroResidueHom hϖ σ = 1 ↔ (σ : G) • ϖ - ϖ ∈ maximalIdeal B ^ 2 := by
  rw [← Units.val_eq_one, val_ramificationGroupZeroResidueHom, ← sub_eq_zero,
    ← map_one (residue B), ← map_sub, residue_eq_zero_iff]
  simpa using uniformizerRatio_sub_one_mem_iff hϖ (σ : G) 1

/-- `G_1` lies in the kernel of `θ_0`, with no further hypothesis. -/
theorem ramificationGroup_one_subgroupOf_le_ker (hϖ : Irreducible ϖ) :
    (ramificationGroup G (maximalIdeal B) 1).subgroupOf (ramificationGroup G (maximalIdeal B) 0) ≤
      (ramificationGroupZeroResidueHom hϖ).ker := by
  intro σ hσ
  rw [Subgroup.mem_subgroupOf] at hσ
  rw [MonoidHom.mem_ker, ramificationGroupZeroResidueHom_eq_one_iff]
  simpa using mem_ramificationGroup.mp hσ ϖ

/-- **The kernel of `θ_0` is `G_1`**, when `ϖ` generates `B` as an algebra over a ring `A` on
which `G_0` acts trivially. -/
theorem ker_ramificationGroupZeroResidueHom (hϖ : Irreducible ϖ) {A : Type*} [CommRing A]
    [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    (ramificationGroupZeroResidueHom hϖ).ker =
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0) := by
  ext σ
  rw [MonoidHom.mem_ker, ramificationGroupZeroResidueHom_eq_one_iff, Subgroup.mem_subgroupOf]
  have h := mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem hϖ hgen σ.2 1
  rw [uniformizerRatio_sub_one_mem_iff] at h
  simpa using h.symm

/-- **The embedding `G_0 / G_1 → k_Bˣ`.** The homomorphism induced by `θ_0` on the quotient
`G_0 / G_1`, the class of `σ` going to the residue of `σ(ϖ)/ϖ`. It is defined with no further
hypothesis; it is injective under the generator hypothesis
(`ramificationQuotientZeroHom_injective`). -/
noncomputable def ramificationQuotientZeroHom (hϖ : Irreducible ϖ) :
    ramificationGroup G (maximalIdeal B) 0 ⧸
        (ramificationGroup G (maximalIdeal B) 1).subgroupOf
          (ramificationGroup G (maximalIdeal B) 0) →* (ResidueField B)ˣ :=
  QuotientGroup.lift _ (ramificationGroupZeroResidueHom hϖ)
    (ramificationGroup_one_subgroupOf_le_ker hϖ)

/-- The class of `σ` goes to `θ_0(σ)`. -/
theorem ramificationQuotientZeroHom_mk (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G (maximalIdeal B) 0) :
    ramificationQuotientZeroHom hϖ (σ : ramificationGroup G (maximalIdeal B) 0 ⧸
        (ramificationGroup G (maximalIdeal B) 1).subgroupOf
          (ramificationGroup G (maximalIdeal B) 0)) =
      ramificationGroupZeroResidueHom hϖ σ :=
  rfl

/-- **`G_0 / G_1` embeds into `k_Bˣ`** (Fontaine–Ouyang, Proposition 1.64 for `i = 0`), when `ϖ`
generates `B` as an algebra over a ring `A` on which `G_0` acts trivially. -/
theorem ramificationQuotientZeroHom_injective (hϖ : Irreducible ϖ) {A : Type*} [CommRing A]
    [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (ramificationQuotientZeroHom (G := G) hϖ) :=
  (QuotientGroup.injective_lift_iff _ _ (ramificationGroup_one_subgroupOf_le_ker hϖ)).mpr
    (ker_ramificationGroupZeroResidueHom hϖ hgen).symm

/-- **The kernel of `θ_0` is `G_1` for a finite residue field**, with no generator hypothesis:
for a discrete valuation ring `B` with finite residue field, `θ_0` agrees with the tame character
of `Ideal.exists_monoidHom_inertia_residueFieldUnits_ker_iff_of_uniformizer`, whose kernel is the
set of `σ` acting trivially on `B ⧸ 𝔪_B ^ 2`. -/
theorem ker_ramificationGroupZeroResidueHom_of_finite [Finite (ResidueField B)]
    (hϖ : Irreducible ϖ) :
    (ramificationGroupZeroResidueHom (G := G) hϖ).ker =
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0) := by
  have : Finite (B ⧸ maximalIdeal B) := ‹Finite (ResidueField B)›
  have hϖP : ϖ ∈ maximalIdeal B := by
    rw [hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self ϖ
  have hgen : ∀ x ∈ maximalIdeal B, ∃ y : B, x - ϖ * y ∈ maximalIdeal B ^ 2 := by
    intro x hx
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by rw [sub_self]; exact Ideal.zero_mem _⟩
  have hreg : ∀ c : B, c * ϖ ∈ maximalIdeal B ^ 2 → c ∈ maximalIdeal B := by
    intro c hc
    rw [mul_comm] at hc
    simpa using (mul_mem_maximalIdeal_pow_succ_iff hϖ c 1).mp hc
  obtain ⟨θ, hθ, hker, -⟩ := exists_monoidHom_inertia_residueFieldUnits_ker_iff_of_uniformizer
    (G := G) (maximalIdeal B) hϖP hgen hreg
  ext σ
  have hσ : (σ : G) ∈ inertia G (maximalIdeal B) := by
    rw [← ramificationGroup_zero]
    exact σ.2
  have heq : θ ⟨σ, hσ⟩ = ramificationGroupZeroResidueHom hϖ σ := by
    apply Units.ext
    rw [val_ramificationGroupZeroResidueHom]
    exact (hθ ⟨σ, hσ⟩ _).mpr (by rw [mul_uniformizerRatio, sub_self]; exact Ideal.zero_mem _)
  rw [MonoidHom.mem_ker, ← heq, Subgroup.mem_subgroupOf, mem_ramificationGroup]
  exact hker ⟨σ, hσ⟩

/-- **`G_0 / G_1` embeds into `k_Bˣ` for a finite residue field**, with no generator
hypothesis. -/
theorem ramificationQuotientZeroHom_injective_of_finite [Finite (ResidueField B)]
    (hϖ : Irreducible ϖ) :
    Function.Injective (ramificationQuotientZeroHom (G := G) hϖ) :=
  (QuotientGroup.injective_lift_iff _ _ (ramificationGroup_one_subgroupOf_le_ker hϖ)).mpr
    (ker_ramificationGroupZeroResidueHom_of_finite hϖ).symm

/-! ### The maps `θ_n : G_n → 𝔪_B ^ n / 𝔪_B ^ (n + 1)` for `n ≥ 1` -/

/-- **The map `θ_n` for `n ≥ 1`.** For a discrete valuation ring `B` with uniformizer `ϖ`, a
group `G` acting on `B` by ring automorphisms and `n ≥ 1`, `ramificationGroupGradedHom hϖ hn` is
the group homomorphism from `G_n` to the additive group `𝔪_B ^ n / 𝔪_B ^ (n + 1)` (written
multiplicatively, in Mathlib's form `↥(𝔪_B ^ n) ⧸ (𝔪_B • ⊤)`) sending `σ` to the class of
`σ(ϖ)/ϖ - 1` (Fontaine–Ouyang, Proposition 1.64, map `(1.34)`, composed with the canonical
isomorphism `U_L^i / U_L^{i+1} ≅ 𝔪_L^i / 𝔪_L^{i+1}`, `1 + y ↦ y`, of Proposition 1.63 (2)). -/
noncomputable def ramificationGroupGradedHom (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) :
    ramificationGroup G (maximalIdeal B) n →*
      Multiplicative (↥(maximalIdeal B ^ n) ⧸
        (maximalIdeal B • ⊤ : Submodule B ↥(maximalIdeal B ^ n))) where
  toFun σ := Multiplicative.ofAdd (Submodule.Quotient.mk
    ⟨(uniformizerRatio hϖ (σ : G) : B) - 1, uniformizerRatio_sub_one_mem hϖ σ.2⟩)
  map_one' := by
    rw [ofAdd_eq_one, powQuot_mk_eq_zero_iff]
    simp
  map_mul' σ τ := by
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    rw [← Submodule.Quotient.mk_add, powQuot_mk_eq_mk_iff]
    have h : σ.1 • (uniformizerRatio hϖ τ.1 : B) - uniformizerRatio hϖ τ.1 ∈
        maximalIdeal B ^ (n + 1) := mem_ramificationGroup_natCast_iff.mp σ.2 _
    have h2 := Ideal.mul_mem_mul (uniformizerRatio_sub_one_mem hϖ τ.2)
      (uniformizerRatio_sub_one_mem hϖ σ.2)
    rw [← pow_add] at h2
    have h3 := add_mem ((maximalIdeal B ^ (n + 1)).mul_mem_right
      (uniformizerRatio hϖ σ.1 : B) h) (Ideal.pow_le_pow_right (by omega) h2)
    convert h3 using 1
    simp only [Subgroup.coe_mul, Submodule.coe_add, val_uniformizerRatio_mul]
    ring

/-- `θ_n(σ)` is the class of `σ(ϖ)/ϖ - 1`. -/
theorem ramificationGroupGradedHom_apply (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n)
    (σ : ramificationGroup G (maximalIdeal B) n) :
    ramificationGroupGradedHom hϖ hn σ = Multiplicative.ofAdd (Submodule.Quotient.mk
      ⟨(uniformizerRatio hϖ (σ : G) : B) - 1, uniformizerRatio_sub_one_mem hϖ σ.2⟩) :=
  rfl

/-- **`θ_n` does not depend on the uniformizer.** -/
theorem ramificationGroupGradedHom_eq (hϖ : Irreducible ϖ) {ϖ' : B} (hϖ' : Irreducible ϖ')
    {n : ℕ} (hn : 1 ≤ n) :
    ramificationGroupGradedHom (G := G) hϖ hn = ramificationGroupGradedHom hϖ' hn := by
  refine MonoidHom.ext fun σ => ?_
  rw [ramificationGroupGradedHom_apply, ramificationGroupGradedHom_apply]
  refine congrArg Multiplicative.ofAdd ((powQuot_mk_eq_mk_iff _ _ _).mpr ?_)
  simpa using uniformizerRatio_sub_uniformizerRatio_mem hϖ' hϖ σ.2

/-- `θ_n(σ) = 1` if and only if `σ • ϖ - ϖ ∈ 𝔪_B ^ (n + 2)`. -/
theorem ramificationGroupGradedHom_eq_one_iff (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n)
    (σ : ramificationGroup G (maximalIdeal B) n) :
    ramificationGroupGradedHom hϖ hn σ = 1 ↔ (σ : G) • ϖ - ϖ ∈ maximalIdeal B ^ (n + 2) := by
  rw [ramificationGroupGradedHom_apply, ofAdd_eq_one, powQuot_mk_eq_zero_iff]
  exact uniformizerRatio_sub_one_mem_iff hϖ (σ : G) (n + 1)

/-- `G_{n+1}` lies in the kernel of `θ_n`, with no further hypothesis. -/
theorem ramificationGroup_succ_subgroupOf_le_ker (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) :
    (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n) ≤
      (ramificationGroupGradedHom hϖ hn).ker := by
  intro σ hσ
  rw [Subgroup.mem_subgroupOf, ← Nat.cast_add_one, mem_ramificationGroup_natCast_iff] at hσ
  rw [MonoidHom.mem_ker, ramificationGroupGradedHom_eq_one_iff]
  exact hσ ϖ

/-- **The kernel of `θ_n` is `G_{n+1}`** (`n ≥ 1`), when `ϖ` generates `B` as an algebra over a
ring `A` on which `G_0` acts trivially. -/
theorem ker_ramificationGroupGradedHom (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    (ramificationGroupGradedHom hϖ hn).ker =
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n) := by
  ext σ
  have hσ0 : (σ : G) ∈ ramificationGroup G (maximalIdeal B) 0 :=
    ramificationGroup_antitone G _ (by omega) σ.2
  have h := mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem hϖ hgen hσ0 (n + 1)
  rw [uniformizerRatio_sub_one_mem_iff, Nat.cast_add_one] at h
  rw [MonoidHom.mem_ker, ramificationGroupGradedHom_eq_one_iff, Subgroup.mem_subgroupOf, h]

/-- **The embedding `G_n / G_{n+1} → 𝔪_B ^ n / 𝔪_B ^ (n + 1)`** (`n ≥ 1`): the homomorphism
induced by `θ_n` on the quotient, the class of `σ` going to the class of `σ(ϖ)/ϖ - 1`. It is
defined with no further hypothesis; it is injective under the generator hypothesis
(`ramificationQuotientHom_injective`). -/
noncomputable def ramificationQuotientHom (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) :
    ramificationGroup G (maximalIdeal B) n ⧸
        (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
          (ramificationGroup G (maximalIdeal B) n) →*
      Multiplicative (↥(maximalIdeal B ^ n) ⧸
        (maximalIdeal B • ⊤ : Submodule B ↥(maximalIdeal B ^ n))) :=
  QuotientGroup.lift _ (ramificationGroupGradedHom hϖ hn)
    (ramificationGroup_succ_subgroupOf_le_ker hϖ hn)

/-- The class of `σ` goes to `θ_n(σ)`. -/
theorem ramificationQuotientHom_mk (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n)
    (σ : ramificationGroup G (maximalIdeal B) n) :
    ramificationQuotientHom hϖ hn (σ : ramificationGroup G (maximalIdeal B) n ⧸
        (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
          (ramificationGroup G (maximalIdeal B) n)) =
      ramificationGroupGradedHom hϖ hn σ :=
  rfl

/-- **`G_n / G_{n+1}` embeds into `𝔪_B ^ n / 𝔪_B ^ (n + 1)`** for `n ≥ 1` (Fontaine–Ouyang,
Proposition 1.64 for `i ≥ 1`), when `ϖ` generates `B` as an algebra over a ring `A` on which
`G_0` acts trivially. -/
theorem ramificationQuotientHom_injective (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (ramificationQuotientHom (G := G) hϖ hn) :=
  (QuotientGroup.injective_lift_iff _ _ (ramificationGroup_succ_subgroupOf_le_ker hϖ hn)).mpr
    (ker_ramificationGroupGradedHom hϖ hn hgen).symm

/-! ### Consequences -/

/-- **`G_0 / G_1` is cyclic** (Fontaine–Ouyang, Proposition 1.64 (1), cyclicity), for a finite
group `G` acting on a discrete valuation ring `B` with a uniformizer `ϖ` generating `B` over a
ring `A` on which `G_0` acts trivially: it embeds into the units of the residue field. -/
theorem isCyclic_ramificationQuotientZero [Finite G] (hϖ : Irreducible ϖ) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    IsCyclic (ramificationGroup G (maximalIdeal B) 0 ⧸
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0)) :=
  isCyclic_of_injective_ringHom ((Units.coeHom (ResidueField B)).comp
      (ramificationQuotientZeroHom hϖ))
    (Units.val_injective.comp (ramificationQuotientZeroHom_injective hϖ hgen))

/-- **The order of `G_0 / G_1` is prime to the residue characteristic** (Fontaine–Ouyang,
Proposition 1.64 (1), order prime to `p`), for a finite group `G` acting on a discrete valuation
ring `B` whose residue field has prime characteristic `p`, with a uniformizer `ϖ` generating `B`
over a ring `A` on which `G_0` acts trivially. -/
theorem coprime_card_ramificationQuotientZero [Finite G] (hϖ : Irreducible ϖ) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField B) p] :
    Nat.Coprime (Nat.card (ramificationGroup G (maximalIdeal B) 0 ⧸
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0))) p := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun hdvd => ?_)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hfx : orderOf (ramificationQuotientZeroHom hϖ x) = p := by
    rw [orderOf_injective _ (ramificationQuotientZeroHom_injective hϖ hgen), hx]
  have hpow : ((ramificationQuotientZeroHom hϖ x : (ResidueField B)ˣ) : ResidueField B) ^ p =
      1 := by
    rw [← Units.val_pow_eq_pow_val, ← hfx, pow_orderOf_eq_one, Units.val_one]
  have hsub : ((ramificationQuotientZeroHom hϖ x : (ResidueField B)ˣ) : ResidueField B) - 1 =
      0 := by
    apply (pow_eq_zero_iff hp.out.ne_zero).mp
    rw [sub_pow_char, hpow, one_pow, sub_self]
  have h1 : ramificationQuotientZeroHom hϖ x = 1 := Units.ext (sub_eq_zero.mp hsub)
  rw [h1, orderOf_one] at hfx
  exact hp.out.one_lt.ne hfx

/-- **Each `G_n / G_{n+1}` (`n ≥ 1`) has exponent dividing `p`** (Fontaine–Ouyang,
Proposition 1.64 (2), in part), for a group `G` acting on a discrete valuation ring `B` whose
residue field has characteristic `p`, with a uniformizer `ϖ` generating `B` over a ring `A` on
which `G_0` acts trivially: every element `x` satisfies `x ^ p = 1`, since
`𝔪_B ^ n / 𝔪_B ^ (n + 1)` has exponent dividing `p`. That the quotient is abelian, and a product of
cyclic groups of order `p`, is not stated here. -/
theorem pow_eq_one_ramificationQuotient (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [CharP (ResidueField B) p]
    (x : ramificationGroup G (maximalIdeal B) n ⧸
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n)) :
    x ^ p = 1 := by
  refine ramificationQuotientHom_injective hϖ hn hgen ?_
  rw [map_pow, map_one, ← ofAdd_toAdd (ramificationQuotientHom hϖ hn x), ← ofAdd_nsmul,
    IsLocalRing.nsmul_powQuot_eq_zero_of_charP, ofAdd_zero]

/-- **Each `G_n / G_{n+1}` (`n ≥ 1`) is a `p`-group** (Fontaine–Ouyang, Proposition 1.64 (2), in
part), under the hypotheses of `Ideal.pow_eq_one_ramificationQuotient`, which gives the stronger
statement that every element `x` satisfies `x ^ p = 1`. -/
theorem isPGroup_ramificationQuotient (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [CharP (ResidueField B) p] :
    IsPGroup p (ramificationGroup G (maximalIdeal B) n ⧸
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n)) :=
  fun x => ⟨1, by rw [pow_one]; exact pow_eq_one_ramificationQuotient hϖ hn hgen p x⟩

/-- **`G_i = 1` for large `i`** (Fontaine–Ouyang, Proposition 1.59, last assertion), for a finite
group `G` acting faithfully on a discrete valuation ring `B` by ring automorphisms: some
ramification group `G_N` (`N : ℕ`) at `𝔪_B` is trivial. No generator hypothesis is needed: for
`σ ≠ 1` some `σ • b - b` is nonzero, hence outside a power of `𝔪_B`. -/
theorem exists_ramificationGroup_eq_bot [Finite G] [FaithfulSMul G B] :
    ∃ N : ℕ, ramificationGroup G (maximalIdeal B) N = ⊥ := by
  have key : ∀ σ : G, ∃ n : ℕ, σ ≠ 1 → σ ∉ ramificationGroup G (maximalIdeal B) n := by
    intro σ
    by_cases hσ : σ = 1
    · exact ⟨0, fun h => absurd hσ h⟩
    obtain ⟨b, hb⟩ : ∃ b : B, σ • b ≠ b := by
      by_contra! h
      exact hσ (FaithfulSMul.eq_of_smul_eq_smul fun b => by rw [h b, one_smul])
    have hne : σ • b - b ≠ 0 := sub_ne_zero.mpr hb
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (addVal_eq_top_iff.not.mpr hne)
    refine ⟨m, fun _ hmem => ?_⟩
    have h := mem_ramificationGroup_natCast_iff.mp hmem b
    rw [IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, ← hm] at h
    have h' : m + 1 ≤ m := by exact_mod_cast h
    omega
  choose f hf using key
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  refine ⟨N, (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ => ?_⟩
  by_contra h1
  exact hf σ h1 (ramificationGroup_antitone G _ (Nat.cast_le.mpr (hN ⟨σ, rfl⟩)) hσ)

/-- **`p`-th powers move down the filtration.** For a group `G` acting on a discrete valuation
ring `B` whose residue field has characteristic `p`, with a uniformizer `ϖ` generating `B` over a
ring `A` on which `G_0` acts trivially, and `n ≥ 1`: if `σ ∈ G_n` then `σ ^ p ∈ G_{n+1}`. -/
theorem pow_mem_ramificationGroup_succ (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [CharP (ResidueField B) p] {σ : G}
    (hσ : σ ∈ ramificationGroup G (maximalIdeal B) n) :
    σ ^ p ∈ ramificationGroup G (maximalIdeal B) (n + 1) := by
  have h := pow_eq_one_ramificationQuotient hϖ hn hgen p
    (QuotientGroup.mk (⟨σ, hσ⟩ : ramificationGroup G (maximalIdeal B) n))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  simpa using h

/-- **The wild inertia group `G_1` is a `p`-group** (Fontaine–Ouyang, Proposition 1.64 (3), first
assertion), for a finite group `G` acting faithfully on a discrete valuation ring `B` whose residue
field has characteristic `p`, with a uniformizer `ϖ` generating `B` over a ring `A` on which `G_0`
acts trivially: `σ ∈ G_1` gives `σ ^ (p ^ k) ∈ G_{k+1}`, and `G_N = 1` for large `N`. The
complement of `G_1` in `G_0` is not stated here. -/
theorem isPGroup_ramificationGroup_one [Finite G] [FaithfulSMul G B] (hϖ : Irreducible ϖ)
    {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) (p : ℕ) [CharP (ResidueField B) p] :
    IsPGroup p (ramificationGroup G (maximalIdeal B) 1) := by
  obtain ⟨N, hN⟩ := exists_ramificationGroup_eq_bot (G := G) (B := B)
  intro σ
  have h : ∀ k : ℕ, (σ : G) ^ (p ^ k) ∈ ramificationGroup G (maximalIdeal B) ((k + 1 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, Nat.cast_add_one (k + 1)]
      exact pow_mem_ramificationGroup_succ hϖ (n := k + 1) (by omega) hgen p ih
  refine ⟨N, Subtype.ext ?_⟩
  have hmem := ramificationGroup_antitone G (maximalIdeal B)
    (by omega : ((N : ℕ) : ℤ) ≤ ((N + 1 : ℕ) : ℤ)) (h N)
  rw [hN, Subgroup.mem_bot] at hmem
  simpa using hmem

end Ideal
