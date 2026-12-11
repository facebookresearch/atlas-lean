/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients
public import MathlibExt.RingTheory.DiscreteValuationRing.RamificationFiltration

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Inertia characters in a tower

Let `A → B → C` be a tower of discrete valuation rings (in the case of interest
`𝒪_K → 𝒪_M → 𝒪_L` for complete discretely valued fields `L ⊇ M ⊇ K`), let groups `G` and `H`
act on `C` and `B` by ring automorphisms, and let `φ : G →* H` be compatible with
`algebraMap B C` (for `G = Gal(L/K)` and `H = Gal(M/K)`, the restriction `s ↦ s|_M`). This file
proves that `φ` maps the inertia group `G_0` into `H_0`, and that the characters
`θ_0 = Ideal.ramificationGroupZeroResidueHom`, `σ ↦ σ(ϖ)/ϖ mod 𝔪`, of `C` and `B` satisfy
`θ_0^B(φ σ) = θ_0^C(σ) ^ (e(C/A) / e(B/A))` in the residue field of `C`: the Stacks Project,
Lemma 15.114.11 (Tag 0BU7), in the case of complete discretely valued fields.

## Main results

* `Ideal.map_mem_ramificationGroup_zero`: `φ` maps `G_0` into `H_0`.
* `Ideal.residueFieldMap_ramificationGroupZeroResidueHom_eq_pow`:
  `θ_0^{M/K}(s|_M) = θ_0^{L/K}(s) ^ (e(L/K) / e(M/K))` in `k_L ⊇ k_M`.
-/

public section

open IsLocalRing IsDiscreteValuationRing

namespace Ideal

/-- **Restriction maps inertia into inertia.** Let `B → C` be a local homomorphism of local
rings, let groups `G` and `H` act on `C` and `B` by ring automorphisms, and let `φ : G →* H`
satisfy `g • algebraMap B C b = algebraMap B C (φ g • b)` for all `g` and `b`. Then `φ` maps the
inertia group `G_0` of the maximal ideal of `C` into the inertia group `H_0` of the maximal ideal
of `B`.

With `B = 𝒪_M` and `C = 𝒪_L` for complete discretely valued fields `L ⊇ M ⊇ K`, `G = Gal(L/K)`
and `H = Gal(M/K)` acting on `𝒪_L` and `𝒪_M`, and `φ` the restriction `s ↦ s|_M`, this is the
first assertion of the page: restriction maps `G_0` into `G'_0`.

Source: the Stacks Project, Lemma 15.114.11 (Tag 0BU7) and its proof, for a discrete valuation
ring `A` with fraction field `K` and a tower `M/L/K` with `M/K` and `L/K` finite Galois (the
source's `M/L/K` being `L/M/K` here): the canonical surjection `Gal(M/K) → Gal(L/K)` maps the
inertia group `I'` into the inertia group `I`. The statement for a local homomorphism of local
rings, any groups acting by ring automorphisms and any compatible `φ` is derived here. -/
theorem map_mem_ramificationGroup_zero {B C : Type*} [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Algebra B C] [IsLocalHom (algebraMap B C)]
    {G H : Type*} [Group G] [Group H] [MulSemiringAction G C] [MulSemiringAction H B]
    (φ : G →* H) (hφ : ∀ (g : G) (b : B), g • algebraMap B C b = algebraMap B C (φ g • b))
    {σ : G} (hσ : σ ∈ ramificationGroup G (maximalIdeal C) 0) :
    φ σ ∈ ramificationGroup H (maximalIdeal B) 0 := by
  rw [ramificationGroup_zero, mem_inertia] at hσ ⊢
  intro b
  have h := hσ (algebraMap B C b)
  rw [hφ, ← map_sub] at h
  exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (hu.map _)

/-- **Inertia characters in a tower.** Let `A → B → C` be discrete valuation rings with
`IsScalarTower A B C`, torsion-free over each other (`A → B` and `B → C`) with local structure
maps `A → B` and `B → C`, let groups `G` and `H` act on `C` and `B` by ring automorphisms, and
let `φ : G →* H` satisfy `g • algebraMap B C b = algebraMap B C (φ g • b)`. Let `ϖ_B` and `ϖ_C`
be uniformizers of `B` and `C`, and let `θ_0^B` and `θ_0^C` be the characters
`Ideal.ramificationGroupZeroResidueHom`, sending `σ` in the inertia group to the residue of
`σ(ϖ)/ϖ`. Then for every `σ` in the inertia group `G_0` of `C`, whose image `φ σ` lies in the
inertia group `H_0` of `B` (`Ideal.map_mem_ramificationGroup_zero`),
`θ_0^B(φ σ) = θ_0^C(σ) ^ (e(C/A) / e(B/A))` in the residue field of `C`, where `e(C/A)` and
`e(B/A)` are the ramification indices of the maximal ideals of `C` and `B` over `A`.

With `A = 𝒪_K`, `B = 𝒪_M` and `C = 𝒪_L` for complete discretely valued fields `L ⊇ M ⊇ K`
whose residue fields are perfect of characteristic `p > 0`, with `L/K` and `M/K` finite Galois,
`G = Gal(L/K)` and `H = Gal(M/K)` acting on `𝒪_L` and `𝒪_M`, and `φ` the restriction
`s ↦ s|_M`, this is the page's statement `θ_0^{M/K}(s|_M) = θ_0^{L/K}(s) ^ (e(L/K) / e(M/K))` in
`k_L ⊇ k_M`.

Source: the Stacks Project, Lemma 15.114.11 (Tag 0BU7) and its proof, for a discrete valuation
ring `A` with fraction field `K` and a tower `M/L/K` with `M/K` and `L/K` finite Galois (the
source's `M/L/K` being `L/M/K` here): the second diagram commutes, so for `σ'` in the inertia
group `I'` and its restriction `σ` in `I`, `θ(σ) = θ'(σ') ^ (e'/e)`, where `e'` and `e` are the
ramification indices of `A → C_𝔪'` and `A → B_𝔪`; the characters `θ'` and `θ`, sending `σ` to
the residue of `σ(π)/π` for a uniformizer `π`, are defined in the proof of Lemma 15.114.5
(Tag 09EE). The statement for a tower of discrete valuation rings without fraction fields, the
Galois and finiteness hypotheses, for any groups acting by ring automorphisms and any compatible
`φ`, is derived here. -/
theorem residueFieldMap_ramificationGroupZeroResidueHom_eq_pow
    {A B C : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.IsTorsionFree A B] [Module.IsTorsionFree B C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)]
    {G H : Type*} [Group G] [Group H] [MulSemiringAction G C] [MulSemiringAction H B]
    (φ : G →* H) (hφ : ∀ (g : G) (b : B), g • algebraMap B C b = algebraMap B C (φ g • b))
    {ϖB : B} (hϖB : Irreducible ϖB) {ϖC : C} (hϖC : Irreducible ϖC)
    (σ : ramificationGroup G (maximalIdeal C) 0) :
    IsLocalRing.ResidueField.map (algebraMap B C)
        (ramificationGroupZeroResidueHom hϖB ⟨φ σ, map_mem_ramificationGroup_zero φ hφ σ.2⟩ :
          IsLocalRing.ResidueField B) =
      (ramificationGroupZeroResidueHom hϖC σ : IsLocalRing.ResidueField C) ^
        ((maximalIdeal C).ramificationIdx A / (maximalIdeal B).ramificationIdx A) := by
  -- The exponent `e(C/A) / e(B/A)` is `e(C/B)`.
  have heB : (maximalIdeal B).ramificationIdx A ≠ 0 := by
    intro h0
    have hmap := map_maximalIdeal_eq_pow_ramificationIdx (A := A) (B := B)
    rw [h0, pow_zero, one_eq_top] at hmap
    have hle : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
      map_le_iff_le_comap.mpr fun x hx =>
        (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hx ((isUnit_map_iff _ x).1 hu)
    exact (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (hmap ▸ hle))
  rw [ramificationIdx_tower (maximalIdeal B) (maximalIdeal C),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero heB)]
  set e := (maximalIdeal C).ramificationIdx B
  -- `ϖ_B = ϖ_C ^ e * c` in `C` for a unit `c` of `C`.
  have hspan : span {ϖC ^ e} = span {algebraMap B C ϖB} := by
    have hmap : (maximalIdeal B).map (algebraMap B C) = maximalIdeal C ^ e :=
      map_maximalIdeal_eq_pow_ramificationIdx
    have hpow : maximalIdeal C ^ e = span {ϖC ^ e} := by
      rw [hϖC.maximalIdeal_eq, span_singleton_pow]
    rw [hϖB.maximalIdeal_eq, map_span, Set.image_singleton, hpow] at hmap
    exact hmap.symm
  obtain ⟨c, hc⟩ := span_singleton_eq_span_singleton.mp hspan
  set uB := uniformizerRatio hϖB (φ σ)
  set uC := uniformizerRatio hϖC (σ : G)
  -- Apply `σ` to `ϖ_B = ϖ_C ^ e * c` and cancel `ϖ_C ^ e`.
  have key : ϖC ^ e * ((uC : C) ^ e * ((σ : G) • (c : C))) =
      ϖC ^ e * ((c : C) * algebraMap B C uB) := by
    have h1 : (σ : G) • algebraMap B C ϖB = algebraMap B C ϖB * algebraMap B C uB := by
      rw [hφ, ← mul_uniformizerRatio hϖB (φ σ), map_mul]
    rw [← hc, smul_mul', smul_pow', ← mul_uniformizerRatio hϖC (σ : G)] at h1
    rw [← mul_assoc, ← mul_pow, h1, mul_assoc]
  have key' := mul_left_cancel₀ (pow_ne_zero e hϖC.ne_zero) key
  -- `σ` acts trivially on the residue field of `C`.
  have hσc : residue C ((σ : G) • (c : C)) = residue C c := by
    have hσ : (σ : G) ∈ inertia G (maximalIdeal C) :=
      ramificationGroup_zero G (maximalIdeal C) ▸ σ.2
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact mem_inertia.mp hσ c
  have hres := congrArg (residue C) key'
  rw [map_mul, map_mul, map_pow, hσc, mul_comm] at hres
  have hc0 : residue C (c : C) ≠ 0 := (c.isUnit.map (residue C)).ne_zero
  rw [val_ramificationGroupZeroResidueHom, val_ramificationGroupZeroResidueHom,
    IsLocalRing.ResidueField.map_residue]
  exact (mul_left_cancel₀ hc0 hres).symm

end Ideal
