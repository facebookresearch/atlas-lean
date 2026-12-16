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

/-- **Restriction maps inertia into inertia.** Let $\iota \colon B \to C$ be a ring homomorphism
between commutative local rings, with maximal ideals $\mathfrak{m}_B$ and $\mathfrak{m}_C$. Let
groups $G$ and $H$ act on $C$ and on $B$ by ring automorphisms, and let $\varphi \colon G \to H$ be
a group homomorphism with $g(\iota(b)) = \iota(\varphi(g)(b))$ for all $g \in G$ and $b \in B$.
Then $\varphi$ maps the inertia group $G_0$ of $\mathfrak{m}_C$, made of the $\sigma \in G$ with
$\sigma(x) - x \in \mathfrak{m}_C$ for all $x \in C$, into the inertia group $H_0$ of
$\mathfrak{m}_B$, made of the $\tau \in H$ with $\tau(y) - y \in \mathfrak{m}_B$ for all $y \in B$.

Source: the Stacks Project, Lemma 15.114.11 (Tag 0BU7) and its proof, for a discrete valuation
ring $A$ with fraction field $K$, finite Galois extensions $M \supseteq L \supseteq K$ and the
integral closures of $A$ in $M$ and in $L$: restriction from $\mathrm{Gal}(M/K)$ to
$\mathrm{Gal}(L/K)$ sends the inertia group of a maximal ideal of the closure in $M$ into the
inertia group of the maximal ideal below it. The statement for any ring homomorphism between
local rings, any groups acting by ring automorphisms and any compatible $\varphi$ is derived
here. -/
theorem map_mem_ramificationGroup_zero {B C : Type*} [CommRing B] [IsLocalRing B]
    [CommRing C] [IsLocalRing C] [Algebra B C]
    {G H : Type*} [Group G] [Group H] [MulSemiringAction G C] [MulSemiringAction H B]
    (φ : G →* H) (hφ : ∀ (g : G) (b : B), g • algebraMap B C b = algebraMap B C (φ g • b))
    {σ : G} (hσ : σ ∈ ramificationGroup G (maximalIdeal C) 0) :
    φ σ ∈ ramificationGroup H (maximalIdeal B) 0 := by
  rw [ramificationGroup_zero, mem_inertia] at hσ ⊢
  intro b
  have h := hσ (algebraMap B C b)
  rw [hφ, ← map_sub] at h
  exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (hu.map _)

/-- **Inertia characters in a tower.** Let $A \to B \to C$ be local homomorphisms of discrete
valuation rings, with $A \to C$ their composite, such that $B$ is a torsion-free $A$-module and
$C$ is a torsion-free $B$-module. Write $\iota \colon B \to C$ for the middle map,
$\mathfrak{m}_B$ and $\mathfrak{m}_C$ for the maximal ideals of $B$ and $C$, and $k_B$ and $k_C$
for their residue fields. Let groups $G$ and $H$ act on $C$ and on $B$ by ring automorphisms, and
let $\varphi \colon G \to H$ be a group homomorphism with $g(\iota(b)) = \iota(\varphi(g)(b))$
for all $g \in G$ and $b \in B$. Let $G_0 \subseteq G$ be the inertia group of $\mathfrak{m}_C$,
made of the $\sigma$ with $\sigma(x) - x \in \mathfrak{m}_C$ for all $x \in C$, and
$H_0 \subseteq H$ that of $\mathfrak{m}_B$. Let $\varpi_B$ and $\varpi_C$ be uniformizers of $B$
and $C$; for $\tau \in H_0$ let $\theta^B_0(\tau) \in k_B^\times$ be the residue of the unit
$\tau(\varpi_B)/\varpi_B$ of $B$, and define $\theta^C_0$ on $G_0$ in the same way with
$\varpi_C$. Then for every $\sigma \in G_0$, whose image $\varphi(\sigma)$ lies in $H_0$,
$$\bar\iota\bigl(\theta^B_0(\varphi(\sigma))\bigr) = \theta^C_0(\sigma)^{e(C/A)/e(B/A)}$$
in $k_C$, where $\bar\iota \colon k_B \to k_C$ is the map induced by $\iota$, and $e(C/A)$ and
$e(B/A)$ are the ramification indices of $\mathfrak{m}_C$ and $\mathfrak{m}_B$ over $A$.

Source: the Stacks Project, Lemma 15.114.11 (Tag 0BU7) and its proof, for a discrete valuation
ring $A$ with fraction field $K$, finite Galois extensions $M \supseteq L \supseteq K$ and the
integral closures of $A$ in $M$ and in $L$: if $\sigma'$ lies in the inertia group of a maximal
ideal of the closure in $M$ and $\sigma$ is its restriction to $L$, the character of $\sigma$ is
the character of $\sigma'$ raised to the power $e'/e$, where $e'$ and $e$ are the ramification
indices over $A$ of the two localized closures. The characters, which send an inertia element to
the residue of its value at a uniformizer divided by that uniformizer, are defined in the proof
of Lemma 15.114.5 (Tag 09EE). The statement for a tower of discrete valuation rings, with no
fraction fields and no Galois or finiteness hypotheses, for any groups acting by ring
automorphisms and any compatible $\varphi$, is derived here. -/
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
