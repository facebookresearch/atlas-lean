/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.HerbrandTheorem
public import MathlibExt.RingTheory.RamificationInertia.UpperRamificationGroups

/-!
# Transitivity of the Herbrand functions and the upper numbering of a quotient

In the setting of Herbrand's theorem
(`IsDiscreteValuationRing.map_ramificationGroup_eq_ramificationGroup_herbrandFunction`: a tower
`A → C → B` of discrete valuation rings, a finite group `G` acting on `B`, `π : G →* Q` onto with
kernel `H = π.ker` a Galois group of `B` over `C`, generators over `A`, `B` finite flat over `C`
with separable residue field extension), with `Q` finite, this file proves:

* `IsDiscreteValuationRing.herbrandFunction_eq_comp` (Fontaine–Ouyang, Proposition 1.72):
  `φ_{L/K} = φ_{K'/K} ∘ φ_{L/K'}`, where `φ_{L/K} = Ideal.herbrandFunction G 𝔪_B`,
  `φ_{K'/K} = Ideal.herbrandFunction Q 𝔪_C` and `φ_{L/K'} = Ideal.herbrandFunction π.ker 𝔪_B`;
* `IsDiscreteValuationRing.herbrandPsi_eq_comp`: `ψ_{L/K} = ψ_{L/K'} ∘ ψ_{K'/K}`;
* `IsDiscreteValuationRing.herbrand_transitivity_properties`: both, as one conjunction;
* `IsDiscreteValuationRing.map_upperRamificationGroup_eq` (Fontaine–Ouyang, Proposition 1.73):
  `π(G^v) = Q^v` for every real `v`, that is `G^v H / H = (G/H)^v`.

The proof of Proposition 1.72 compares right derivatives, as the source compares derivatives:
for `u ≥ -1` and `t` slightly larger than `u`, Herbrand's theorem at `t` and at `0` give
`|G_t| = |Q_{φ_{L/K'}(t)}| |H_t|` and `|G_0| = |Q_0| |H_0|` (the kernel of `π` on `G_t` is
`H_t = G_t ∩ H`), so the right derivative `|G_t| / |G_0|` of `φ_{L/K}` at `u` is the product of
the right derivatives of `φ_{K'/K}` at `φ_{L/K'}(u)` and of `φ_{L/K'}` at `u`; both sides are `-1`
at `-1`, and `Ideal.eqOn_herbrandFunction_of_hasDerivWithinAt` concludes. Here the ratios
`|G_t| / |G_0|` replace the source's `|G_u| / e_{L/K}`, and no multiplicativity of ramification
indices is used.

## Scope

The page's setting (a finite Galois extension `L / K` of complete discretely valued fields with
perfect residue fields of characteristic `p`, `K' / K` a Galois subextension) is one instance, as
for Herbrand's theorem; its hypotheses are assumed here as there. The infinite case
(Fontaine–Ouyang, §1.3.4) is not covered.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.3,
  p. 28, Proposition 1.72 and its proof, the definition (1.43), and Proposition 1.73 and its proof.
-/

@[expose] public section

open IsLocalRing Filter Topology

/-- For a subgroup `K` of a finite group `G` and a homomorphism `π`,
`|K| = |π(K)| · |K ∩ ker π|`. -/
private theorem Subgroup.card_eq_card_map_mul_card_inf_ker {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (K : Subgroup G) :
    Nat.card K = Nat.card (K.map π) * Nat.card (K ⊓ π.ker : Subgroup G) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (π.domRestrict K).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (π.domRestrict K)).toEquiv,
    MonoidHom.domRestrict_range, MonoidHom.ker_domRestrict, inf_comm,
    ← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective K.subtype_injective]

namespace IsDiscreteValuationRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B]
  {A C : Type*} [CommRing A] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B] [Module.IsTorsionFree C B]
  [IsLocalHom (algebraMap C B)] [Module.Finite C B] [Module.Flat C B]
  [Algebra.HasSeparableResidueFieldsAt C B (maximalIdeal C)]
  {Q : Type*} [Group Q] [MulSemiringAction Q C] [SMulCommClass G A B] [SMulCommClass Q A C]
  [Finite G] [Finite Q]

omit [Finite Q] in
/-- `|G_t| = |Q_{φ_{L/K'}(t)}| · |H_t|` for every real `t`, from Herbrand's theorem. -/
private theorem card_ramificationGroup_eq (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (t : ℝ) :
    Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈t⌉) =
      Nat.card (Ideal.ramificationGroup Q (maximalIdeal C)
        ⌈Ideal.herbrandFunction π.ker (maximalIdeal B) t⌉) *
      Nat.card (Ideal.ramificationGroup π.ker (maximalIdeal B) ⌈t⌉) := by
  rw [Subgroup.card_eq_card_map_mul_card_inf_ker π,
    map_ramificationGroup_eq_ramificationGroup_herbrandFunction π hπ hsurj hx hy t,
    ← Ideal.map_ramificationGroup_subgroup,
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _)]

/-- **Transitivity of the Herbrand functions** (Fontaine–Ouyang, Proposition 1.72). In the setting
of `map_ramificationGroup_eq_ramificationGroup_herbrandFunction`, with `Q` finite,
`φ_{L/K} = φ_{K'/K} ∘ φ_{L/K'}` on `ℝ`, where `φ_{L/K} = Ideal.herbrandFunction G 𝔪_B`,
`φ_{K'/K} = Ideal.herbrandFunction Q 𝔪_C` and `φ_{L/K'} = Ideal.herbrandFunction π.ker 𝔪_B`. -/
theorem herbrandFunction_eq_comp (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    Ideal.herbrandFunction G (maximalIdeal B) =
      Ideal.herbrandFunction Q (maximalIdeal C) ∘
        Ideal.herbrandFunction π.ker (maximalIdeal B) := by
  set φH := Ideal.herbrandFunction π.ker (maximalIdeal B) with hφH
  set φQ := Ideal.herbrandFunction Q (maximalIdeal C) with hφQ
  have hcard := card_ramificationGroup_eq π hπ hsurj hx hy
  -- the right derivatives agree
  have hderiv : ∀ u : ℝ, -1 ≤ u → HasDerivWithinAt (φQ ∘ φH)
      ((Ideal.ramificationGroup G (maximalIdeal B) (⌊u⌋ + 1)).relIndex
        (Ideal.ramificationGroup G (maximalIdeal B) 0) : ℝ)⁻¹ (Set.Ici u) u := by
    intro u hu
    have h := (Ideal.hasDerivWithinAt_herbrandFunction_Ici Q (maximalIdeal C) (φH u)).comp u
      (Ideal.hasDerivWithinAt_herbrandFunction_Ici π.ker (maximalIdeal B) u)
      fun w hw => (Ideal.strictMono_herbrandFunction π.ker (maximalIdeal B)).monotone hw
    convert h using 1
    -- choose `t > u` with `⌈t⌉ = ⌊u⌋ + 1` and `⌈φH t⌉ = ⌊φH u⌋ + 1`
    have h1 : Set.Ioo u ((⌊u⌋ : ℝ) + 1) ∈ 𝓝[>] u := Ioo_mem_nhdsGT (Int.lt_floor_add_one u)
    have h2 : φH ⁻¹' Set.Iio ((⌊φH u⌋ : ℝ) + 1) ∈ 𝓝[>] u :=
      nhdsWithin_le_nhds ((Ideal.continuous_herbrandFunction π.ker _).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (Int.lt_floor_add_one _)))
    obtain ⟨t, ⟨htu, ht1⟩, ht2⟩ := (Filter.inter_mem h1 h2 |> Filter.nonempty_of_mem)
    have hφt : φH u < φH t := Ideal.strictMono_herbrandFunction π.ker _ htu
    have hct : ⌈t⌉ = ⌊u⌋ + 1 := Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith [Int.floor_le u], by push_cast; exact ht1.le⟩
    have hcφ : ⌈φH t⌉ = ⌊φH u⌋ + 1 := Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith [Int.floor_le (φH u)], by push_cast; exact (Set.mem_Iio.mp ht2).le⟩
    have ht0 : -1 < t := by linarith
    have hφu : -1 ≤ φH u := by
      have := (Ideal.strictMono_herbrandFunction π.ker (maximalIdeal B)).monotone hu
      rwa [Ideal.herbrandFunction_neg_one] at this
    have hφt0 : -1 < φH t := by linarith
    -- the three densities at `t` and `φH t`
    have dG := Ideal.herbrandDensity_eq_card_div G (maximalIdeal B) ht0
    have dH := Ideal.herbrandDensity_eq_card_div π.ker (maximalIdeal B) ht0
    have dQ := Ideal.herbrandDensity_eq_card_div Q (maximalIdeal C) hφt0
    simp only [Ideal.herbrandDensity] at dG dH dQ
    rw [hct] at dG dH
    rw [hcφ] at dQ
    rw [dG, dH, dQ]
    have hGt := hcard t
    rw [hct, show ⌈Ideal.herbrandFunction π.ker (maximalIdeal B) t⌉ = ⌊φH u⌋ + 1 from hcφ] at hGt
    have h0 := hcard 0
    rw [Int.ceil_zero, Ideal.herbrandFunction_zero, Int.ceil_zero] at h0
    rw [hGt, h0]
    have hQ0 : (Nat.card (Ideal.ramificationGroup Q (maximalIdeal C) 0) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hH0 : (Nat.card (Ideal.ramificationGroup π.ker (maximalIdeal B) 0) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    push_cast
    field_simp
  have heq := Ideal.eqOn_herbrandFunction_of_hasDerivWithinAt G (maximalIdeal B)
    ((Ideal.continuous_herbrandFunction Q _).comp
      (Ideal.continuous_herbrandFunction π.ker _)).continuousOn
    (by simp) hderiv
  funext u
  rcases le_or_gt (-1) u with hu | hu
  · exact (heq hu).symm
  · simp only [Function.comp_apply, hφH, hφQ]
    rw [Ideal.herbrandFunction_of_le_zero π.ker (maximalIdeal B) (u := u) (by linarith),
      Ideal.herbrandFunction_of_le_zero Q (maximalIdeal C) (u := u) (by linarith),
      Ideal.herbrandFunction_of_le_zero G (maximalIdeal B) (u := u) (by linarith)]

/-- **Transitivity of `ψ`** (Fontaine–Ouyang, Proposition 1.72). In the setting of
`herbrandFunction_eq_comp`, `ψ_{L/K} = ψ_{L/K'} ∘ ψ_{K'/K}` on `ℝ`, where `ψ_{L/K}`,
`ψ_{L/K'}` and `ψ_{K'/K}` are `Ideal.herbrandPsi` of `G` and `π.ker` at `𝔪_B` and of `Q` at
`𝔪_C`. -/
theorem herbrandPsi_eq_comp (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    Ideal.herbrandPsi G (maximalIdeal B) =
      Ideal.herbrandPsi π.ker (maximalIdeal B) ∘ Ideal.herbrandPsi Q (maximalIdeal C) := by
  funext v
  apply (Ideal.strictMono_herbrandFunction G (maximalIdeal B)).injective
  rw [Ideal.herbrandFunction_herbrandPsi, herbrandFunction_eq_comp π hπ hsurj hx hy]
  simp

/-- **The upper numbering is compatible with quotients** (Fontaine–Ouyang, Proposition 1.73). In
the setting of `herbrandFunction_eq_comp`, for every real `v`, the image under `π` of the upper
ramification group `G^v = upperRamificationGroup G 𝔪_B v` is `Q^v = upperRamificationGroup Q 𝔪_C v`,
that is `G^v H / H = (G/H)^v` with `G / H` identified with `Q` through `π`. -/
theorem map_upperRamificationGroup_eq (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (v : ℝ) :
    (Ideal.upperRamificationGroup G (maximalIdeal B) v).map π =
      Ideal.upperRamificationGroup Q (maximalIdeal C) v := by
  rw [Ideal.upperRamificationGroup, Ideal.upperRamificationGroup,
    map_ramificationGroup_eq_ramificationGroup_herbrandFunction π hπ hsurj hx hy,
    herbrandPsi_eq_comp π hπ hsurj hx hy, Function.comp_apply,
    Ideal.herbrandFunction_herbrandPsi]

/-- **Transitivity of the Herbrand functions** (Fontaine–Ouyang, §1.3.3, p. 28, Proposition 1.72:
`Φ_{L/K} = Φ_{K'/K} ∘ Φ_{L/K'}` and `Ψ_{L/K} = Ψ_{L/K'} ∘ Ψ_{K'/K}`). For a finite Galois
extension `L / K` and a Galois subextension `K' / K`, in the setting of
`herbrandFunction_eq_comp` (`B` and `C` the discrete valuation rings of `L` and `K'`, `G` acting on
`B`, `π : G →* Q` onto with kernel `Gal(L / K')`), the Herbrand functions satisfy
`φ_{L/K} = φ_{K'/K} ∘ φ_{L/K'}` and their inverses `ψ_{L/K} = ψ_{L/K'} ∘ ψ_{K'/K}`, on all of `ℝ`,
where `φ_{L/K}`, `φ_{K'/K}`, `φ_{L/K'}` are `Ideal.herbrandFunction` of `G` and `π.ker` at `𝔪_B`
and of `Q` at `𝔪_C`, and the `ψ` are `Ideal.herbrandPsi`. -/
theorem herbrand_transitivity_properties (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    {x : B} {y : C} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    Ideal.herbrandFunction G (maximalIdeal B) =
        Ideal.herbrandFunction Q (maximalIdeal C) ∘
          Ideal.herbrandFunction π.ker (maximalIdeal B) ∧
      Ideal.herbrandPsi G (maximalIdeal B) =
        Ideal.herbrandPsi π.ker (maximalIdeal B) ∘ Ideal.herbrandPsi Q (maximalIdeal C) :=
  ⟨herbrandFunction_eq_comp π hπ hsurj hx hy, herbrandPsi_eq_comp π hπ hsurj hx hy⟩

end IsDiscreteValuationRing
