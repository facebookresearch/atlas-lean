/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.HerbrandPhiIG
public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients

/-!
# Ramification groups in the upper numbering

Let a finite group `G` act on a commutative ring `B` by ring automorphisms, let `P` be an ideal of
`B`, let `G_i = Ideal.ramificationGroup G P i` (`i : ℤ`) be the lower ramification groups, with
`G_u = G_⌈u⌉` for real `u`, let `φ = Ideal.herbrandFunction G P` be the Herbrand function and
`ψ = Ideal.herbrandPsi G P` its inverse. This file defines the ramification groups in the upper
numbering

`G^v = G_{ψ(v)}`,

as `Ideal.upperRamificationGroup G P v` for every real `v`, and proves:

* `Ideal.upperRamificationGroup_herbrandFunction`: `G^{φ(u)} = G_u` for every real `u`;
* `Ideal.upperRamificationGroup_neg_one` and `Ideal.upperRamificationGroup_zero`: `G^{-1} = G` and
  `G^0 = G_0`;
* `Ideal.upperRamificationGroup_antitone`: `v ↦ G^v` is decreasing;
* `Ideal.exists_upperRamificationGroup_eq_bot`: for a finite group acting faithfully on a discrete
  valuation ring `B` and `P = 𝔪_B`, `G^v = 1` for all large `v`;
* `Ideal.herbrandPsi_eq_integral`: `ψ(v) = ∫_0^v (G^0 : G^w) dw` for every real `v`, the index
  `(G^0 : G^w)` being the relative index of `G^w` in `G^0`;
* `Ideal.upperRamificationGroup_properties`: five of these clauses together, the reindexing
  `G^{φ(u)} = G_u`, the two endpoint identities `G^{-1} = G` and `G^0 = G_0`, the eventual
  triviality `G^v = 1` and the integral formula for `ψ`, for a finite group acting faithfully on a
  discrete valuation ring and its maximal ideal; antitonicity is proved separately.

These are (1.43), the three assertions after it, and (1.44) of Fontaine–Ouyang.

## Scope

The setting is a finite group acting on a commutative ring with an ideal, and a discrete valuation
ring with a faithful action for `G^v = 1` at large `v`; the page's setting (a finite Galois
extension `L / K` of complete discretely valued fields with perfect residue fields of
characteristic `p`, `G = Gal(L / K)` acting on `𝒪_L`, `P = 𝔪_L`) is one instance, the action of
`Gal(L / K)` on `𝒪_L` being faithful. The groups `G^v` are defined for every real `v`; for `v ≤ 0`
they are the lower groups `G_⌈v⌉`. Compatibility with quotients (Fontaine–Ouyang, Proposition 1.73)
is not covered: it needs Herbrand's theorem and the transitivity of the Herbrand functions.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.3,
  p. 28, the definition (1.43) of the ramification groups in upper numbering, "Then
  `G^{Φ(u)} = G_u`. We have `G^{−1} = G`, `G^0 = G_0` and `G^v = 1` for `v ≫ 0`", and the formula
  (1.44).
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Ideal

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)
  [Finite G]

/-- **Ramification groups in the upper numbering** (Fontaine–Ouyang, (1.43)). For a finite group
`G` acting on a commutative ring `B` by ring automorphisms, an ideal `P` of `B` and a real number
`v`, `upperRamificationGroup G P v` is `G^v = G_{ψ(v)}`, the lower ramification group
`ramificationGroup G P ⌈ψ(v)⌉`, where `ψ = herbrandPsi G P` is the inverse of the Herbrand
function. -/
noncomputable def upperRamificationGroup (v : ℝ) : Subgroup G :=
  ramificationGroup G P ⌈herbrandPsi G P v⌉

-- `G^v = G_{⌈ψ(v)⌉}`, the definition of the upper numbering.
theorem upperRamificationGroup_eq (v : ℝ) :
    upperRamificationGroup G P v = ramificationGroup G P ⌈herbrandPsi G P v⌉ :=
  rfl

/-- **`G^{φ(u)} = G_u`** (Fontaine–Ouyang, §1.3.3, p. 28, after (1.43)). For a finite group `G`
and every real `u`, the upper ramification group at `φ(u)` is the lower ramification group
`G_u = ramificationGroup G P ⌈u⌉`, where `φ = herbrandFunction G P`. -/
theorem upperRamificationGroup_herbrandFunction (u : ℝ) :
    upperRamificationGroup G P (herbrandFunction G P u) = ramificationGroup G P ⌈u⌉ := by
  rw [upperRamificationGroup, herbrandPsi_herbrandFunction]

/-- For a finite group `G` and `v ≤ 0`, `G^v = G_v = ramificationGroup G P ⌈v⌉`, since `ψ` is the
identity on `(-∞, 0]`. -/
theorem upperRamificationGroup_of_le_zero {v : ℝ} (hv : v ≤ 0) :
    upperRamificationGroup G P v = ramificationGroup G P ⌈v⌉ := by
  rw [upperRamificationGroup, herbrandPsi_of_le_zero G P hv]

/-- **`G^{-1} = G`** (Fontaine–Ouyang, §1.3.3, p. 28). For a finite group `G`, the upper
ramification group at `-1` is the whole group. -/
@[simp]
theorem upperRamificationGroup_neg_one : upperRamificationGroup G P (-1) = ⊤ := by
  rw [upperRamificationGroup_of_le_zero G P (by norm_num)]
  have h : ⌈(-1 : ℝ)⌉ = -1 := by
    have := Int.ceil_intCast (R := ℝ) (-1)
    push_cast at this
    exact this
  rw [h, ramificationGroup_neg_one]

/-- **`G^0 = G_0`** (Fontaine–Ouyang, §1.3.3, p. 28). For a finite group `G`, the upper
ramification group at `0` is the lower ramification group `G_0`. -/
@[simp]
theorem upperRamificationGroup_zero :
    upperRamificationGroup G P 0 = ramificationGroup G P 0 := by
  rw [upperRamificationGroup_of_le_zero G P le_rfl, Int.ceil_zero]

/-- For a finite group `G`, the upper ramification groups decrease: `v ≤ w` implies
`G^w ≤ G^v`. -/
theorem upperRamificationGroup_antitone : Antitone (upperRamificationGroup G P) :=
  fun _ _ h => ramificationGroup_antitone G P
    (Int.ceil_mono ((strictMono_herbrandPsi G P).monotone h))

/-- For a finite group `G` acting on a local ring `B`, every upper ramification group at the
maximal ideal `𝔪_B` is a normal subgroup. -/
instance upperRamificationGroup_maximalIdeal_normal [IsLocalRing B] (v : ℝ) :
    (upperRamificationGroup G (IsLocalRing.maximalIdeal B) v).Normal :=
  IsLocalRing.ramificationGroup_maximalIdeal_normal G _

/-- **`G^v = 1` for large `v`** (Fontaine–Ouyang, §1.3.3, p. 28). For a finite group `G` acting
faithfully by ring automorphisms on a discrete valuation ring `B`, there is a real `v₀` with
`G^v = 1` at `P = 𝔪_B` for every `v ≥ v₀`. -/
theorem exists_upperRamificationGroup_eq_bot [IsDomain B] [IsDiscreteValuationRing B]
    [FaithfulSMul G B] :
    ∃ v₀ : ℝ, ∀ v, v₀ ≤ v → upperRamificationGroup G (IsLocalRing.maximalIdeal B) v = ⊥ := by
  obtain ⟨N, hN⟩ := exists_ramificationGroup_eq_bot (G := G) (B := B)
  refine ⟨herbrandFunction G (IsLocalRing.maximalIdeal B) N, fun v hv => ?_⟩
  have h1 : (N : ℝ) ≤ herbrandPsi G (IsLocalRing.maximalIdeal B) v := by
    have := (strictMono_herbrandPsi G (IsLocalRing.maximalIdeal B)).monotone hv
    rwa [herbrandPsi_herbrandFunction] at this
  have h2 : (N : ℤ) ≤ ⌈herbrandPsi G (IsLocalRing.maximalIdeal B) v⌉ := by
    exact_mod_cast h1.trans (Int.le_ceil _)
  rw [eq_bot_iff, ← hN]
  exact ramificationGroup_antitone G _ h2

/-- In a finite group, every relative index is nonzero. -/
private theorem relIndex_ne_zero' (H K : Subgroup G) : H.relIndex K ≠ 0 :=
  Subgroup.index_ne_zero_of_finite (H := H.subgroupOf K)

/-- For a finite group `G`, the integrand `w ↦ (G^0 : G^w)` of (1.44), the relative index of
`G^w` in `G^0` as a real number, is monotone. -/
theorem monotone_relIndex_upperRamificationGroup :
    Monotone fun w : ℝ =>
      ((upperRamificationGroup G P w).relIndex (upperRamificationGroup G P 0) : ℝ) := by
  intro s t hst
  have hle : upperRamificationGroup G P t ≤ upperRamificationGroup G P s :=
    upperRamificationGroup_antitone G P hst
  have hdvd := Subgroup.relIndex_dvd_of_le_left (upperRamificationGroup G P 0) hle
  dsimp only
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (relIndex_ne_zero' G _ _)) hdvd

/-- **`ψ` as an integral** (Fontaine–Ouyang, (1.44)). For a finite group `G` and every real `v`,
`ψ(v) = ∫_0^v (G^0 : G^w) dw`, where `ψ = herbrandPsi G P` and `(G^0 : G^w)` is the relative index
of `G^w = upperRamificationGroup G P w` in `G^0`. -/
theorem herbrandPsi_eq_integral (v : ℝ) :
    herbrandPsi G P v = ∫ w in (0 : ℝ)..v,
      ((upperRamificationGroup G P w).relIndex (upperRamificationGroup G P 0) : ℝ) := by
  set d : ℝ → ℝ := fun w =>
    ((upperRamificationGroup G P w).relIndex (upperRamificationGroup G P 0) : ℝ) with hd_def
  have hmono : Monotone d := monotone_relIndex_upperRamificationGroup G P
  have hint : ∀ a b : ℝ, IntervalIntegrable d volume a b := fun _ _ => hmono.intervalIntegrable
  rcases le_total v 0 with hv | hv
  · rw [herbrandPsi_of_le_zero G P hv, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    intro t ht
    rw [Set.uIcc_of_ge hv] at ht
    dsimp only
    rw [Subgroup.relIndex_eq_one.mpr ?_, Nat.cast_one]
    rw [upperRamificationGroup_zero, upperRamificationGroup_of_le_zero G P ht.2]
    exact ramificationGroup_antitone G P (Int.ceil_nonpos.mpr ht.2)
  · set F : ℝ → ℝ := fun x => ∫ w in (0 : ℝ)..x, d w with hF_def
    have hF : ∀ x : ℝ, HasDerivWithinAt F
        ((ramificationGroup G P (⌊herbrandPsi G P x⌋ + 1)).relIndex
          (ramificationGroup G P 0) : ℝ) (Set.Ici x) x := by
      intro x
      have hev : d =ᶠ[𝓝[>] x] fun _ =>
          ((ramificationGroup G P (⌊herbrandPsi G P x⌋ + 1)).relIndex
            (ramificationGroup G P 0) : ℝ) := by
        have hmem : herbrandPsi G P ⁻¹' Set.Iio ((⌊herbrandPsi G P x⌋ : ℝ) + 1) ∈ 𝓝 x :=
          (continuous_herbrandPsi G P).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (Int.lt_floor_add_one _))
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw hxw
        have hlt : herbrandPsi G P x < herbrandPsi G P w := strictMono_herbrandPsi G P hxw
        have hc : ⌈herbrandPsi G P w⌉ = ⌊herbrandPsi G P x⌋ + 1 :=
          Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [Int.floor_le (herbrandPsi G P x)],
            by push_cast; exact (Set.mem_Iio.mp hw).le⟩
        simp only [hd_def, upperRamificationGroup_zero]
        rw [upperRamificationGroup, hc]
      exact intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (hint 0 x)
        hmono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
        ((tendsto_const_nhds.congr' hev.symm).mono_left inf_le_left)
    have hcomp : ∀ u : ℝ,
        HasDerivWithinAt (fun u => F (herbrandFunction G P u)) 1 (Set.Ici u) u := by
      intro u
      have h1 := hF (herbrandFunction G P u)
      rw [herbrandPsi_herbrandFunction] at h1
      have h2 := h1.comp u (hasDerivWithinAt_herbrandFunction_Ici G P u)
        fun y hy => (strictMono_herbrandFunction G P).monotone hy
      have hne : ((ramificationGroup G P (⌊u⌋ + 1)).relIndex
          (ramificationGroup G P 0) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (relIndex_ne_zero' G _ _)
      rw [mul_inv_cancel₀ hne] at h2
      exact h2
    have hpsi : 0 ≤ herbrandPsi G P v := by
      have := (strictMono_herbrandPsi G P).monotone hv
      rwa [herbrandPsi_of_le_zero G P le_rfl] at this
    have hFc : Continuous F := intervalIntegral.continuous_primitive hint 0
    have key := eq_of_has_deriv_right_eq (f := fun u => F (herbrandFunction G P u))
      (g := fun u => u) (f' := fun _ => 1) (a := 0) (b := herbrandPsi G P v)
      (fun u _ => hcomp u) (fun u _ => hasDerivWithinAt_id u (Set.Ici u))
      (hFc.comp (continuous_herbrandFunction G P)).continuousOn continuous_id.continuousOn
      (by simp [hF_def]) (herbrandPsi G P v) ⟨hpsi, le_rfl⟩
    simp only [herbrandFunction_herbrandPsi] at key
    exact key.symm

/-- **The ramification groups in the upper numbering of a finite Galois extension**
(Fontaine–Ouyang, §1.3.3, p. 28: (1.43), "Then `G^{Φ(u)} = G_u`. We have `G^{−1} = G`,
`G^0 = G_0` and `G^v = 1` for `v ≫ 0`", and (1.44)). Let a finite group `G` act faithfully by ring
automorphisms on a discrete valuation ring `B` with maximal ideal `𝔪_B`, let
`G_u = ramificationGroup G 𝔪_B ⌈u⌉` for real `u`, `φ = herbrandFunction G 𝔪_B`,
`ψ = herbrandPsi G 𝔪_B` its inverse, and `G^v = upperRamificationGroup G 𝔪_B v = G_{ψ(v)}`.
Then `G^{φ(u)} = G_u` for every real `u`; `G^{-1} = G`; `G^0 = G_0`; there is `v₀` with `G^v = 1`
for every `v ≥ v₀`; and `ψ(v) = ∫_0^v (G^0 : G^w) dw` for every real `v`, `(G^0 : G^w)` being the
relative index of `G^w` in `G^0`. This theorem only treats the maximal ideal of a DVR. The four
separate lemmas listed below, not this bundled theorem, prove the reindexing, endpoint and integral
identities for an arbitrary ideal: `upperRamificationGroup_herbrandFunction`,
`upperRamificationGroup_neg_one`, `upperRamificationGroup_zero` and `herbrandPsi_eq_integral`. -/
theorem upperRamificationGroup_properties [IsDomain B] [IsDiscreteValuationRing B]
    [FaithfulSMul G B] :
    (∀ u : ℝ, upperRamificationGroup G (IsLocalRing.maximalIdeal B)
        (herbrandFunction G (IsLocalRing.maximalIdeal B) u) =
          ramificationGroup G (IsLocalRing.maximalIdeal B) ⌈u⌉) ∧
      upperRamificationGroup G (IsLocalRing.maximalIdeal B) (-1) = ⊤ ∧
      upperRamificationGroup G (IsLocalRing.maximalIdeal B) 0 =
        ramificationGroup G (IsLocalRing.maximalIdeal B) 0 ∧
      (∃ v₀ : ℝ, ∀ v, v₀ ≤ v → upperRamificationGroup G (IsLocalRing.maximalIdeal B) v = ⊥) ∧
      ∀ v : ℝ, herbrandPsi G (IsLocalRing.maximalIdeal B) v = ∫ w in (0 : ℝ)..v,
        ((upperRamificationGroup G (IsLocalRing.maximalIdeal B) w).relIndex
          (upperRamificationGroup G (IsLocalRing.maximalIdeal B) 0) : ℝ) :=
  ⟨upperRamificationGroup_herbrandFunction G _, upperRamificationGroup_neg_one G _,
    upperRamificationGroup_zero G _, exists_upperRamificationGroup_eq_bot G,
    herbrandPsi_eq_integral G _⟩

end Ideal
