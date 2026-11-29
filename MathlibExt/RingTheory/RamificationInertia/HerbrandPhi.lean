/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.HerbrandFunction
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The Herbrand function `φ`

Let a group `G` act on a commutative ring `B` by ring automorphisms, let `P` be an ideal of `B`,
and let `G_i = Ideal.ramificationGroup G P i` (`i : ℤ`) be the lower ramification groups. For a
real number `t` put `G_t = G_⌈t⌉`. This file defines the Herbrand function

`φ(u) = ∫_0^u dt / (G_0 : G_t)`,

as `Ideal.herbrandFunction G P u` for every real `u`, the integrand `1 / (G_0 : G_t)` being
`Ideal.herbrandDensity G P t`, the inverse of the relative index of `G_t` in `G_0`. For `t ≤ 0`
the group `G_t` contains `G_0`, so the integrand is `1`. This is (1.39) of J.-M. Fontaine and
Y. Ouyang, *Theory of p-adic Galois Representations*, for `L / K` a finite Galois extension of
local fields, `G = Gal(L / K)` acting on `B = 𝒪_L` and `P = 𝔪_L`; there `φ` is considered on
`[-1, +∞)`, and here it is defined on all of `ℝ`.

## Main results

For a finite group `G`, with `g_i = |G_i|`:

* `Ideal.herbrandFunction_of_le_zero`: `φ(u) = u` for `u ≤ 0`, in particular
  `Ideal.herbrandFunction_zero` and `Ideal.herbrandFunction_neg_one` (`φ(0) = 0`,
  `φ(-1) = -1`); this one needs no finiteness;
* `Ideal.herbrandFunction_eq`: for an integer `m ≥ 0` and `m ≤ u ≤ m + 1`,
  `φ(u) = (g_1 + ⋯ + g_m + (u - m) g_{m+1}) / g_0` (Fontaine–Ouyang, (1.40));
* `Ideal.herbrandFunction_natCast_add_one`: `φ(m) + 1 = (g_0 + ⋯ + g_m) / g_0`
  (Fontaine–Ouyang, (1.41));
* `Ideal.continuous_herbrandFunction`, `Ideal.strictMono_herbrandFunction` and
  `Ideal.concaveOn_herbrandFunction`: `φ` is continuous, strictly increasing and concave on `ℝ`;
* `Ideal.image_herbrandFunction_Ici`: `φ` maps `[-1, +∞)` onto `[-1, +∞)`;
* `Ideal.hasDerivWithinAt_herbrandFunction_Iic`, `Ideal.hasDerivWithinAt_herbrandFunction_Ici`
  and `Ideal.hasDerivAt_herbrandFunction`: the left derivative of `φ` at `u` is
  `1 / (G_0 : G_u)`, the right derivative is `1 / (G_0 : G_{⌊u⌋+1})`, which is `1 / (G_0 : G_u)`
  for `u ∉ ℤ` and `1 / (G_0 : G_{u+1})` for `u ∈ ℤ`, and `φ` is differentiable with derivative
  `1 / (G_0 : G_u)` at every `u ∉ ℤ` (Fontaine–Ouyang, Proposition 1.69 (2)).

`IsDiscreteValuationRing.mem_ramificationGroup_ceil_iff` gives `s ∈ G_u ↔ i_G(s) ≥ u + 1` for a
discrete valuation ring with a generator. The general fact `Antitone.concaveOn_intervalIntegral`
(a primitive of an antitone function is concave) is proved on the way.

## Scope

The setting is a group acting on a commutative ring with an ideal; the page's setting (a finite
Galois extension of complete discretely valued fields with perfect residue fields of
characteristic `p`, with `P = 𝔪_L`) is one instance. Piecewise linearity is the content of
`Ideal.herbrandFunction_of_le_zero` and `Ideal.herbrandFunction_eq` (an affine formula on
`(-∞, 0]` and on each `[m, m + 1]`). Not covered: the continuity of the inverse `ψ`, the
characterization of `φ` by the properties of Proposition 1.69, and the formula of `φ` through
`i_G` (Fontaine–Ouyang, Proposition 1.70).

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.3,
  p. 26, the groups `G_u`, the function `Φ` (1.39) with its convention on `[-1, 0]`, and the
  formulas (1.40) and (1.41); pp. 26–27, Proposition 1.69.
-/

@[expose] public section

open MeasureTheory Filter Topology

/-- **A primitive of an antitone function is concave.** For an antitone `f : ℝ → ℝ` and `a : ℝ`,
the function `x ↦ ∫ t in a..x, f t` is concave on `ℝ`. -/
theorem Antitone.concaveOn_intervalIntegral {f : ℝ → ℝ} (hf : Antitone f) (a : ℝ) :
    ConcaveOn ℝ Set.univ fun x => ∫ t in a..x, f t := by
  have hi : ∀ b c : ℝ, IntervalIntegrable f volume b c := fun b c => hf.intervalIntegrable
  refine concaveOn_iff_slope_anti_adjacent.mpr ⟨convex_univ, fun x y z _ _ hxy hyz => ?_⟩
  have h1 : (∫ t in a..z, f t) - ∫ t in a..y, f t = ∫ t in y..z, f t :=
    intervalIntegral.integral_interval_sub_left (hi a z) (hi a y)
  have h2 : (∫ t in a..y, f t) - ∫ t in a..x, f t = ∫ t in x..y, f t :=
    intervalIntegral.integral_interval_sub_left (hi a y) (hi a x)
  have h3 : ∫ t in y..z, f t ≤ ∫ _ in y..z, f y :=
    intervalIntegral.integral_mono_on hyz.le (hi y z) intervalIntegrable_const
      fun t ht => hf ht.1
  have h4 : ∫ _ in x..y, f y ≤ ∫ t in x..y, f t :=
    intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const (hi x y)
      fun t ht => hf ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
  rw [h1, h2, div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  have h5 := mul_le_mul_of_nonneg_right h3 (sub_pos.mpr hxy).le
  have h6 := mul_le_mul_of_nonneg_right h4 (sub_pos.mpr hyz).le
  linarith

namespace Ideal

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- **The integrand `1 / (G_0 : G_t)`.** For a group `G` acting on a commutative ring `B` by ring
automorphisms, an ideal `P` of `B` and a real number `t`, `herbrandDensity G P t` is the inverse of
the relative index of `G_t = ramificationGroup G P ⌈t⌉` in `G_0 = ramificationGroup G P 0` (the
index of `G_t ∩ G_0` in `G_0`). It is `1` for `t ≤ 0` (`herbrandDensity_of_le_zero`), and
`g_⌈t⌉ / g_0` for `t > -1` and finite `G` (`herbrandDensity_eq_card_div`). -/
noncomputable def herbrandDensity (t : ℝ) : ℝ :=
  ((ramificationGroup G P ⌈t⌉).relIndex (ramificationGroup G P 0) : ℝ)⁻¹

/-- **The Herbrand function** (Fontaine–Ouyang, (1.39)). For a group `G` acting on a commutative
ring `B` by ring automorphisms and an ideal `P` of `B`, `herbrandFunction G P u` is
`∫_0^u dt / (G_0 : G_t)`, where `G_t = ramificationGroup G P ⌈t⌉`, for every real `u`. -/
noncomputable def herbrandFunction (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, herbrandDensity G P t

/-- For `t ≤ 0`, `1 / (G_0 : G_t) = 1`, since `G_t` contains `G_0`. -/
theorem herbrandDensity_of_le_zero {t : ℝ} (ht : t ≤ 0) : herbrandDensity G P t = 1 := by
  rw [herbrandDensity, Subgroup.relIndex_eq_one.mpr
    (ramificationGroup_antitone G P (Int.ceil_nonpos.mpr ht)), Nat.cast_one, inv_one]

/-- `φ(u) = u` for every `u ≤ 0` (Fontaine–Ouyang, §1.3.3, after (1.39), on `[-1, 0]`). -/
theorem herbrandFunction_of_le_zero {u : ℝ} (hu : u ≤ 0) : herbrandFunction G P u = u := by
  rw [herbrandFunction, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  intro t ht
  rw [Set.uIcc_of_ge hu] at ht
  exact herbrandDensity_of_le_zero G P ht.2

/-- `φ(0) = 0` (Fontaine–Ouyang, Proposition 1.69 (1)). -/
@[simp]
theorem herbrandFunction_zero : herbrandFunction G P 0 = 0 :=
  herbrandFunction_of_le_zero G P le_rfl

/-- `φ(-1) = -1` (Fontaine–Ouyang, Proposition 1.69 (1)). -/
@[simp]
theorem herbrandFunction_neg_one : herbrandFunction G P (-1) = -1 :=
  herbrandFunction_of_le_zero G P (by norm_num)

variable [Finite G]

/-- In a finite group, every relative index is positive. -/
private theorem relIndex_pos (H K : Subgroup G) : 0 < H.relIndex K :=
  Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H.subgroupOf K))

omit [Finite G] in
/-- For subgroups `H ≤ K` of a group, `(K : H) * |H| = |K|`. -/
private theorem relIndex_mul_card {H K : Subgroup G} (h : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv, mul_comm]
  exact (H.subgroupOf K).card_mul_index

/-- For a finite group `G` and `t > -1`, `1 / (G_0 : G_t) = g_⌈t⌉ / g_0`, where
`g_i = |ramificationGroup G P i|`. -/
theorem herbrandDensity_eq_card_div {t : ℝ} (ht : -1 < t) :
    herbrandDensity G P t =
      (Nat.card (ramificationGroup G P ⌈t⌉) : ℝ) / Nat.card (ramificationGroup G P 0) := by
  have h0 : (0 : ℤ) ≤ ⌈t⌉ := by
    have : (-1 : ℤ) < ⌈t⌉ := Int.lt_ceil.mpr (by exact_mod_cast ht)
    omega
  have hmul := relIndex_mul_card G (ramificationGroup_antitone G P h0)
  have hne : (Nat.card (ramificationGroup G P ⌈t⌉) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [herbrandDensity, ← hmul, Nat.cast_mul, div_mul_cancel_right₀ hne]

/-- For a finite group `G`, `1 / (G_0 : G_t) > 0` for every real `t`. -/
theorem herbrandDensity_pos (t : ℝ) : 0 < herbrandDensity G P t :=
  inv_pos.mpr (Nat.cast_pos.mpr (relIndex_pos G _ _))

/-- For a finite group `G`, `t ↦ 1 / (G_0 : G_t)` is antitone. -/
theorem herbrandDensity_antitone : Antitone (herbrandDensity G P) := by
  intro s t hst
  have hle : ramificationGroup G P ⌈t⌉ ≤ ramificationGroup G P ⌈s⌉ :=
    ramificationGroup_antitone G P (Int.ceil_mono hst)
  have hdvd := Subgroup.relIndex_dvd_of_le_left (ramificationGroup G P 0) hle
  have hle' := Nat.le_of_dvd (relIndex_pos G _ _) hdvd
  exact inv_anti₀ (Nat.cast_pos.mpr (relIndex_pos G _ _)) (by exact_mod_cast hle')

/-- For a finite group `G`, `t ↦ 1 / (G_0 : G_t)` is integrable on every interval. -/
theorem intervalIntegrable_herbrandDensity (a b : ℝ) :
    IntervalIntegrable (herbrandDensity G P) volume a b :=
  (herbrandDensity_antitone G P).intervalIntegrable

/-- The integral of `1 / (G_0 : G_t)` from `m` to `u ∈ [m, m + 1]` is `(u - m) g_{m+1} / g_0`. -/
private theorem integral_herbrandDensity_of_mem (m : ℕ) {u : ℝ} (hm : (m : ℝ) ≤ u)
    (hu : u ≤ m + 1) :
    ∫ t in (m : ℝ)..u, herbrandDensity G P t =
      (u - m) * ((Nat.card (ramificationGroup G P (m + 1)) : ℝ) /
        Nat.card (ramificationGroup G P 0)) := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ =>
      (Nat.card (ramificationGroup G P (m + 1)) : ℝ) / Nat.card (ramificationGroup G P 0)) ?_,
    intervalIntegral.integral_const, smul_eq_mul]
  refine Eventually.of_forall fun t ht => ?_
  rw [Set.uIoc_of_le hm] at ht
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : ⌈t⌉ = (m : ℤ) + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  rw [herbrandDensity_eq_card_div G P (by linarith [ht.1]), hc]

/-- **The Herbrand function on `[m, m + 1]`** (Fontaine–Ouyang, (1.40)). For a finite group `G`,
an integer `m ≥ 0` and `m ≤ u ≤ m + 1`,
`φ(u) = (g_1 + ⋯ + g_m + (u - m) g_{m+1}) / g_0`, where `g_i = |ramificationGroup G P i|`. -/
theorem herbrandFunction_eq (m : ℕ) {u : ℝ} (hm : (m : ℝ) ≤ u) (hu : u ≤ m + 1) :
    herbrandFunction G P u =
      ((∑ i ∈ Finset.range m, (Nat.card (ramificationGroup G P (i + 1)) : ℝ)) +
        (u - m) * Nat.card (ramificationGroup G P (m + 1))) /
        Nat.card (ramificationGroup G P 0) := by
  have hi := intervalIntegrable_herbrandDensity G P
  have hsum : ∫ t in (0 : ℝ)..m, herbrandDensity G P t =
      ∑ i ∈ Finset.range m, (Nat.card (ramificationGroup G P (i + 1)) : ℝ) /
        Nat.card (ramificationGroup G P 0) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := herbrandDensity G P)
      (μ := volume) (a := fun k : ℕ => (k : ℝ)) (n := m) fun k _ => hi _ _
    simp only [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_succ, integral_herbrandDensity_of_mem G P k (by linarith) le_rfl]
    ring
  rw [herbrandFunction, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 m) (hi m u),
    hsum, integral_herbrandDensity_of_mem G P m hm hu, add_div, Finset.sum_div]
  ring

/-- **The Herbrand function at integers** (Fontaine–Ouyang, (1.41)). For a finite group `G` and
an integer `m ≥ 0`, `φ(m) + 1 = (g_0 + g_1 + ⋯ + g_m) / g_0`, where
`g_i = |ramificationGroup G P i|`. -/
theorem herbrandFunction_natCast_add_one (m : ℕ) :
    herbrandFunction G P m + 1 =
      (∑ i ∈ Finset.range (m + 1), (Nat.card (ramificationGroup G P i) : ℝ)) /
        Nat.card (ramificationGroup G P 0) := by
  have h0 : (Nat.card (ramificationGroup G P 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [herbrandFunction_eq G P m le_rfl (by linarith), Finset.sum_range_succ', sub_self, zero_mul,
    add_zero]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  rw [add_div _ (Nat.card (ramificationGroup G P 0) : ℝ), div_self h0]

/-- For a finite group `G`, the Herbrand function is continuous on `ℝ`
(Fontaine–Ouyang, Proposition 1.69). -/
theorem continuous_herbrandFunction : Continuous (herbrandFunction G P) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_herbrandDensity G P) 0

/-- For a finite group `G`, the Herbrand function is strictly increasing on `ℝ`
(Fontaine–Ouyang, Proposition 1.69, "increasing"). -/
theorem strictMono_herbrandFunction : StrictMono (herbrandFunction G P) := by
  intro x y hxy
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_herbrandDensity G P x y) (fun t _ => herbrandDensity_pos G P t) hxy
  have e := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_herbrandDensity G P 0 y) (intervalIntegrable_herbrandDensity G P 0 x)
  unfold herbrandFunction
  linarith

/-- For a finite group `G`, the Herbrand function is concave on `ℝ`
(Fontaine–Ouyang, Proposition 1.69): it is a primitive of the antitone function
`t ↦ 1 / (G_0 : G_t)`. -/
theorem concaveOn_herbrandFunction : ConcaveOn ℝ Set.univ (herbrandFunction G P) :=
  (herbrandDensity_antitone G P).concaveOn_intervalIntegral 0

/-- For a finite group `G`, the Herbrand function maps `[-1, +∞)` onto `[-1, +∞)`; with
`strictMono_herbrandFunction` and `continuous_herbrandFunction`, it is a continuous bijection of
`[-1, +∞)` onto itself (Fontaine–Ouyang, §1.3.3, p. 27, after Theorem 1.71). -/
theorem image_herbrandFunction_Ici :
    herbrandFunction G P '' Set.Ici (-1) = Set.Ici (-1) := by
  refine Set.Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [Set.mem_Ici, ← herbrandFunction_neg_one G P]
    exact (strictMono_herbrandFunction G P).monotone hu
  have hg0 : (0 : ℝ) < Nat.card (ramificationGroup G P 0) := Nat.cast_pos.mpr Nat.card_pos
  set m := ⌈(v + 1) * Nat.card (ramificationGroup G P 0)⌉₊
  have hsum : ((m + 1 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (Nat.card (ramificationGroup G P i) : ℝ) := by
    have := Finset.sum_le_sum (s := Finset.range (m + 1)) (f := fun _ => (1 : ℝ))
      (g := fun i : ℕ => (Nat.card (ramificationGroup G P i) : ℝ))
      fun i _ => by exact_mod_cast Nat.card_pos
    simpa using this
  have hvm : v ≤ herbrandFunction G P m := by
    have h := herbrandFunction_natCast_add_one G P m
    rw [eq_div_iff hg0.ne'] at h
    have hm : (v + 1) * Nat.card (ramificationGroup G P 0) ≤ m := Nat.le_ceil _
    push_cast at hsum
    nlinarith
  have hle : (-1 : ℝ) ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hle
    (continuous_herbrandFunction G P).continuousOn
    (by rw [herbrandFunction_neg_one]; exact ⟨hv, hvm⟩)
  exact ⟨u, hu.1, rfl⟩

/-- **The left derivative of `φ`** (Fontaine–Ouyang, Proposition 1.69 (2)). For a finite group
`G` and every real `u`, the derivative of the Herbrand function at `u` within `(-∞, u]` is
`1 / (G_0 : G_u)`. -/
theorem hasDerivWithinAt_herbrandFunction_Iic (u : ℝ) :
    HasDerivWithinAt (herbrandFunction G P) (herbrandDensity G P u) (Set.Iic u) u := by
  have hev : herbrandDensity G P =ᶠ[𝓝[≤] u] fun _ => herbrandDensity G P u := by
    have hmem : Set.Ioc ((⌈u⌉ : ℝ) - 1) u ∈ 𝓝[≤] u :=
      Ioc_mem_nhdsLE (by linarith [Int.ceil_lt_add_one u])
    filter_upwards [hmem] with t ht
    unfold herbrandDensity
    rw [show ⌈t⌉ = ⌈u⌉ from Int.ceil_eq_iff.mpr ⟨ht.1, ht.2.trans (Int.le_ceil u)⟩]
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_herbrandDensity G P 0 u)
    (herbrandDensity_antitone G P).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousWithinAt_const.congr_of_eventuallyEq hev rfl)

/-- **The right derivative of `φ`** (Fontaine–Ouyang, Proposition 1.69 (2)). For a finite group
`G` and every real `u`, the derivative of the Herbrand function at `u` within `[u, +∞)` is
`1 / (G_0 : G_{⌊u⌋+1})`; this is `1 / (G_0 : G_u)` for `u ∉ ℤ` and `1 / (G_0 : G_{u+1})` for
`u ∈ ℤ` (`hasDerivWithinAt_herbrandFunction_Ici_intCast`). -/
theorem hasDerivWithinAt_herbrandFunction_Ici (u : ℝ) :
    HasDerivWithinAt (herbrandFunction G P)
      ((ramificationGroup G P (⌊u⌋ + 1)).relIndex (ramificationGroup G P 0) : ℝ)⁻¹
      (Set.Ici u) u := by
  have hev : herbrandDensity G P =ᶠ[𝓝[>] u] fun _ =>
      ((ramificationGroup G P (⌊u⌋ + 1)).relIndex (ramificationGroup G P 0) : ℝ)⁻¹ := by
    have hmem : Set.Ioo u ((⌊u⌋ : ℝ) + 1) ∈ 𝓝[>] u :=
      Ioo_mem_nhdsGT (Int.lt_floor_add_one u)
    filter_upwards [hmem] with t ht
    unfold herbrandDensity
    rw [show ⌈t⌉ = ⌊u⌋ + 1 from Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith [Int.floor_le u, ht.1], by push_cast; exact ht.2.le⟩]
  exact intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (intervalIntegrable_herbrandDensity G P 0 u)
    (herbrandDensity_antitone G P).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    ((tendsto_const_nhds.congr' hev.symm).mono_left inf_le_left)

/-- **The right derivative of `φ` at an integer** (Fontaine–Ouyang, Proposition 1.69 (2)). For a
finite group `G` and an integer `n`, the derivative of the Herbrand function at `n` within
`[n, +∞)` is `1 / (G_0 : G_{n+1})`. -/
theorem hasDerivWithinAt_herbrandFunction_Ici_intCast (n : ℤ) :
    HasDerivWithinAt (herbrandFunction G P)
      ((ramificationGroup G P (n + 1)).relIndex (ramificationGroup G P 0) : ℝ)⁻¹
      (Set.Ici (n : ℝ)) n := by
  simpa using hasDerivWithinAt_herbrandFunction_Ici G P (n : ℝ)

/-- **The derivative of `φ` off the integers** (Fontaine–Ouyang, Proposition 1.69 (2)). For a
finite group `G` and a real `u` that is not an integer, the Herbrand function is differentiable at
`u` with derivative `1 / (G_0 : G_u)`. -/
theorem hasDerivAt_herbrandFunction {u : ℝ} (hu : ∀ n : ℤ, u ≠ n) :
    HasDerivAt (herbrandFunction G P) (herbrandDensity G P u) u := by
  have hlt : u < ⌈u⌉ := lt_of_le_of_ne (Int.le_ceil u) (hu ⌈u⌉)
  have hev : herbrandDensity G P =ᶠ[𝓝 u] fun _ => herbrandDensity G P u := by
    have hmem : Set.Ioo ((⌈u⌉ : ℝ) - 1) ⌈u⌉ ∈ 𝓝 u :=
      Ioo_mem_nhds (by linarith [Int.ceil_lt_add_one u]) hlt
    filter_upwards [hmem] with t ht
    unfold herbrandDensity
    rw [show ⌈t⌉ = ⌈u⌉ from Int.ceil_eq_iff.mpr ⟨ht.1, ht.2.le⟩]
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_herbrandDensity G P 0 u)
    (herbrandDensity_antitone G P).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.congr_of_eventuallyEq hev)

end Ideal

namespace IsDiscreteValuationRing

open IsLocalRing

/-- **`G_u` through `i_G`** (Fontaine–Ouyang, §1.3.3, p. 26, the equivalence
`s ∈ G_u ⟺ i_G(s) ≥ u + 1`). Let
a group `G` act on the discrete valuation ring `B` fixing the image of a commutative ring `A`, and
let `x` generate `B` as an `A`-algebra. For every real `u` and `σ : G`, `σ` lies in
`G_u = ramificationGroup G 𝔪_B ⌈u⌉` if and only if `u + 1 ≤ n` whenever `i_G(σ)` is a natural
number `n` (so always when `i_G(σ) = ∞`). -/
theorem mem_ramificationGroup_ceil_iff {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] {G : Type*} [Group G] [MulSemiringAction G B] {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass G A B] {x : B} (hx : Algebra.adjoin A {x} = ⊤)
    (u : ℝ) (σ : G) :
    σ ∈ Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉ ↔ ∀ n : ℕ, iG x σ = n → u + 1 ≤ n := by
  rw [← le_iG_iff_mem_ramificationGroup hx]
  constructor
  · intro h n hn
    rw [hn, Nat.cast_le] at h
    have h2 : ⌈u⌉ ≤ (n : ℤ) - 1 := by omega
    have h3 := Int.ceil_le.mp h2
    push_cast at h3
    linarith
  · intro h
    by_cases htop : iG x σ = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn, Nat.cast_le]
    have h1 := h n hn.symm
    have h2 : ⌈u⌉ ≤ (n : ℤ) - 1 := Int.ceil_le.mpr (by push_cast; linarith)
    omega

end IsDiscreteValuationRing
