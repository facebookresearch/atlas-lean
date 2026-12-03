/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.DifferentRamification
public import MathlibExt.RingTheory.DiscreteValuationRing.Monogenic
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# The different through the ramification groups

This file proves Hilbert's formula for the different, Fontaine–Ouyang, *Theory of p-adic Galois
Representations*, Proposition 1.82, (1.53) and (1.54), in two layers.

First, let a finite group `G` act faithfully by ring automorphisms on a discrete valuation ring
`B`, fixing the image of a commutative ring `A`, let `x` generate `B` as an `A`-algebra, and let
`i_G(s) = v_L(s(x) - x)`. For such an action, the second to fourth expressions of (1.53) agree:

`∑_{s ≠ 1} i_G(s) = ∑_{i ≥ 0} (|G_i| - 1) = ∫_{-1}^{∞} (|G_u| - 1) du
  = |G_0| ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`.

These identities say nothing about the different on their own. Second, in Mathlib's setting of
`differentIdeal` with `G` a Galois group of `B` over `A` (`IsGaloisGroup G A B`), the first
equality of (1.53), `v_L(𝔇_{L/K}) = ∑_{s ≠ 1} i_G(s)`, from
`MathlibExt.RingTheory.RamificationInertia.DifferentRamification`, identifies them with the
different, and `e_{L/K} = |G_0|` gives (1.54):

`v_L(𝔇_{L/K}) = ∑_{s ≠ 1} i_G(s) = ∑_{i ≥ 0} (|G_i| - 1) = ∫_{-1}^{∞} (|G_u| - 1) du
  = |G_0| ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`, and `v_K(𝔇_{L/K}) = ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`.

## Main results

* `IsDiscreteValuationRing.sum_iG_eq_sum_card_sub_one`,
  `IsDiscreteValuationRing.sum_iG_eq_integral_card_sub_one` and
  `IsDiscreteValuationRing.sum_iG_eq_card_mul_integral_upper`: the other three expressions of
  (1.53), the sum over `i ≥ 0` written up to an `N` with `G_N = 1`, the integrals over `(-1, ∞)`.
* `IsDiscreteValuationRing.toNat_emultiplicity_differentIdeal_div_eq_integral`: (1.54).
* `IsDiscreteValuationRing.different_ramification_properties`: (1.53) and (1.54) together, for a
  given generator.
* `IsDiscreteValuationRing.different_ramification_properties_of_separable_residueField`: the same
  with the generator supplied by
  `IsDiscreteValuationRing.exists_adjoin_eq_top_of_separable_residueField`.

## Scope

The forms `sum_iG_eq_sum_card_sub_one`, `sum_iG_eq_integral_card_sub_one` and
`sum_iG_eq_card_mul_integral_upper` need only the action fixing `A`, faithful for the
integrals, and the generator `x` of `B` over `A`, which they take as a hypothesis. The
statements about the different take Mathlib's setting of `differentIdeal`: `A` a discrete
valuation ring with fraction field `K`, `B` the integral closure of `A` in the finite separable
extension `L`, a discrete valuation ring and a finite flat `A`-module with separable residue field
extension and local structure map, and `IsGaloisGroup G A B`, under which `e_{L/K} = |G_0|` by
Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`. Of these,
`toNat_emultiplicity_differentIdeal_div_eq_integral` and `different_ramification_properties`
take as hypotheses, as in `MathlibExt.RingTheory.RamificationInertia.DifferentRamification`, a
generator `x` of `B` over `A` and the fact that `x` generates `L` over `K`.
`different_ramification_properties_of_separable_residueField` takes neither: the generator comes
from the separability of the residue field extension, and the fact that it generates `L` over `K`
is derived.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.5,
  pp. 31–32, Proposition 1.82, formulas (1.53) and (1.54), and its proof.
-/

@[expose] public section

open IsLocalRing Polynomial Filter MeasureTheory

namespace IsDiscreteValuationRing

section Sums

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {G : Type*} [Group G] [Fintype G] [DecidableEq G] [MulSemiringAction G B]
  [SMulCommClass G A B] {x : B}

-- **`∑_{s ≠ 1} i_G(s) = ∑_{i ≥ 0} (|G_i| - 1)`** (Fontaine–Ouyang, (1.53), second equality). Let
-- a finite group `G` act on a discrete valuation ring `B` fixing the image of `A`, let `x` generate
-- `B` as an `A`-algebra, and let `N` be a natural number with `G_N = 1`. Then
-- `∑_{s ≠ 1} i_G(s) = ∑_{i < N} (|G_i| - 1)` in `ℕ∞`, where `G_i = ramificationGroup G 𝔪_B i`.
theorem sum_iG_eq_sum_card_sub_one (hx : Algebra.adjoin A {x} = ⊤) {N : ℕ}
    (hN : Ideal.ramificationGroup G (maximalIdeal B) N = ⊥) :
    ∑ s ∈ Finset.univ.erase (1 : G), iG x s =
      ∑ i ∈ Finset.range N,
        ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) i) - 1 : ℕ) : ℕ∞) := by
  classical
  have hmem : ∀ (s : G) (i : ℕ), s ∈ Ideal.ramificationGroup G (maximalIdeal B) i ↔
      ((i + 1 : ℕ) : ℕ∞) ≤ iG x s := fun s i => by
    rw [← le_iG_iff_mem_ramificationGroup hx, Int.toNat_natCast_add_one]
  have key : ∀ s ∈ Finset.univ.erase (1 : G), iG x s =
      ((∑ i ∈ Finset.range N,
        if s ∈ Ideal.ramificationGroup G (maximalIdeal B) i then 1 else 0 : ℕ) : ℕ∞) := by
    intro s hs
    have hs1 : s ≠ 1 := Finset.ne_of_mem_erase hs
    have hlt : ¬ ((N + 1 : ℕ) : ℕ∞) ≤ iG x s := by
      rw [← hmem, hN]
      exact fun h => hs1 (Subgroup.mem_bot.mp h)
    have hne : iG x s ≠ ⊤ := fun h => hlt (by rw [h]; exact le_top)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hnN : n ≤ N := by
      by_contra h
      apply hlt
      rw [← hn]
      exact_mod_cast (show N + 1 ≤ n by omega)
    have hcount : (∑ i ∈ Finset.range N,
        if s ∈ Ideal.ramificationGroup G (maximalIdeal B) i then 1 else 0 : ℕ) = n := by
      simp_rw [hmem, ← hn, Nat.cast_le]
      rw [Finset.sum_boole]
      have hf : {i ∈ Finset.range N | i + 1 ≤ n} = Finset.range n := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf, Finset.card_range, Nat.cast_id]
    rw [hcount, hn]
  rw [Finset.sum_congr rfl key, ← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htot := Finset.add_sum_erase Finset.univ
    (fun s : G => if s ∈ Ideal.ramificationGroup G (maximalIdeal B) i then 1 else 0)
    (Finset.mem_univ 1)
  rw [ite_eq_left_of_eq_true _ _ (eq_true (one_mem _))] at htot
  have hcard : (∑ s : G, if s ∈ Ideal.ramificationGroup G (maximalIdeal B) i then 1 else 0 : ℕ) =
      Nat.card (Ideal.ramificationGroup G (maximalIdeal B) i) := by
    rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcard, ← htot, Nat.add_sub_cancel_left]

/-- The sum `∑_{s ≠ 1} i_G(s)`, read in `ℝ`, is `∑_{k ≤ N} (|G_k| - 1)`. -/
private theorem toNat_sum_iG_eq (hx : Algebra.adjoin A {x} = ⊤) {N : ℕ}
    (hN : Ideal.ramificationGroup G (maximalIdeal B) N = ⊥) :
    ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
      ∑ k ∈ Finset.range (N + 1),
        ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) k) : ℝ) - 1) := by
  rw [sum_iG_eq_sum_card_sub_one hx hN, ← Nat.cast_sum, ENat.toNat_natCast, Nat.cast_sum,
    Finset.sum_range_succ, hN, Subgroup.card_bot, Nat.cast_one, sub_self, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_one]

/-- `∑_{s ≠ 1} i_G(s) = ∫_{-1}^{N} (|G_u| - 1) du` for `G_N = 1`. -/
private theorem sum_iG_eq_intervalIntegral_card_sub_one (hx : Algebra.adjoin A {x} = ⊤) {N : ℕ}
    (hN : Ideal.ramificationGroup G (maximalIdeal B) N = ⊥) :
    ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
      ∫ u in (-1 : ℝ)..N,
        ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) : ℝ) - 1) := by
  set f : ℝ → ℝ := fun u =>
    (Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) : ℝ) - 1 with hf
  have hanti : Antitone f := fun u w huw => by
    have := Subgroup.card_le_of_le
      (Ideal.ramificationGroup_antitone G (maximalIdeal B) (Int.ceil_mono huw))
    simp only [hf]
    have : (Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈w⌉) : ℝ) ≤
        Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) := by exact_mod_cast this
    linarith
  have hpiece : ∀ k : ℕ, ∫ u in ((k : ℝ) - 1)..(k : ℝ), f u =
      (Nat.card (Ideal.ramificationGroup G (maximalIdeal B) k) : ℝ) - 1 := by
    intro k
    rw [intervalIntegral.integral_congr_ae (g := fun _ =>
        (Nat.card (Ideal.ramificationGroup G (maximalIdeal B) k) : ℝ) - 1) ?_,
      intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul]
    refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hc : ⌈u⌉ = (k : ℤ) :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hu.1], by push_cast; exact hu.2⟩
    simp only [hf, hc]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) - 1) (n := N + 1) fun k _ => hanti.intervalIntegrable
  simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hsum
  rw [toNat_sum_iG_eq hx hN, ← hsum]
  exact Finset.sum_congr rfl fun k _ => (hpiece k).symm

/-- `∑_{s ≠ 1} i_G(s) = |G_0| ∫_{-1}^{φ(N)} (1 - |G^v|⁻¹) dv` for `G_N = 1`. -/
private theorem sum_iG_eq_card_mul_intervalIntegral_upper (hx : Algebra.adjoin A {x} = ⊤)
    {N : ℕ} (hN : Ideal.ramificationGroup G (maximalIdeal B) N = ⊥) :
    ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
      Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) *
        ∫ v in (-1 : ℝ)..Ideal.herbrandFunction G (maximalIdeal B) N,
          (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  set P := maximalIdeal B
  set φ := Ideal.herbrandFunction G P with hφ
  set g : ℕ → ℝ := fun k => (Nat.card (Ideal.ramificationGroup G P k) : ℝ) with hg
  have hg0 : ∀ k, g k ≠ 0 := fun k => Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set h : ℝ → ℝ := fun v =>
    1 - (Nat.card (Ideal.upperRamificationGroup G P v) : ℝ)⁻¹ with hh
  have hanti : Antitone h := fun v w hvw => by
    have hle := Subgroup.card_le_of_le (Ideal.upperRamificationGroup_antitone G P hvw)
    have hpos : (0 : ℝ) < Nat.card (Ideal.upperRamificationGroup G P w) :=
      Nat.cast_pos.mpr Nat.card_pos
    have := inv_anti₀ hpos (by exact_mod_cast hle :
      (Nat.card (Ideal.upperRamificationGroup G P w) : ℝ) ≤
        Nat.card (Ideal.upperRamificationGroup G P v))
    simp only [hh]
    linarith
  have hstep : ∀ k : ℕ, φ k - φ ((k : ℝ) - 1) = g k / g 0 := by
    intro k
    have h1 := Ideal.herbrandFunction_add_one_eq G P k (u := k) (by linarith) le_rfl
    have h2 := Ideal.herbrandFunction_add_one_eq G P k (u := (k : ℝ) - 1) le_rfl (by linarith)
    have e : φ k - φ ((k : ℝ) - 1) = (φ k + 1) - (φ ((k : ℝ) - 1) + 1) := by ring
    rw [e, h1, h2, ← sub_div]
    congr 1
    ring
  have hpiece : ∀ k : ℕ, ∫ v in φ ((k : ℝ) - 1)..φ k, h v = (g k - 1) / g 0 := by
    intro k
    have hmono : φ ((k : ℝ) - 1) ≤ φ k :=
      (Ideal.strictMono_herbrandFunction G P).monotone (by linarith)
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 1 - (g k)⁻¹) ?_,
      intervalIntegral.integral_const, smul_eq_mul, hstep]
    · have := hg0 k
      have := hg0 0
      field_simp
    refine Eventually.of_forall fun v hv => ?_
    rw [Set.uIoc_of_le hmono] at hv
    have hψ1 : (k : ℝ) - 1 < Ideal.herbrandPsi G P v := by
      have := Ideal.strictMono_herbrandPsi G P hv.1
      rwa [Ideal.herbrandPsi_herbrandFunction] at this
    have hψ2 : Ideal.herbrandPsi G P v ≤ k := by
      have := (Ideal.strictMono_herbrandPsi G P).monotone hv.2
      rwa [Ideal.herbrandPsi_herbrandFunction] at this
    have hc : ⌈Ideal.herbrandPsi G P v⌉ = (k : ℤ) :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; exact hψ1, by push_cast; exact hψ2⟩
    simp only [hh, Ideal.upperRamificationGroup_eq, hc, hg]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := h) (μ := volume)
    (a := fun k : ℕ => φ ((k : ℝ) - 1)) (n := N + 1) fun k _ => hanti.intervalIntegrable
  simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hsum
  rw [hφ, Ideal.herbrandFunction_neg_one] at hsum
  rw [toNat_sum_iG_eq hx hN, ← hsum, Finset.sum_congr rfl fun k _ => hpiece k, ← Finset.sum_div]
  exact (mul_div_cancel₀ _ (hg0 0)).symm

variable [FaithfulSMul G B]

-- **`∑_{s ≠ 1} i_G(s) = ∫_{-1}^{∞} (|G_u| - 1) du`** (Fontaine–Ouyang, (1.53), third equality).
-- Let a finite group `G` act faithfully on a discrete valuation ring `B` fixing the image of `A`,
-- and let `x` generate `B` as an `A`-algebra. Then `∑_{s ≠ 1} i_G(s)` (finite, read in `ℝ`) is the
-- integral over `(-1, ∞)` of `|G_u| - 1`, where `G_u = ramificationGroup G 𝔪_B ⌈u⌉`; the integrand
-- vanishes for large `u`, as `G_N = 1` for large `N`.
theorem sum_iG_eq_integral_card_sub_one (hx : Algebra.adjoin A {x} = ⊤) :
    ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
      ∫ u in Set.Ioi (-1 : ℝ),
        ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) : ℝ) - 1) := by
  obtain ⟨N, hN⟩ := Ideal.exists_ramificationGroup_eq_bot (G := G) (B := B)
  rw [sum_iG_eq_intervalIntegral_card_sub_one hx hN,
    intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N]),
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self]
  intro u hu
  have hu' : (N : ℝ) < u := by
    rcases hu with ⟨h1, h2⟩
    simp only [Set.mem_Ioc, not_and, not_le] at h2
    exact h2 h1
  have hle : Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉ = ⊥ := by
    rw [eq_bot_iff, ← hN]
    exact Ideal.ramificationGroup_antitone G _ (Int.le_ceil_iff.mpr (by push_cast; linarith))
  rw [hle, Subgroup.card_bot, Nat.cast_one, sub_self]

-- **`∑_{s ≠ 1} i_G(s) = |G_0| ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`** (Fontaine–Ouyang, (1.53), last
-- equality). In the setting of `sum_iG_eq_integral_card_sub_one`, `∑_{s ≠ 1} i_G(s)` (finite, read
-- in `ℝ`) is `|G_0|` times the integral over `(-1, ∞)` of `1 - |G^v|⁻¹`, where
-- `G^v = upperRamificationGroup G 𝔪_B v`; the integrand vanishes for large `v`.
theorem sum_iG_eq_card_mul_integral_upper (hx : Algebra.adjoin A {x} = ⊤) :
    ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
      Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) *
        ∫ v in Set.Ioi (-1 : ℝ),
          (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  obtain ⟨N, hN⟩ := Ideal.exists_ramificationGroup_eq_bot (G := G) (B := B)
  have hφN : (-1 : ℝ) ≤ Ideal.herbrandFunction G (maximalIdeal B) N := by
    rw [← Ideal.herbrandFunction_neg_one G (maximalIdeal B)]
    exact (Ideal.strictMono_herbrandFunction G _).monotone
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [sum_iG_eq_card_mul_intervalIntegral_upper hx hN, intervalIntegral.integral_of_le hφN,
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self]
  intro v hv
  have hv' : Ideal.herbrandFunction G (maximalIdeal B) N < v := by
    rcases hv with ⟨h1, h2⟩
    simp only [Set.mem_Ioc, not_and, not_le] at h2
    exact h2 h1
  have hψ : (N : ℝ) < Ideal.herbrandPsi G (maximalIdeal B) v := by
    have := Ideal.strictMono_herbrandPsi G (maximalIdeal B) hv'
    rwa [Ideal.herbrandPsi_herbrandFunction] at this
  have hle : Ideal.upperRamificationGroup G (maximalIdeal B) v = ⊥ := by
    rw [Ideal.upperRamificationGroup_eq, eq_bot_iff, ← hN]
    exact Ideal.ramificationGroup_antitone G _ (Int.le_ceil_iff.mpr (by push_cast; linarith))
  rw [hle, Subgroup.card_bot, Nat.cast_one, inv_one, sub_self]

end Sums

section Local

variable {A K L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L] [Algebra A K]
  [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B] [Module.Flat A B]
  [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G B]
  [IsGaloisGroup G A B] {x : B}

omit [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsIntegrallyClosed A] [Module.IsTorsionFree A B] in
/-- `e_{L/K} = |G_0|`, by Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`. -/
private theorem ramificationIdx_eq_card_ramificationGroup_zero :
    (maximalIdeal B).ramificationIdx A =
      Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) := by
  rw [Ideal.ramificationGroup_zero,
    Ideal.card_inertia_eq_ramificationIdxIn (maximalIdeal A) (maximalIdeal B),
    Ideal.ramificationIdxIn_eq_ramificationIdx (maximalIdeal A) (maximalIdeal B) G]

-- **The different through the upper numbering, over `K`** (Fontaine–Ouyang, Proposition 1.82,
-- (1.54)). In the setting of `emultiplicity_differentIdeal_eq_sum_iG`, with `A` moreover a discrete
-- valuation ring, `A → B` a local homomorphism and `B` a finite flat `A`-module with separable
-- residue field extension, `v_K(𝔇_{L/K}) = ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`, where
-- `v_K = v_L / e_{L/K}` on `L`: the exponent of `𝔪_B` in the different, divided by the ramification
-- index
-- `e_{L/K} = (𝔪_B).ramificationIdx A`, is the integral over `(-1, ∞)` of `1 - |G^v|⁻¹`, with
-- `G^v = upperRamificationGroup G 𝔪_B v`. Here `e_{L/K} = |G_0|` by Mathlib's
-- `Ideal.card_inertia_eq_ramificationIdxIn`.
theorem toNat_emultiplicity_differentIdeal_div_eq_integral (hx : Algebra.adjoin A {x} = ⊤)
    (hxL : Algebra.adjoin K {algebraMap B L x} = ⊤) :
    ((emultiplicity (maximalIdeal B) (differentIdeal A B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A =
      ∫ v in Set.Ioi (-1 : ℝ),
        (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  have : FaithfulSMul G B := IsGaloisGroup.faithful A
  have : SMulCommClass G A B := IsGaloisGroup.commutes
  classical
  have := Fintype.ofFinite G
  rw [emultiplicity_differentIdeal_eq_sum_iG (G := G) (K := K) (L := L) hx hxL,
    sum_iG_eq_card_mul_integral_upper hx, ramificationIdx_eq_card_ramificationGroup_zero (G := G)]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

-- **The different through the ramification groups, for a given generator** (Fontaine–Ouyang,
-- Proposition 1.82, (1.53) and (1.54)). Let `L / K` be a finite Galois extension with group `G`, in
-- Mathlib's setting of `differentIdeal`: `A` a discrete valuation ring with fraction field `K`, `B`
-- the integral closure of `A` in the finite separable extension `L`, a discrete valuation ring and
-- a finite flat `A`-module with separable residue field extension and local structure map, and `G`
-- a finite Galois group of `B` over `A` (`IsGaloisGroup G A B`). Let `x` generate `B` as an
-- `A`-algebra and `L` as a `K`-algebra, and let `i_G(s) = v_L(s(x) - x)` (`iG x`), `G_i` and
-- `G_u = G_⌈u⌉` the lower and `G^v` the upper ramification groups at `𝔪_B`, and `v_L(𝔇_{L/K})` the
-- exponent of `𝔪_B` in the different. Then
--
-- `v_L(𝔇_{L/K}) = ∑_{s ≠ 1} i_G(s) = ∑_{i ≥ 0} (|G_i| - 1) = ∫_{-1}^{∞} (|G_u| - 1) du
--   = |G_0| ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`
--
-- and `v_K(𝔇_{L/K}) = v_L(𝔇_{L/K}) / e_{L/K} = ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`. The sum over `i ≥ 0`
-- is written as the sum over `i < N` for any `N` with `G_N = 1` (the later terms vanish), the
-- integrals are over `(-1, ∞)`, the two integrals of (1.53) are compared with
-- `∑_{s ≠ 1} i_G(s)` read in `ℝ`, and (1.54) with `v_L(𝔇_{L/K})` read in `ℝ`, divided by
-- `e_{L/K} = (𝔪_B).ramificationIdx A`. The form without a given generator is
-- `different_ramification_properties_of_separable_residueField`.
theorem different_ramification_properties [Fintype G] [DecidableEq G]
    (hx : Algebra.adjoin A {x} = ⊤)
    (hxL : Algebra.adjoin K {algebraMap B L x} = ⊤) :
    emultiplicity (maximalIdeal B) (differentIdeal A B) =
        ∑ s ∈ Finset.univ.erase (1 : G), iG x s ∧
      (∀ N : ℕ, Ideal.ramificationGroup G (maximalIdeal B) N = ⊥ →
        ∑ s ∈ Finset.univ.erase (1 : G), iG x s =
          ∑ i ∈ Finset.range N,
            ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) i) - 1 : ℕ) : ℕ∞)) ∧
      ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
        ∫ u in Set.Ioi (-1 : ℝ),
          ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) : ℝ) - 1) ∧
      ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
        Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) *
          ∫ v in Set.Ioi (-1 : ℝ),
            (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) ∧
      ((emultiplicity (maximalIdeal B) (differentIdeal A B)).toNat : ℝ) /
          (maximalIdeal B).ramificationIdx A =
        ∫ v in Set.Ioi (-1 : ℝ),
          (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  have : FaithfulSMul G B := IsGaloisGroup.faithful A
  have : SMulCommClass G A B := IsGaloisGroup.commutes
  exact ⟨emultiplicity_differentIdeal_eq_sum_iG (G := G) (K := K) (L := L) hx hxL,
    fun N hN => sum_iG_eq_sum_card_sub_one hx hN, sum_iG_eq_integral_card_sub_one hx,
    sum_iG_eq_card_mul_integral_upper hx,
    toNat_emultiplicity_differentIdeal_div_eq_integral (K := K) (L := L) hx hxL⟩

omit [IsDiscreteValuationRing A] [Algebra.IsSeparable K L] [IsIntegrallyClosed A]
  [IsDiscreteValuationRing B] [Module.IsTorsionFree A B] [IsLocalHom (algebraMap A B)]
  [Module.Finite A B] [Module.Flat A B]
  [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)] in
-- A generator of `B` as an `A`-algebra generates `L` as a `K`-algebra.
private theorem adjoin_algebraMap_eq_top_of_adjoin_eq_top {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) : Algebra.adjoin K {algebraMap B L x} = ⊤ := by
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have hmem : ∀ b : B, algebraMap B L b ∈ Algebra.adjoin K {algebraMap B L x} := fun b => by
    have hb : b ∈ Algebra.adjoin A {x} := hx ▸ Algebra.mem_top
    have h1 : IsScalarTower.toAlgHom A B L b ∈
        (Algebra.adjoin A {x}).map (IsScalarTower.toAlgHom A B L) :=
      Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin_singleton] at h1
    exact Algebra.adjoin_le (R := A)
      (S := (Algebra.adjoin K {algebraMap B L x}).restrictScalars A)
      (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton K _)) h1
  refine eq_top_iff.mpr fun l _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) l
  rw [div_eq_mul_inv]
  exact mul_mem (hmem a) (Subalgebra.inv_mem_of_algebraic _ (x := ⟨_, hmem b⟩)
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (algebraMap B L b)))

omit [IsIntegrallyClosed A] [Module.IsTorsionFree A B] [Module.Finite A B] [Module.Flat A B] in
-- The residue field extension of `B` over `A` is separable.
private theorem isSeparable_residueField :
    Algebra.IsSeparable (ResidueField A) (ResidueField B) :=
  Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient (maximalIdeal A) (maximalIdeal B)

variable (K L) in
include K L in
/-- **The different through the ramification groups** (Fontaine–Ouyang, Proposition 1.82, (1.53)
and (1.54)). Let `L / K` be a finite Galois extension with group `G`, in Mathlib's setting of
`differentIdeal`: `A` a discrete valuation ring with fraction field `K`, `B` the integral closure of
`A` in the finite separable extension `L`, a discrete valuation ring and a finite flat `A`-module
with separable residue field extension and local structure map, and `G` a finite Galois group of
`B` over `A` (`IsGaloisGroup G A B`). Then `B` has a generator `x` as an `A`-algebra, and for every
such `x`, with `i_G(s) = v_L(s(x) - x)` (`iG x`), `G_i` and `G_u = G_⌈u⌉` the lower and `G^v` the
upper ramification groups at `𝔪_B`, and `v_L(𝔇_{L/K})` the exponent of `𝔪_B` in the different,

`v_L(𝔇_{L/K}) = ∑_{s ≠ 1} i_G(s) = ∑_{i ≥ 0} (|G_i| - 1) = ∫_{-1}^{∞} (|G_u| - 1) du
  = |G_0| ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`

and `v_K(𝔇_{L/K}) = v_L(𝔇_{L/K}) / e_{L/K} = ∫_{-1}^{∞} (1 - |G^v|⁻¹) dv`. The sum over `i ≥ 0` is
written as the sum over `i < N` for any `N` with `G_N = 1` (the later terms vanish), the integrals
are over `(-1, ∞)`, the two integrals of (1.53) are compared with `∑_{s ≠ 1} i_G(s)` read in `ℝ`,
and (1.54) with `v_L(𝔇_{L/K})` read in `ℝ`, divided by `e_{L/K} = (𝔪_B).ramificationIdx A`. The
generator comes from the separability of the residue field extension; the result holds without
assuming `K` complete or its residue field perfect. -/
theorem different_ramification_properties_of_separable_residueField [Fintype G] [DecidableEq G] :
    (∃ x : B, Algebra.adjoin A {x} = ⊤) ∧
      ∀ x : B, Algebra.adjoin A {x} = ⊤ →
        emultiplicity (maximalIdeal B) (differentIdeal A B) =
            ∑ s ∈ Finset.univ.erase (1 : G), iG x s ∧
          (∀ N : ℕ, Ideal.ramificationGroup G (maximalIdeal B) N = ⊥ →
            ∑ s ∈ Finset.univ.erase (1 : G), iG x s =
              ∑ i ∈ Finset.range N,
                ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) i) - 1 : ℕ) : ℕ∞)) ∧
          ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
            ∫ u in Set.Ioi (-1 : ℝ),
              ((Nat.card (Ideal.ramificationGroup G (maximalIdeal B) ⌈u⌉) : ℝ) - 1) ∧
          ((∑ s ∈ Finset.univ.erase (1 : G), iG x s).toNat : ℝ) =
            Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) *
              ∫ v in Set.Ioi (-1 : ℝ),
                (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) ∧
          ((emultiplicity (maximalIdeal B) (differentIdeal A B)).toNat : ℝ) /
              (maximalIdeal B).ramificationIdx A =
            ∫ v in Set.Ioi (-1 : ℝ),
              (1 - (Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) : ℝ)⁻¹) := by
  have := isSeparable_residueField (A := A) (B := B)
  exact ⟨exists_adjoin_eq_top_of_separable_residueField, fun x hx =>
    different_ramification_properties (K := K) (L := L) hx
      (adjoin_algebraMap_eq_top_of_adjoin_eq_top (K := K) (L := L) hx)⟩

end Local

end IsDiscreteValuationRing

