/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexCoefficients
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexEhrhart
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Combination
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.WeightedProjectiveSimplexHStar

/-!
# Factorization of the almost-IDP simplex h-star polynomial

A lattice-point parametrization gives the Ehrhart numerator as the explicit weight-statistic
polynomial. For the almost-IDP weights with `n ≥ 2`, grouping indices into blocks of thirty
factors this polynomial into the even geometric factor and the almost-IDP quartic.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorems 5 and 13.
-/

namespace MetaMathlibExt

private theorem statistic_add_floors {d : ℕ} (q : Fin d → ℕ) (b : ℕ) :
    weightStatistic (List.ofFn q) b + ∑ i, q i * b / (1 + ∑ j, q j) = b := by
  have hN : 0 < 1 + ∑ j, q j := by omega
  have hbound : (∑ i, q i * b / (1 + ∑ j, q j)) ≤ b := by
    apply Nat.le_of_mul_le_mul_right (c := 1 + ∑ j, q j) _ hN
    calc
      (∑ i, q i * b / (1 + ∑ j, q j)) * (1 + ∑ j, q j) ≤ ∑ i, q i * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
      _ = (∑ i, q i) * b := by rw [Finset.sum_mul]
      _ ≤ b * (1 + ∑ i, q i) := by nlinarith
  simp only [weightStatistic, List.sum_ofFn, List.map_ofFn, Function.comp_apply]
  rw [Nat.sub_add_cancel hbound]
private noncomputable def latticeData {d : ℕ} (q : Fin d → ℕ) (t : ℕ) :
    Finset (Σ _ : Fin (1 + ∑ i, q i), Option (Fin d) →₀ ℕ) :=
  Finset.univ.sigma fun b =>
    if weightStatistic (List.ofFn q) b.val ≤ t then
      Finset.finsuppAntidiag Finset.univ (t - weightStatistic (List.ofFn q) b.val)
    else ∅
private theorem mem_latticeData {d : ℕ} (q : Fin d → ℕ) (t : ℕ)
    (p : Σ _ : Fin (1 + ∑ i, q i), Option (Fin d) →₀ ℕ) :
    p ∈ latticeData q t ↔ weightStatistic (List.ofFn q) p.1.val + ∑ o, p.2 o = t := by
  simp only [latticeData, Finset.mem_sigma, Finset.mem_univ, true_and]
  split_ifs with h
  · simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    change (∑ o, p.2 o = t - weightStatistic (List.ofFn q) p.1.val) ↔ _
    omega
  · simp
    omega
private def dataPoint {d : ℕ} (q : Fin d → ℕ)
    (p : Σ _ : Fin (1 + ∑ i, q i), Option (Fin d) →₀ ℕ) : Fin d → ℤ :=
  fun i => (p.2 (some i) : ℤ) - q i * p.2 none -
    (q i * p.1.val / (1 + ∑ j, q j) : ℕ)
private theorem dataPoint_slack {d : ℕ} (q : Fin d → ℕ) (t : ℕ)
    (p : Σ _ : Fin (1 + ∑ i, q i), Option (Fin d) →₀ ℕ)
    (hp : p ∈ latticeData q t) :
    (t : ℤ) - ∑ i, dataPoint q p i = p.1.val + (1 + ∑ i, (q i : ℤ)) * p.2 none := by
  have hstat := statistic_add_floors q p.1.val
  have hp' := (mem_latticeData q t p).mp hp
  rw [Fintype.sum_option] at hp'
  have heq : (t : ℤ) + ∑ i, (q i * p.1.val / (1 + ∑ j, q j) : ℕ) =
      p.1.val + p.2 none + ∑ i, (p.2 (some i) : ℤ) := by
    exact_mod_cast (show t + ∑ i, q i * p.1.val / (1 + ∑ j, q j) =
      p.1.val + p.2 none + ∑ i, p.2 (some i) by omega)
  simp only [Nat.cast_sum] at heq
  simp only [dataPoint, Finset.sum_sub_distrib, ← Finset.sum_mul]
  nlinarith only [heq]
private theorem dataPoint_mem {d : ℕ} (q : Fin d → ℕ) (t : ℕ)
    (p : Σ _ : Fin (1 + ∑ i, q i), Option (Fin d) →₀ ℕ)
    (hp : p ∈ latticeData q t) :
    IsLatticePoint (polytopeDilate t (weightedSimplex q)) (dataPoint q p) := by
  let N : ℕ := 1 + ∑ i, q i
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  let c : Option (Fin d) → ℝ := fun o => o.elim
    (p.2 none + p.1.val / (N : ℝ))
    (fun i => p.2 (some i) + q i * p.1.val / (N : ℝ) -
      (q i * p.1.val / N : ℕ))
  have hf (i : Fin d) : ((q i * p.1.val / N : ℕ) : ℝ) ≤ q i * p.1.val / (N : ℝ) := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ (q i * p.1.val : ℕ) / (N : ℝ))
    rw [Nat.floor_div_eq_div] at h
    simpa only [Nat.cast_mul] using h
  have hc (o : Option (Fin d)) : 0 ≤ c o := by
    cases o with
    | none => dsimp [c]; positivity
    | some i => dsimp [c]; linarith [hf i,
        (Nat.cast_nonneg (p.2 (some i)) : (0 : ℝ) ≤ p.2 (some i))]
  have hsum : ∑ o, c o = t := by
    simp only [c, Fintype.sum_option, Option.elim, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have htotal := (mem_latticeData q t p).mp hp
    have hstat := statistic_add_floors q p.1.val
    rw [Fintype.sum_option] at htotal
    have heq : (p.2 none : ℝ) + ∑ i, (p.2 (some i) : ℝ) + p.1.val -
        ∑ i, ((q i * p.1.val / N : ℕ) : ℝ) = t := by
      have hnat : p.2 none + ∑ i, p.2 (some i) + p.1.val =
          t + ∑ i, q i * p.1.val / N := by dsimp [N]; omega
      have hz : (p.2 none : ℝ) + ∑ i, (p.2 (some i) : ℝ) + p.1.val =
          t + ∑ i, ((q i * p.1.val / N : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hcast : (N : ℝ) = 1 + ∑ i, (q i : ℝ) := by simp [N]
    field_simp
    nlinarith only [heq, hcast]
  let v : Option (Fin d) → Fin d → ℝ := fun o => o.elim
    (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)
  have hcoord : ∑ o, c o • v o = fun i => (dataPoint q p i : ℝ) := by
    funext i
    simp only [c, v, Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, dataPoint, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hz (o : Option (Fin d)) : c o = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hc o)).mp (by simpa using hsum) o
        (Finset.mem_univ o)
    have hpoint : (fun i => (dataPoint q p i : ℝ)) = 0 := by
      rw [← hcoord]
      simp [hz]
    refine ⟨fun i => -(q i : ℝ), subset_convexHull ℝ _ (Or.inr rfl), ?_⟩
    funext i
    simpa using congrFun hpoint i
  · have htR : (0 : ℝ) < t := by exact_mod_cast ht
    refine ⟨fun i => (dataPoint q p i : ℝ) / t, ?_, ?_⟩
    · apply mem_convexHull_of_exists_fintype (fun o => c o / t) v
      · intro o; exact div_nonneg (hc o) htR.le
      · rw [← Finset.sum_div, hsum, div_self htR.ne']
      · intro o
        cases o with
        | none => exact Or.inr rfl
        | some i => exact Or.inl ⟨i, rfl⟩
      · funext i
        have hi := congrFun hcoord i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hi, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro o _
        ring
    · funext i
      exact (mul_div_cancel₀ _ htR.ne').symm
private theorem dataPoint_injective {d : ℕ} (q : Fin d → ℕ) (t : ℕ) :
    Set.InjOn (dataPoint q) (latticeData q t : Set _) := by
  rintro ⟨b, u⟩ hu ⟨c, v⟩ hv hpoint
  have hs : (b.val : ℤ) + (1 + ∑ i, (q i : ℤ)) * u none =
      c.val + (1 + ∑ i, (q i : ℤ)) * v none := by
    rw [← dataPoint_slack q t ⟨b, u⟩ hu, ← dataPoint_slack q t ⟨c, v⟩ hv, hpoint]
  have hsN : b.val + (1 + ∑ i, q i) * u none =
      c.val + (1 + ∑ i, q i) * v none := by exact_mod_cast hs
  have hb : b = c := by
    apply Fin.ext
    have hmod := congrArg (fun z => z % (1 + ∑ i, q i)) hsN
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt,
      Nat.mod_eq_of_lt c.isLt] using hmod
  subst c
  have hk : u none = v none := by
    have hmul : (1 + ∑ i, q i) * u none = (1 + ∑ i, q i) * v none := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + ∑ i, q i) hmul
  have huv : u = v := by
    ext o
    cases o with
    | none => exact hk
    | some i =>
      have hi := congrFun hpoint i
      simp only [dataPoint, hk] at hi
      omega
  rw [huv]
private theorem dataPoint_surjective {d : ℕ} (q : Fin d → ℕ) (t : ℕ) :
    Set.SurjOn (dataPoint q) (latticeData q t : Set _)
      {x : Fin d → ℤ | IsLatticePoint (polytopeDilate t (weightedSimplex q)) x} := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hx
  let v : Option (Fin d) → Fin d → ℝ := fun o => o.elim
    (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)
  have hv : Set.range v = Set.range (fun i : Fin d => Pi.single i (1 : ℝ)) ∪
      {fun i => -(q i : ℝ)} := by
    simp [v, Option.range_elim]
  rw [weightedSimplex, ← hv, convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, a, ha, hsum, hcomb⟩ := hy
  let c : Option (Fin d) → ℝ := fun o => if o ∈ s then t * a o else 0
  have hc (o : Option (Fin d)) : 0 ≤ c o := by
    dsimp [c]
    split_ifs with ho
    · exact mul_nonneg (Nat.cast_nonneg t) (ha o ho)
    · exact le_rfl
  have htotal : ∑ o, c o = t := by
    simp only [c, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum,
      hsum, mul_one]
  have hcoord : ∑ o, c o • v o = fun i => (x i : ℝ) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
    funext i
    have hi := congrFun hcomb i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter, mul_assoc, ← Finset.mul_sum]
    rw [hi]
    exact (congrFun hxy i).symm
  have hxi (i : Fin d) : c (some i) = (x i : ℝ) + q i * c none := by
    have hi := congrFun hcoord i
    simp only [v, Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at hi
    nlinarith only [hi]
  let N : ℕ := 1 + ∑ i, q i
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hs : (t : ℝ) - ∑ i, (x i : ℝ) = N * c none := by
    rw [Fintype.sum_option] at htotal
    simp_rw [hxi] at htotal
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at htotal
    have hcast : (N : ℝ) = 1 + ∑ i, (q i : ℝ) := by simp [N]
    rw [hcast]
    nlinarith only [htotal]
  let S : ℕ := ((t : ℤ) - ∑ i, x i).toNat
  have hnonneg : (0 : ℤ) ≤ (t : ℤ) - ∑ i, x i := by
    have hz : (0 : ℝ) ≤ (t : ℝ) - ∑ i, (x i : ℝ) := by rw [hs]; exact mul_nonneg hN.le (hc none)
    exact_mod_cast hz
  have hS : (S : ℝ) = N * c none := by
    have hz : (S : ℤ) = (t : ℤ) - ∑ i, x i := Int.toNat_of_nonneg hnonneg
    have hR : (S : ℝ) = (t : ℝ) - ∑ i, (x i : ℝ) := by exact_mod_cast hz
    exact hR.trans hs
  let k := Nat.floor (c none)
  have hlow : N * k ≤ S := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (hc none)) hN.le
    rw [← hS] at h
    exact_mod_cast h
  have hhigh : S < N * (k + 1) := by
    have h := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (c none)) hN
    rw [← hS] at h
    exact_mod_cast h
  let b : Fin N := ⟨S - N * k, by rw [Nat.mul_add, Nat.mul_one] at hhigh; omega⟩
  have hsplit : (S : ℝ) = (N : ℝ) * k + b.val := by
    have hnat : S = N * k + b.val := by dsimp [b]; omega
    exact_mod_cast hnat
  have hcn : c none = (k : ℝ) + b.val / (N : ℝ) := by
    field_simp
    nlinarith only [hS, hsplit]
  let u : Option (Fin d) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun o => Nat.floor (c o))
  have hun : u none = k := by simp [u, k]
  have hui (i : Fin d) : (u (some i) : ℤ) = x i + q i * k + (q i * b.val / N : ℕ) := by
    have heq : c (some i) = ((x i + q i * k : ℤ) : ℝ) + (q i * b.val : ℕ) / (N : ℝ) := by
      rw [hxi, hcn]
      push_cast
      ring
    change (Nat.floor (c (some i)) : ℤ) = _
    rw [Int.natCast_floor_eq_floor (hc (some i)), heq, Int.floor_intCast_add,
      ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
  let p : Σ _ : Fin N, Option (Fin d) →₀ ℕ := ⟨b, u⟩
  have hpX : dataPoint q p = x := by
    funext i
    change (u (some i) : ℤ) - q i * u none - (q i * b.val / N : ℕ) = x i
    rw [hun, hui i]
    omega
  have hp : p ∈ latticeData q t := by
    apply (mem_latticeData q t p).mpr
    have hstat := statistic_add_floors q b.val
    have hsumU : (∑ i, (u (some i) : ℤ)) =
        (∑ i, x i) + (∑ i, (q i : ℤ)) * k + ∑ i, ((q i * b.val / N : ℕ) : ℤ) := by
      simp_rw [hui]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hSZ : (S : ℤ) = (t : ℤ) - ∑ i, x i := Int.toNat_of_nonneg hnonneg
    have hsplitZ : (S : ℤ) = (N : ℤ) * k + b.val := by exact_mod_cast hsplit
    have hcast : (N : ℤ) = 1 + ∑ i, (q i : ℤ) := by simp [N]
    have hstatZ : (weightStatistic (List.ofFn q) b.val : ℤ) +
        ∑ i, ((q i * b.val / N : ℕ) : ℤ) = b.val := by exact_mod_cast hstat
    rw [Fintype.sum_option, hun]
    change weightStatistic (List.ofFn q) b.val + (k + ∑ i, u (some i)) = t
    have hz : (weightStatistic (List.ofFn q) b.val : ℤ) + (k + ∑ i, (u (some i) : ℤ)) = t := by
      rw [hcast] at hsplitZ
      nlinarith only [hstatZ, hsumU, hSZ, hsplitZ]
    exact_mod_cast hz
  exact ⟨p, hp, hpX⟩
private theorem weighted_hstar {d : ℕ} (q : Fin d → ℕ) :
    IsHStarPolynomial (weightedSimplex q) (hStarFormula (List.ofFn q)) := by
  have hcount (t : ℕ) : (ehrhart (weightedSimplex q) t : ℤ) =
      PowerSeries.coeff t ((hStarFormula (List.ofFn q) : PowerSeries ℤ) *
        (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1)) := by
    have hbij : Set.BijOn (dataPoint q) (latticeData q t : Set _)
        {x : Fin d → ℤ | IsLatticePoint (polytopeDilate t (weightedSimplex q)) x} :=
      ⟨fun p hp => dataPoint_mem q t p hp, dataPoint_injective q t, dataPoint_surjective q t⟩
    rw [ehrhart, ← hbij.ncard_eq, Set.ncard_coe_finset, latticeData, Finset.card_sigma,
      Nat.cast_sum]
    have hprod : (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1) =
        ∏ o : Option (Fin d), (PowerSeries.mk 1 : PowerSeries ℤ) := by
      simp
    have hcoeff (m : ℕ) : PowerSeries.coeff m ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1)) =
        (Finset.finsuppAntidiag (Finset.univ : Finset (Option (Fin d))) m).card := by
      rw [hprod, PowerSeries.coeff_prod]
      simp
    unfold hStarFormula
    rw [List.sum_ofFn, Nat.add_comm, ← Fin.sum_univ_eq_sum_range]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Finset.sum_mul, map_sum,
      Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.coeff_X_pow_mul', hcoeff]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  have hseries : PowerSeries.mk (fun t => (ehrhart (weightedSimplex q) t : ℤ)) =
      (hStarFormula (List.ofFn q) : PowerSeries ℤ) *
        (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1) := by
    ext t
    rw [PowerSeries.coeff_mk, hcount]
  unfold IsHStarPolynomial
  rw [Fintype.card_fin, hseries, mul_assoc, ← mul_pow,
    PowerSeries.mk_one_mul_one_sub_eq_one ℤ, one_pow, mul_one]

private theorem sum_almost_weights (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℕ) :
    ∑ i, f (almostIDPWeights n i) =
      (2 * n - 1) * f 1 + f (3 * n) + f (10 * n) + f (15 * n) := by
  simp only [almostIDPWeights, apply_ite f]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < 2 * n - 1 then f 1
    else if i = 2 * n - 1 then f (3 * n) else if i = 2 * n then f (10 * n)
    else f (15 * n))]
  have hlen : 2 * n + 2 = (2 * n - 1) + 3 := by omega
  rw [hlen, Finset.sum_range_add]
  have hfirst : (∑ i ∈ Finset.range (2 * n - 1),
      if i < 2 * n - 1 then f 1 else if i = 2 * n - 1 then f (3 * n)
      else if i = 2 * n then f (10 * n) else f (15 * n)) = (2 * n - 1) * f 1 := by
    simp only [Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hfirst]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> omega
private theorem weight_sum (n : ℕ) (hn : 2 ≤ n) :
    (List.ofFn (almostIDPWeights n)).sum + 1 = 30 * n := by
  rw [List.sum_ofFn]
  have h := sum_almost_weights n hn id
  simp only [id_eq] at h
  omega
private theorem almost_statistic (n : ℕ) (hn : 2 ≤ n) (b : ℕ) (hb : b < 30 * n) :
    weightStatistic (List.ofFn (almostIDPWeights n)) b =
      b - (b / 10 + b / 3 + b / 2) := by
  have hden : 1 + (List.ofFn (almostIDPWeights n)).sum = 30 * n := by
    rw [Nat.add_comm, weight_sum n hn]
  have hfloor (a d : ℕ) (ha : 0 < a) (had : a * d = 30) :
      a * n * b / (30 * n) = b / d := by
    have heq : 30 * n = (a * n) * d := by rw [← had]; ring
    rw [heq, Nat.mul_div_mul_left b d (by positivity : 0 < a * n)]
  rw [weightStatistic, hden, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [sum_almost_weights n hn (fun a => a * b / (30 * n))]
  simp only [one_mul, Nat.div_eq_of_lt hb, mul_zero, zero_add]
  rw [hfloor 3 10 (by decide) (by decide), hfloor 10 3 (by decide) (by decide),
    hfloor 15 2 (by decide) (by decide)]
private theorem statistic_block (k r : ℕ) :
    (30 * k + r) - ((30 * k + r) / 10 + (30 * k + r) / 3 + (30 * k + r) / 2) =
      2 * k + (r - (r / 10 + r / 3 + r / 2)) := by
  omega
private theorem residue_polynomial :
    (∑ r ∈ Finset.range 30,
      (Polynomial.X : Polynomial ℤ) ^ (r - (r / 10 + r / 3 + r / 2))) =
      almostIDPQuartic := by
  norm_num [Finset.sum_range_succ, almostIDPQuartic]
  ring
private theorem explicit_factorization (n : ℕ) (hn : 2 ≤ n) :
    hStarFormula (List.ofFn (almostIDPWeights n)) =
      evenGeometricFactor n * almostIDPQuartic := by
  unfold hStarFormula
  rw [weight_sum n hn, Nat.mul_comm 30 n,
    ← Fin.sum_univ_eq_sum_range (fun b => (Polynomial.X : Polynomial ℤ) ^
      weightStatistic (List.ofFn (almostIDPWeights n)) b), ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  calc
    _ = ∑ k : Fin n, ∑ r : Fin 30,
        (Polynomial.X : Polynomial ℤ) ^
          (2 * k.val + (r.val - (r.val / 10 + r.val / 3 + r.val / 2))) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
      rw [finProdFinEquiv_apply_val, almost_statistic n hn _ (by omega), Nat.add_comm,
        statistic_block]
    _ = evenGeometricFactor n * almostIDPQuartic := by
      simp only [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        (Polynomial.X : Polynomial ℤ) ^ (r - (r / 10 + r / 3 + r / 2))), residue_polynomial,
        Fin.sum_univ_eq_sum_range (fun k => (Polynomial.X : Polynomial ℤ) ^ (2 * k))]
      rfl

/-- **The $h^*$-polynomial of $\Delta_{(1,q(n))}$ factors.** Let $n \ge 2$, let
$q(n) = (1^{2n-1}, 3n, 10n, 15n)$, that is, $2n - 1$ ones followed by $3n$, $10n$, $15n$, and let
$\Delta_{(1,q(n))} \subseteq \mathbb{R}^{2n+2}$ be the weighted projective simplex. For $t \ge 0$,
let $L(t) = \#\big(t\,\Delta_{(1,q(n))} \cap \mathbb{Z}^{2n+2}\big)$ be the number of lattice
points in the dilate $t\,\Delta_{(1,q(n))}$. Then
$h(z) = (1 + z^2 + \dots + z^{2n-2})(1 + 7z + 14z^2 + 7z^3 + z^4)$ is an $h^*$-polynomial of
$\Delta_{(1,q(n))}$: as formal power series with integer coefficients,

$$\Big(\sum_{t \ge 0} L(t)\, z^t\Big)(1 - z)^{2n+3} = h(z).$$

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public theorem almostIDP_hStar_factorization (n : ℕ) (hn : 2 ≤ n) :
    IsHStarPolynomial (weightedSimplex (almostIDPWeights n))
      (evenGeometricFactor n * almostIDPQuartic)
    := by
  simpa only [explicit_factorization n hn] using weighted_hstar (almostIDPWeights n)

end MetaMathlibExt
