/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexEhrhart
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexHStar
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith

/-!
# The $h^*$-polynomial of a weighted projective space simplex

Barycentric coordinates and residue classes describe the lattice points of dilated weighted
projective space simplices. Their generating series gives the explicit $h^*$-formula.

## References

* Benjamin Braun, Robert Davis, and Liam Solus, *Detecting the integer decomposition
  property and Ehrhart unimodality in reflexive simplices*, Adv. in Appl. Math. 100 (2018),
  122–142, Theorem 2.2; restated by Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and
  Liam Solus, *The Integer Decomposition Property and Weighted Projective Space Simplices*,
  INTEGERS 24 (2024), Article A60, Theorem 5.
-/

namespace MetaMathlibExt

private def simplexVertex {n : ℕ} (q : Fin n → ℕ) : Fin (n + 1) → (Fin n → ℝ) :=
  Fin.cons (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)

private theorem simplexVertex_range {n : ℕ} (q : Fin n → ℕ) :
    Set.range (simplexVertex q) =
      Set.range (fun i : Fin n => Pi.single i (1 : ℝ)) ∪ {fun i => -(q i : ℝ)} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inr rfl
    · exact Or.inl ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨i.succ, rfl⟩
    · exact ⟨0, rfl⟩

private theorem simplexVertex_combination {n : ℕ} (q : Fin n → ℕ)
    (c : Fin (n + 1) → ℝ) (i : Fin n) :
    (∑ j, c j • simplexVertex q j) i = c i.succ - (q i : ℝ) * c 0 := by
  simp [simplexVertex, Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_comm, sub_eq_add_neg, add_comm]

private theorem dilate_has_nonnegative_coordinates {n : ℕ} (q : Fin n → ℕ)
    (t : ℕ) (x : Fin n → ℝ) (hx : x ∈ polytopeDilate t (weightedSimplex q)) :
    ∃ c : Fin (n + 1) → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j = t ∧
      ∀ i, x i = c i.succ - (q i : ℝ) * c 0 := by
  classical
  obtain ⟨y, hy, rfl⟩ := hx
  rw [weightedSimplex, ← simplexVertex_range,
    convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw, hs, hwy⟩ := hy
  let c : Fin (n + 1) → ℝ := fun j => (t : ℝ) * if j ∈ s then w j else 0
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    dsimp [c]
    split_ifs with hj
    · exact mul_nonneg (Nat.cast_nonneg t) (hw j hj)
    · simp
  have hsum : ∑ j, c j = t := by
    simp [c, ← Finset.mul_sum, Finset.sum_ite_mem, hs]
  refine ⟨c, hc, hsum, fun i => ?_⟩
  rw [← simplexVertex_combination q c i]
  have hvec : (∑ j, c j • simplexVertex q j) = (t : ℝ) • y := by
    rw [← hwy, Finset.affineCombination_eq_linear_combination _ _ _ hs]
    simp [c, mul_smul, ← Finset.smul_sum, Finset.sum_ite_mem]
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hvec i |>.symm

private theorem mem_dilate_of_nonnegative_coordinates {n : ℕ} (q : Fin n → ℕ)
    (t : ℕ) (x : Fin n → ℝ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = t)
    (hx : ∀ i, x i = c i.succ - (q i : ℝ) * c 0) :
    x ∈ polytopeDilate t (weightedSimplex q) := by
  classical
  by_cases ht : t = 0
  · have hz : ∀ j, c j = 0 := by
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp
        (by simpa [ht] using hs) j (Finset.mem_univ j)
    refine ⟨simplexVertex q 0, ?_, ?_⟩
    · rw [weightedSimplex, ← simplexVertex_range]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · ext i
      simp [hx i, hz, ht]
  · have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
    let w : Fin (n + 1) → ℝ := fun j => c j / t
    have hw : ∀ j, 0 ≤ w j := fun j => div_nonneg (hc j) htpos.le
    have hw_sum : ∑ j, w j = 1 := by
      simp [w, ← Finset.sum_div, hs, ne_of_gt htpos]
    let y : Fin n → ℝ := ∑ j, w j • simplexVertex q j
    have hy : y ∈ weightedSimplex q := by
      rw [weightedSimplex, ← simplexVertex_range]
      exact mem_convexHull_of_exists_fintype w (simplexVertex q) hw hw_sum
        (fun j => ⟨j, rfl⟩) rfl
    refine ⟨y, hy, ?_⟩
    ext i
    dsimp only [y]
    rw [hx i, simplexVertex_combination]
    dsimp [w]
    field_simp

private theorem sum_quotients_le (q : List ℕ) (b : ℕ) :
    (q.map fun a => a * b / (1 + q.sum)).sum ≤ b := by
  have hsum : ∑ i : Fin q.length, q.get i = q.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  have hfloor : (∑ i : Fin q.length, q.get i * b / (1 + q.sum)) =
      (q.map fun a => a * b / (1 + q.sum)).sum := by
    conv_rhs => rw [← List.ofFn_get q, List.map_ofFn, List.sum_ofFn]
    simp only [List.ofFn_get, Function.comp_apply]
  have hmul : (1 + q.sum) * (q.map fun a => a * b / (1 + q.sum)).sum ≤
      q.sum * b := by
    rw [← hfloor, Finset.mul_sum, ← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self (q.get i * b) (1 + q.sum)
  by_contra h
  have hb : b + 1 ≤ (q.map fun a => a * b / (1 + q.sum)).sum := by omega
  have hm := Nat.mul_le_mul_left (1 + q.sum) hb
  have hmb := hm.trans hmul
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hmb
  omega

private theorem coordinates_height {n : ℕ} (q : Fin n → ℕ) (t : ℕ)
    (x : Fin n → ℤ) (c : Fin (n + 1) → ℝ) (hs : ∑ j, c j = t)
    (hx : ∀ i, (x i : ℝ) = c i.succ - (q i : ℝ) * c 0) :
    (1 + ∑ i, (q i : ℝ)) * c 0 = (t : ℝ) - ∑ i, (x i : ℝ) := by
  rw [Fin.sum_univ_succ] at hs
  simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul]
  nlinarith [hs]

private def residuePoint (q : List ℕ) (b : ℕ) (k : Fin (q.length + 1) → ℕ) :
    Fin q.length → ℤ := fun i =>
  k i.succ - (q.get i : ℤ) * k 0 - (q.get i * b / (1 + q.sum) : ℕ)

private theorem residuePoint_height (q : List ℕ) (b : ℕ)
    (k : Fin (q.length + 1) → ℕ) :
    (weightStatistic q b + ∑ j, k j : ℕ) - (∑ i, residuePoint q b k i : ℤ) =
      ((1 + q.sum : ℕ) : ℤ) * k 0 + b := by
  have hsum : ∑ i : Fin q.length, (q.get i : ℤ) = q.sum := by
    norm_cast
    rw [← List.sum_ofFn, List.ofFn_get]
  have hfloor : ∑ i : Fin q.length, (q.get i * b / (1 + q.sum) : ℕ) =
      (q.map fun a => a * b / (1 + q.sum)).sum := by
    conv_rhs => rw [← List.ofFn_get q, List.map_ofFn, List.sum_ofFn]
    simp only [List.ofFn_get, Function.comp_apply]
  simp only [residuePoint, weightStatistic, Nat.cast_add, Nat.cast_sub (sum_quotients_le q b),
    Fin.sum_univ_succ, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    ← Nat.cast_sum, hfloor]
  push_cast
  ring

private theorem residuePoint_mem (q : List ℕ) (hq : ∀ a ∈ q, 1 ≤ a) (b : ℕ)
    (k : Fin (q.length + 1) → ℕ) :
    IsLatticePoint (polytopeDilate (weightStatistic q b + ∑ j, k j)
      (weightedSimplexList q)) (residuePoint q b k) := by
  have hsum_nonneg : (0 : ℝ) ≤ q.sum := by
    exact_mod_cast List.sum_nonneg fun a ha => Nat.le_trans (Nat.zero_le 1) (hq a ha)
  have hN : (0 : ℝ) < (1 + q.sum : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      add_pos_of_pos_of_nonneg zero_lt_one hsum_nonneg
  have hsum : ∑ i : Fin q.length, (q.get i : ℝ) = q.sum := by
    norm_cast
    rw [← List.sum_ofFn, List.ofFn_get]
  have hfloor : ∑ i : Fin q.length, (q.get i * b / (1 + q.sum) : ℕ) =
      (q.map fun a => a * b / (1 + q.sum)).sum := by
    conv_rhs => rw [← List.ofFn_get q, List.map_ofFn, List.sum_ofFn]
    simp only [List.ofFn_get, Function.comp_apply]
  let c : Fin (q.length + 1) → ℝ := Fin.cons
    ((k 0 : ℝ) + (b : ℝ) / (1 + q.sum : ℕ))
    (fun i => (k i.succ : ℝ) + (q.get i : ℝ) * b / (1 + q.sum : ℕ) -
      (q.get i * b / (1 + q.sum) : ℕ))
  apply mem_dilate_of_nonnegative_coordinates q.get _ _ c
  · refine Fin.cases ?_ (fun i => ?_)
    · simp only [c, Fin.cons_zero]
      positivity
    · have hi : (q.get i * b / (1 + q.sum) : ℕ) * (1 + q.sum) ≤ q.get i * b :=
        Nat.div_mul_le_self _ _
      have hiR : ((q.get i * b / (1 + q.sum) : ℕ) : ℝ) * (1 + q.sum : ℕ) ≤
          (q.get i : ℝ) * b := by exact_mod_cast hi
      have hdiv := (le_div_iff₀ hN).mpr hiR
      simp only [c, Fin.cons_succ]
      have hki : (0 : ℝ) ≤ k i.succ := Nat.cast_nonneg _
      linarith only [hdiv, hki]
  · have hfloorR : ∑ i : Fin q.length, ((q.get i * b / (1 + q.sum) : ℕ) : ℝ) =
        (q.map fun a => a * b / (1 + q.sum)).sum := by exact_mod_cast hfloor
    simp only [c, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_mul, hsum, hfloorR, Nat.cast_add, weightStatistic,
      Nat.cast_sub (sum_quotients_le q b), Nat.cast_sum]
    have hcancel : (b : ℝ) / (1 + q.sum : ℕ) + (q.sum : ℝ) * b / (1 + q.sum : ℕ) = b := by
      rw [← add_div]
      have heq : (b : ℝ) + (q.sum : ℝ) * b = (1 + q.sum : ℕ) * (b : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [heq, mul_div_cancel_left₀ _ (ne_of_gt hN)]
    simp only [Nat.cast_add, Nat.cast_one] at hcancel ⊢
    linarith only [hcancel]
  · intro i
    simp only [c, Fin.cons_zero, Fin.cons_succ, residuePoint, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast]
    ring

private theorem residuePoint_surjective (q : List ℕ) (t : ℕ) (x : Fin q.length → ℤ)
    (hx : IsLatticePoint (polytopeDilate t (weightedSimplexList q)) x) :
    ∃ b : ℕ, b < 1 + q.sum ∧ ∃ k : Fin (q.length + 1) → ℕ,
      weightStatistic q b + ∑ j, k j = t ∧ residuePoint q b k = x := by
  obtain ⟨c, hc, hs, hcoord⟩ := dilate_has_nonnegative_coordinates q.get t _ hx
  let N := 1 + q.sum
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hsum : ∑ i : Fin q.length, (q.get i : ℝ) = q.sum := by
    norm_cast
    rw [← List.sum_ofFn, List.ofFn_get]
  have hheight : (N : ℝ) * c 0 = (t : ℝ) - ∑ i, (x i : ℝ) := by
    have hh := coordinates_height q.get t x c hs hcoord
    simpa [N, hsum] using hh
  let z : ℤ := ⌊c 0⌋
  let m : ℤ := (t : ℤ) - ∑ i, x i - (N : ℤ) * z
  have hmR : (m : ℝ) = (N : ℝ) * (c 0 - z) := by
    dsimp [m]
    push_cast
    rw [← hheight]
    ring
  have hm : 0 ≤ m ∧ m < N := by
    have hlo := Int.floor_le (c 0)
    have hhi := Int.lt_floor_add_one (c 0)
    have hmullo := mul_nonneg hN.le (sub_nonneg.mpr hlo)
    have hmulhi := mul_lt_mul_of_pos_left (by linarith : c 0 - (z : ℝ) < 1) hN
    constructor
    · exact_mod_cast (hmR ▸ hmullo)
    · have : (m : ℝ) < N := by linarith [hmR]
      exact_mod_cast this
  let b := m.toNat
  have hb : (b : ℤ) = m := Int.toNat_of_nonneg hm.1
  have hb_lt : b < N := by exact_mod_cast (hb ▸ hm.2)
  let k : Fin (q.length + 1) → ℕ := fun j => (⌊c j⌋ : ℤ).toNat
  have hk : ∀ j, (k j : ℤ) = ⌊c j⌋ := fun j =>
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hc j))
  have hc0 : c 0 = (k 0 : ℝ) + (b : ℝ) / N := by
    have hk0 : (k 0 : ℝ) = z := by exact_mod_cast hk 0
    have hbR : (b : ℝ) = m := by exact_mod_cast hb
    rw [hk0, hbR, hmR]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hN)]
    ring
  have hpoint : residuePoint q b k = x := by
    ext i
    have hci : c i.succ = (((x i + (q.get i : ℤ) * k 0 : ℤ) : ℝ)) +
        ((q.get i * b : ℕ) : ℝ) / N := by
      have hi := hcoord i
      rw [hc0] at hi
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      calc
        _ = (x i : ℝ) + (q.get i : ℝ) * ((k 0 : ℝ) + (b : ℝ) / N) := by
          linarith only [hi]
        _ = _ := by ring
    have hf : ⌊((q.get i * b : ℕ) : ℝ) / N⌋ = (q.get i * b / N : ℕ) := by
      rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv]
    have hki : (k i.succ : ℤ) = x i + (q.get i : ℤ) * k 0 + (q.get i * b / N : ℕ) := by
      rw [hk, hci, Int.floor_intCast_add, hf]
    dsimp [residuePoint]
    change (k i.succ : ℤ) - (q.get i : ℤ) * k 0 - (q.get i * b / N : ℕ) = x i
    omega
  refine ⟨b, hb_lt, k, ?_, hpoint⟩
  have hh := residuePoint_height q b k
  rw [hpoint] at hh
  have hm' : (t : ℤ) - ∑ i, x i = (N : ℤ) * k 0 + b := by
    dsimp [m] at hb
    rw [hk]
    change (t : ℤ) - ∑ i, x i = (N : ℤ) * z + b
    omega
  dsimp [N] at hm'
  simp only [Nat.cast_add, Nat.cast_one] at hh hm'
  exact_mod_cast (by omega : ((weightStatistic q b + ∑ j, k j : ℕ) : ℤ) = t)

private theorem residuePoint_injective (q : List ℕ) (t : ℕ)
    (b b' : ℕ) (k k' : Fin (q.length + 1) → ℕ)
    (hb : b < 1 + q.sum) (hb' : b' < 1 + q.sum)
    (ht : weightStatistic q b + ∑ j, k j = t)
    (ht' : weightStatistic q b' + ∑ j, k' j = t)
    (hx : residuePoint q b k = residuePoint q b' k') : b = b' ∧ k = k' := by
  have h := residuePoint_height q b k
  have h' := residuePoint_height q b' k'
  rw [ht, hx] at h
  rw [ht'] at h'
  have hmass : (1 + q.sum) * k 0 + b = (1 + q.sum) * k' 0 + b' := by
    exact_mod_cast h.symm.trans h'
  have hmod := congrArg (fun m => m % (1 + q.sum)) hmass
  have hbb : b = b' := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using hmod
  have hzero : k 0 = k' 0 := by
    rw [hbb] at hmass
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hmass)
  refine ⟨hbb, ?_⟩
  ext j
  refine Fin.cases hzero (fun i => ?_) j
  have hi := congrFun hx i
  simp only [residuePoint, hbb, hzero] at hi
  exact_mod_cast (by omega : (k i.succ : ℤ) = k' i.succ)

private noncomputable def residueData (q : List ℕ) (t : ℕ) :
    Finset (Σ _ : ℕ, Fin (q.length + 1) →₀ ℕ) := by
  classical
  exact ((Finset.range (1 + q.sum)).filter fun b => weightStatistic q b ≤ t).sigma
    fun b => Finset.finsuppAntidiag Finset.univ (t - weightStatistic q b)

private theorem mem_residueData (q : List ℕ) (t : ℕ)
    (p : Σ _ : ℕ, Fin (q.length + 1) →₀ ℕ) :
    p ∈ residueData q t ↔ p.1 < 1 + q.sum ∧ weightStatistic q p.1 + ∑ j, p.2 j = t := by
  classical
  simp only [residueData, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
    Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  change ((p.1 < 1 + q.sum ∧ weightStatistic q p.1 ≤ t) ∧
    (∑ j, p.2 j) = t - weightStatistic q p.1) ↔ _
  omega

private theorem ehrhart_eq_residueData_card (q : List ℕ) (hq : ∀ a ∈ q, 1 ≤ a) (t : ℕ) :
    ehrhart (weightedSimplexList q) t = (residueData q t).card := by
  let f : (Σ _ : ℕ, Fin (q.length + 1) →₀ ℕ) → (Fin q.length → ℤ) :=
    fun p => residuePoint q p.1 p.2
  have hbij : Set.BijOn f (residueData q t)
      {x | IsLatticePoint (polytopeDilate t (weightedSimplexList q)) x} := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨_, ht⟩ := (mem_residueData q t p).mp hp
      have hm := residuePoint_mem q hq p.1 p.2
      simpa only [f, Set.mem_ofPred_eq, ht] using hm
    · intro p hp p' hp' heq
      obtain ⟨hb, ht⟩ := (mem_residueData q t p).mp hp
      obtain ⟨hb', ht'⟩ := (mem_residueData q t p').mp hp'
      obtain ⟨hbb, hkk⟩ := residuePoint_injective q t p.1 p'.1 p.2 p'.2 hb hb' ht ht' heq
      exact Sigma.ext hbb (heq_of_eq (Finsupp.ext fun j => congrFun hkk j))
    · intro x hx
      obtain ⟨b, hb, k, ht, hk⟩ := residuePoint_surjective q t x hx
      let g : Fin (q.length + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm k
      have hg : (g : Fin (q.length + 1) → ℕ) = k :=
        Finsupp.equivFunOnFinite.apply_symm_apply k
      refine ⟨⟨b, g⟩, ?_, ?_⟩
      · apply (mem_residueData q t ⟨b, g⟩).mpr
        exact ⟨hb, by simpa only [hg] using ht⟩
      · simpa only [f, hg] using hk
  simpa only [ehrhart, Set.ncard_coe_finset] using hbij.ncard_eq.symm

private theorem ehrhart_series (q : List ℕ) (hq : ∀ a ∈ q, 1 ≤ a) :
    PowerSeries.mk (fun t => (ehrhart (weightedSimplexList q) t : ℤ)) =
      (hStarFormula q : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (q.length + 1) := by
  classical
  have hpoly : (hStarFormula q : PowerSeries ℤ) =
      ∑ b ∈ Finset.range (q.sum + 1), PowerSeries.X ^ weightStatistic q b := by
    unfold hStarFormula
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
  have hprod : (∏ _j : Fin (q.length + 1), (PowerSeries.mk 1 : PowerSeries ℤ)) =
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ (q.length + 1) := by simp
  have hcoeff (u : ℕ) : PowerSeries.coeff u ((PowerSeries.mk 1 : PowerSeries ℤ) ^
      (q.length + 1)) =
      (Finset.finsuppAntidiag (Finset.univ : Finset (Fin (q.length + 1))) u).card := by
    rw [← hprod, PowerSeries.coeff_prod]
    simp
  ext t
  rw [PowerSeries.coeff_mk, ehrhart_eq_residueData_card q hq, residueData, Finset.card_sigma,
    Finset.sum_filter, hpoly, Finset.sum_mul]
  simp only [map_sum, PowerSeries.coeff_X_pow_mul', hcoeff, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.add_comm 1 q.sum]

/-- **The $h^*$-polynomial of a weighted projective space simplex.** Let $q = (q_1, \dots, q_n)$
be a list of positive integers, let $\Delta_{(1,q)} \subset \mathbb{R}^n$ be the weighted
projective space simplex, and let $L(t)$ be the number of lattice points in its $t$-th dilate
$t \Delta_{(1,q)}$. Then, as formal power series over $\mathbb{Z}$,
$$\Big(\sum_{t \ge 0} L(t) z^t\Big)(1 - z)^{n+1} = \sum_{b=0}^{q_1 + \cdots + q_n} z^{w(q,b)},$$
where $w(q, b) = b - \sum_{i=1}^{n} \lfloor q_i b / (1 + q_1 + \cdots + q_n) \rfloor$ is the
weight statistic.

Source: Benjamin Braun, Robert Davis, and Liam Solus, *Detecting the integer decomposition
property and Ehrhart unimodality in reflexive simplices*, Adv. in Appl. Math. 100 (2018),
122–142, Theorem 2.2; restated by Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and
Liam Solus, *The Integer Decomposition Property and Weighted Projective Space Simplices*,
INTEGERS 24 (2024), Article A60, Theorem 5. -/
public theorem weightedSimplex_hStar_formula (q : List ℕ) (hq : ∀ a ∈ q, 1 ≤ a) :
    IsHStarPolynomial (weightedSimplexList q) (hStarFormula q) := by
  unfold IsHStarPolynomial
  rw [ehrhart_series q hq, Fintype.card_fin, mul_assoc, ← mul_pow,
    PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]

end MetaMathlibExt
