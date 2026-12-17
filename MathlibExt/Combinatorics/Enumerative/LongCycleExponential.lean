/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.RingTheory.PowerSeries.Exp
import all MathlibExt.Combinatorics.AssociatedStirlingEulerian
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# Exponential formula for permutations with long cycles

Point at one label. Its cycle is circular, has allowed length, and contributes its own
excedances; the other labels form another permutation with long cycles. The convolution
for the two excedance counts gives the differential equation for the generating function.
When every cycle length is allowed, the existing unrestricted circular-series exponential
identity supplies the result.
-/

namespace MetaMathlibExt.LongCycleSeries

open Finset PowerSeries Equiv

private abbrev long (r n : ℕ) := univ.filter (IsRAssociatedCyclePerm r n)
private abbrev circ (n : ℕ) := univ.filter (fun σ : Perm (Fin n) ↦ 0 < n ∧ ∀ i j, σ.SameCycle i j)
private abbrev weight {R : Type*} [CommRing R] (x : R) {n : ℕ} (s : Finset (Perm (Fin n))) :=
  ∑ σ ∈ s, x ^ excedanceCount n σ

-- Sum the product by total excedance, then by the excedance of its circular factor.
private lemma weighted_pairs {R α β : Type*} [CommRing R] (x : R) (n : ℕ)
    (s : Finset α) (t : Finset β) (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ f ∈ s, 0 < a f) (hm : ∀ f ∈ s, ∀ g ∈ t, a f + b g ≤ n) :
    ∑ m ∈ range (n + 1), ((∑ i ∈ Icc 1 m,
      (s.filter (fun f ↦ a f = i)).card * (t.filter (fun g ↦ b g = m - i)).card : ℕ) : R) * x ^ m =
    (∑ f ∈ s, x ^ a f) * ∑ g ∈ t, x ^ b g := by
  classical
  rw [← weighted_convolution s t a b x n hm]
  apply sum_congr rfl; intro m _; congr 1
  have zero : s.filter (fun f ↦ a f = 0) = ∅ := filter_false_of_mem fun i hi ↦ (ha i hi).ne'
  have dom : range (m + 1) = insert 0 (Icc 1 m) := by ext i; simp; omega
  rw [dom, sum_insert (by simp), zero]; simp [Nat.cast_sum]


private lemma large {R : Type*} [CommRing R] (x : R) {r n : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ n) :
    weight x (long r (n + 1)) = ∑ j ∈ Icc r n, (n.choose j : R) *
      weight x (circ (j + 1)) * weight x (long r (n - j)) := by
  classical
  have hw : weight x (long r (n + 1)) = ∑ m ∈ range (n + 1),
      (rAssociatedStirlingEulerian r (n + 1) m : R) * x ^ m := by
    symm; simpa only [weight, rAssociatedStirlingEulerian, sum_const, nsmul_eq_mul] using
      sum_fiberwise_of_maps_to' (s := long r (n + 1)) (t := range (n + 1))
        (fun σ _ ↦ mem_range.mpr (excedanceCount_lt_of_pos _ σ (Nat.succ_pos _))) (fun m ↦ x ^ m)
  rw [hw]
  calc
    _ = ∑ m ∈ range (n + 1), ∑ j ∈ Icc r n, (n.choose j : R) *
        ((∑ i ∈ Icc 1 m, circularEulerian (j + 1) i *
          rAssociatedStirlingEulerian r (n - j) (m - i) : ℕ) : R) * x ^ m := by
      apply sum_congr rfl; intro m hm
      rw [rAssociatedStirlingEulerian_succ r n m hr (Nat.le_of_lt_succ (mem_range.mp hm)) hn,
        Nat.cast_sum, sum_mul]
      simp only [Nat.cast_mul]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro j hj
      simp_rw [mul_assoc]; rw [← mul_sum]; congr 1
      have hj' := mem_Icc.mp hj
      have e := weighted_pairs x n (circ (j + 1)) (long r (n - j))
        (excedanceCount (j + 1)) (excedanceCount (n - j))
        (fun σ h ↦ circular_excedance_pos (by omega) σ (mem_filter.mp h).2.2)
        (fun σ _ τ _ ↦ by
          have h₁ := excedanceCount_lt_of_pos _ σ (Nat.succ_pos _)
          have h₂ := excedanceCount_le (n - j) τ
          omega)
      simpa only [circ, long, filter_filter, circularEulerian, rAssociatedStirlingEulerian] using e

-- On at most r + 1 labels a nonempty allowed permutation must be a full (r + 1)-cycle.
private lemma small_iff {r n : ℕ} (hn : n ≤ r) (σ : Perm (Fin (n + 1))) :
    IsRAssociatedCyclePerm r (n + 1) σ ↔ r = n ∧ ∀ i j, σ.SameCycle i j := by
  constructor
  · intro h
    have low := (associated_iff_orbitFinset r (n+1) σ).mp h
    have high (i : Fin (n+1)) : (orbitFinset σ i).card ≤ n+1 := by
      simpa using card_le_univ (orbitFinset σ i)
    have hz := low 0; have ht := high 0
    refine ⟨by omega, fun i j ↦ ?_⟩
    have all : orbitFinset σ i = univ := eq_univ_of_card _ (by
      rw [Fintype.card_fin]; have := low i; have := high i; omega)
    exact mem_orbitFinset.mp (all ▸ mem_univ j)
  · rintro ⟨rfl, hall⟩; exact circular_associated (Nat.lt_succ_self r) σ hall

private lemma empty_weight {R : Type*} [CommRing R] (x : R) (r : ℕ) :
    weight x (long r 0) = 1 := by
  have h : IsRAssociatedCyclePerm r 0 1 := by simp [IsRAssociatedCyclePerm]
  simp [weight, long, filter_singleton, h, excedanceCount]

private lemma pointed {R : Type*} [CommRing R] (x : R) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    weight x (long r (n + 1)) = ∑ j ∈ Icc r n, (n.choose j : R) *
      weight x (circ (j + 1)) * weight x (long r (n - j)) := by
  by_cases h : r + 1 ≤ n
  · exact large x hr h
  · by_cases eq : r = n
    · subst n
      have e : long r (r + 1) = circ (r + 1) := by ext σ; simp [long, circ, small_iff le_rfl]
      have w0 := (congrArg (fun d ↦ weight x (long r d)) (Nat.sub_self r)).trans (empty_weight x r)
      rw [e]; simp [w0]
    · have hn : n < r := by omega
      have e : long r (n + 1) = ∅ := by ext σ; simp [long, small_iff hn.le, eq]
      simp [e, Icc_eq_empty_of_lt hn, weight]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable abbrev A (x : R) (r : ℕ) :=
  permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1
private noncomputable abbrev H (x : R) (r : ℕ) := permExcedanceCycleEGF
  (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1
private abbrev scale (n : ℕ) (a : R) := ((n.factorial : ℚ)⁻¹) • a

private lemma coeff_A (x : R) (r n : ℕ) : coeff n (A x r) = scale n (weight x (long r n)) := by
  simp [A, coeff_permExcedanceCycleEGF, weight, scale, long]

private lemma coeff_H (x : R) (r n : ℕ) : coeff n (H x r) =
    if r < n then scale n (weight x (circ n)) else 0 := by
  change _ = if r + 1 ≤ n then _ else _
  by_cases hr : r + 1 ≤ n <;> simp [H, coeff_permExcedanceCycleEGF, circ, weight, scale, hr]

private lemma differential (x : R) {r : ℕ} (hr : 1 ≤ r) :
    derivative (A x r) = derivative (H x r) * A x r := by
  ext n
  rw [coeff_derivative, coeff_A, factorial_succ_weight, pointed x hr n, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ coeff j (derivative (H x r)) *
      coeff k (A x r))]
  have dom : Icc r n = (range (n + 1)).filter (r ≤ ·) := by
    ext j; simp only [mem_Icc, mem_filter, mem_range]; omega
  rw [dom, sum_filter, Finset.smul_sum]; apply sum_congr rfl; intro j hj
  rw [coeff_derivative, coeff_H, coeff_A]
  by_cases h : r ≤ j
  · simp only [h, Nat.lt_succ_iff, ite_true, factorial_succ_weight]
    exact (factorial_choose_weight n j (Nat.le_of_lt_succ (mem_range.mp hj)) ..).symm
  · simp [h]

private lemma initial_A (x : R) (r : ℕ) : constantCoeff (A x r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_A, empty_weight]; simp [scale]

private lemma initial_H (x : R) (r : ℕ) : constantCoeff (H x r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_H]; simp

private lemma positive_case (x : R) {r : ℕ} (hr : 1 ≤ r) : subst (H x r) (exp R) = A x r := by
  exact (eq_subst_exp_of_derivative _ _ (initial_H x r) (initial_A x r) (differential x hr)).symm

private lemma zero_case (x : R) : subst (H x 0) (exp R) = A x 0 := by
  have hc : H x 0 = cycleEGF x := by
    ext n; simp [H, cycleEGF, coeff_permExcedanceCycleEGF, Nat.succ_le_iff, and_right_comm]
  rw [hc, subst_cycleEGF_eq]; ext n
  simp [A, coeff_permExcedanceCycleEGF, isRAssociated_zero]

end MetaMathlibExt.LongCycleSeries

namespace MetaMathlibExt

/-- **Logarithm of the generating function of permutations with long cycles.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 0$ an integer, and work with formal power
series in $u$ over $R$. For a permutation $\sigma$ write $e(\sigma)$ for its number of excedances
(points $i$ with $\sigma(i) > i$). Let
$C^{r+}(x,u) = \sum_{n \ge r+1} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points that consist of a single cycle, and let
$A^{r}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points all of whose cycles, fixed points included, have length greater than
$r$. Then $\exp C^{r+}(x,u) = A^{r}(x,u)$, that is, $C^{r+}(x,u) = \ln A^{r}(x,u)$.

At $r = 0$ every permutation has all cycle lengths greater than $0$, so $A^{0}(x,u)$ runs over
all permutations, $C^{0+}(x,u)$ over all circular permutations, and this is Theorem 6.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 33 (`jis-2025-25.5.7-cor-33`). -/
public theorem exp_circularRPlusPermEGF_eq_rAssociatedPermEGF {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1 := by
  cases r with
  | zero => exact LongCycleSeries.zero_case x
  | succ r => exact LongCycleSeries.positive_case x (Nat.succ_pos r)

end MetaMathlibExt
