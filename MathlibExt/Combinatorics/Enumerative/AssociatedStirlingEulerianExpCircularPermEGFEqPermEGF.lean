/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc

/-!
# Exponential of the circular permutation generating function

The circular and all-permutation excedance generating functions are related by
formal exponentiation. The bounded-cycle recurrence gives a convolution of
excedance polynomials. After factorial normalization, this yields the differential
equation whose solution is determined by its constant coefficient.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6.
-/

namespace MetaMathlibExt

section

open Polynomial

private noncomputable def weightPoly (n : ℕ) (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] : Polynomial ℕ :=
  ∑ σ ∈ Finset.univ.filter P, X ^ excedanceCount n σ

private theorem weightPoly_coeff (n m : ℕ) (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] :
    (weightPoly n P).coeff m =
      ((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m)).card := by
  simp [weightPoly, coeff_X_pow, eq_comm, Finset.sum_boole]

private theorem weightPoly_coeff_zero (n m b : ℕ) (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] (hb : ∀ σ, P σ → excedanceCount n σ ≤ b) (hm : b < m) :
    (weightPoly n P).coeff m = 0 := by
  rw [weightPoly_coeff, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have := hb σ hσ.1
  omega

private theorem weightPoly_succ_coeff_zero (n m : ℕ)
    (P : Equiv.Perm (Fin (n + 1)) → Prop) [DecidablePred P] (hm : n < m) :
    (weightPoly (n + 1) P).coeff m = 0 := by
  apply weightPoly_coeff_zero (n + 1) m n P _ hm
  intro σ _
  have hsub : Finset.univ.filter (fun i : Fin (n + 1) => i < σ i) ⊆
      Finset.univ.erase (Fin.last n) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro he
    subst i
    exact (not_lt_of_ge (Fin.le_last _)) hi
  have := Finset.card_le_card hsub
  simpa [excedanceCount] using this

private theorem weightPoly_all_coeff_zero (n m : ℕ) (hm : n < m) :
    (weightPoly n (fun _ => True)).coeff m = 0 := by
  apply weightPoly_coeff_zero n m n _ _ hm
  intro σ _
  simpa [excedanceCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => i < σ i)

private theorem all_coeff_eq_rMinus (r n m : ℕ) (hr : 1 ≤ r) (hn : n ≤ r) :
    (weightPoly n (fun _ => True)).coeff m = rMinusAssociatedStirlingEulerian r n m := by
  have hP : ∀ σ : Equiv.Perm (Fin n), IsRMinusAssociatedCyclePerm r n σ := by
    intro σ
    refine ⟨fun _ _ => hr, fun k hk => ?_⟩
    have h1 := Equiv.Perm.le_card_support_of_mem_cycleType (Multiset.mem_toFinset.mp hk)
    have h2 : σ.support.card ≤ n := by
      simpa using Finset.card_le_card (Finset.subset_univ σ.support)
    omega
  rw [weightPoly_coeff, rMinusAssociatedStirlingEulerian]
  simp only [Finset.filter_true, Finset.filter_true_of_mem (fun σ _ => hP σ)]

private theorem circ_coeff (n m : ℕ) :
    (weightPoly n (fun σ => 0 < n ∧ ∀ i j, σ.SameCycle i j)).coeff m =
      circularEulerian n m := by
  rw [weightPoly_coeff, circularEulerian, Finset.filter_filter]

private theorem weightPoly_recurrence (n : ℕ) :
    weightPoly (n + 1) (fun _ => True) =
      ∑ j ∈ Finset.range (n + 1), C (n.choose j) *
        (weightPoly (j + 1) (fun σ => 0 < j + 1 ∧ ∀ i k, σ.SameCycle i k) *
          weightPoly (n - j) (fun _ => True)) := by
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_mul]
  by_cases hm : m ≤ n
  · have h := rMinusAssociatedStirlingEulerian_succ (n + 2) n m (by omega) hm
    simp only [all_coeff_eq_rMinus (n + 2) (n + 1) m (by omega) (by omega)]
    rw [h]
    have hI : Finset.Icc 1 (n + 2 - 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hI, Finset.sum_insert hnmem]
    simp only [Nat.choose_eq_zero_of_lt (by omega : n < n + 1), zero_mul, zero_add]
    have hRange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hRange, Finset.sum_insert (by simp)]
    have hOne : weightPoly 1 (fun σ => 0 < 1 ∧ ∀ i k, σ.SameCycle i k) = 1 := by
      have hP : ∀ σ : Equiv.Perm (Fin 1), 0 < 1 ∧ ∀ i k, σ.SameCycle i k := by
        intro σ
        exact ⟨by decide, fun i k => Subsingleton.elim i k ▸ Equiv.Perm.SameCycle.refl σ i⟩
      have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
      unfold weightPoly
      rw [Finset.filter_true_of_mem (fun σ _ => hP σ)]
      simp [Finset.univ_unique, he]
    have hZero :
        ∑ a ∈ Finset.antidiagonal m,
          (weightPoly (0 + 1) (fun σ => 0 < 0 + 1 ∧ ∀ i k, σ.SameCycle i k)).coeff a.1 *
            (weightPoly (n - 0) (fun _ => True)).coeff a.2 =
          rMinusAssociatedStirlingEulerian (n + 2) n m := by
      rw [← coeff_mul, hOne, one_mul, Nat.sub_zero,
        all_coeff_eq_rMinus (n + 2) n m (by omega) (by omega)]
    rw [Nat.choose_zero_right, one_mul, hZero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [circ_coeff, all_coeff_eq_rMinus (n + 2) (n - j) (m - i) (by omega) (by omega)]
  · have hmn : n < m := by omega
    rw [weightPoly_succ_coeff_zero n m _ hmn]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    rintro ⟨i, k⟩ hik
    have hik' := Finset.mem_antidiagonal.mp hik
    by_cases hi : j < i
    · rw [weightPoly_succ_coeff_zero j i _ hi, zero_mul]
    · have hk : n - j < k := by omega
      rw [weightPoly_all_coeff_zero (n - j) k hk, mul_zero]

private theorem eval_weightPoly {R : Type*} [CommRing R] (x : R) (n : ℕ)
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    eval₂ (Nat.castRingHom R) x (weightPoly n P) =
      ∑ σ ∈ Finset.univ.filter P, x ^ excedanceCount n σ := by
  simp [weightPoly, eval₂_finsetSum]

private theorem coeff_weightPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (n : ℕ) (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] :
    PowerSeries.coeff n (permExcedanceCycleEGF P x 1) =
      ((n.factorial : ℚ)⁻¹) • eval₂ (Nat.castRingHom R) x (weightPoly n (P n)) := by
  rw [coeff_permExcedanceCycleEGF, eval_weightPoly]
  simp only [one_pow, mul_one]

private theorem derivative_coeff_weightPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (n : ℕ) (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] :
    PowerSeries.coeff n (PowerSeries.derivative (permExcedanceCycleEGF P x 1)) =
      ((n.factorial : ℚ)⁻¹) • eval₂ (Nat.castRingHom R) x (weightPoly (n + 1) (P (n + 1))) := by
  have hrat : (((n + 1).factorial : ℚ)⁻¹) * ((n + 1 : ℕ) : ℚ) = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp only [mul_inv_rev, mul_assoc]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [inv_mul_cancel₀ hne, mul_one]
  rw [PowerSeries.coeff_derivative, coeff_weightPoly, Algebra.smul_def, Algebra.smul_def]
  rw [mul_right_comm, ← Nat.cast_succ, ← map_natCast (algebraMap ℚ R) (n + 1),
    ← map_mul, hrat]

private theorem derivative_permEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.derivative (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.derivative
          (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) := by
  rw [mul_comm]
  apply PowerSeries.ext
  intro n
  rw [derivative_coeff_weightPoly, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_weightPoly, derivative_coeff_weightPoly]
  have hrec := congrArg (eval₂ (Nat.castRingHom R) x) (weightPoly_recurrence n)
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C] at hrec
  rw [hrec, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  have hrat : (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) =
      (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ := by
    rw [Nat.cast_choose ℚ hjn]
    field_simp
  simp only [Algebra.smul_def]
  have hcast : (Nat.castRingHom R) (n.choose j) = (n.choose j : R) := rfl
  rw [hcast]
  rw [← map_natCast (algebraMap ℚ R), ← mul_assoc, ← map_mul, hrat, map_mul]
  ring

end

open PowerSeries

private theorem eq_exp_subst_of_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (C A : PowerSeries R) (hC : constantCoeff C = 0) (hA : constantCoeff A = 1)
    (hD : derivative A = A * derivative C) : A = subst C (exp R) := by
  let : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  have hE : derivative (subst C (exp R)) = subst C (exp R) * derivative C := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hC), derivative_exp]
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff]
      rw [hA]
      symm
      exact (constantCoeff_subst_of_constantCoeff_zero hC (exp R)).trans (by simp)
    | succ n =>
      have hprod : coeff n (A * derivative C) =
          coeff n (subst C (exp R) * derivative C) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ hij
        rw [ih i (Nat.lt_succ_of_le (Nat.le.intro
          (Finset.mem_antidiagonal.mp hij)))]
      have h := congrArg (coeff n) hD
      rw [coeff_derivative, hprod, ← hE, coeff_derivative] at h
      rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul,
        mul_comm, ← nsmul_eq_mul] at h
      exact (smul_right_inj (Nat.succ_ne_zero n)).mp h

/-- **Logarithm of the Eulerian generating function.** Let $R$ be a commutative $\mathbb{Q}$-algebra
and $x \in R$, and work with formal power series in $u$ over $R$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$), and let $S_n$ be the
set of permutations of $\{0, \dots, n-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \sum_{\sigma \in S_n} x^{e(\sigma)} u^n/n!$ be the exponential generating
function of excedances over all permutations, and let $C(x,u)$ be the same sum restricted to
circular permutations, that is, to the permutations of $n \ge 1$ points that consist of a single
cycle. Then $\exp C(x,u) = A(x,u)$, that is, $C(x,u) = \ln A(x,u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6 (`jis-2025-25.5.7-thm-6`). -/
public theorem exp_circularPermEGF_eq_permEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1
    := by
  symm
  apply eq_exp_subst_of_derivative
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
    simp
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
      coeff_zero_permExcedanceCycleEGF_true x 1
  · exact derivative_permEGF x

end MetaMathlibExt
