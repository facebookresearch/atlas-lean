/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq

/-!
# Exponential generating function of permutations with bounded cycle lengths

The generating function of permutations with cycle lengths at most `r`, for `2 ≤ r`, weighted
by `x` per excedance and `q` per cycle, is the exponential of `q` times the bounded
circular-permutation generating function. Pointing at the cycle through the largest point
(`sum_cycleLengths_succ_weight`) gives a differential equation, and uniqueness with a prescribed
constant coefficient identifies the series. The case `q = 1` is Theorem 11 of the source.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorems 11 and 15.
-/

namespace MetaMathlibExt

private theorem eq_of_linear_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (a f g : PowerSeries R) (hf : PowerSeries.derivative f = a * f)
    (hg : PowerSeries.derivative g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  classical
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hp : PowerSeries.coeff n (a * f) = PowerSeries.coeff n (a * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hpn := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have h := congrArg (PowerSeries.coeff n) hf
      have h' := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at h h'
      have he : PowerSeries.coeff (n + 1) f * (n + 1) =
          PowerSeries.coeff (n + 1) g * (n + 1) := h.trans (hp.trans h'.symm)
      have hu : IsUnit (n + 1 : R) := by
        have hq : IsUnit (n + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
        simpa only [map_add, map_natCast, map_one] using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel he

private theorem eq_subst_exp_of_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (F A : PowerSeries R) (hF : PowerSeries.constantCoeff F = 0)
    (hA : PowerSeries.constantCoeff A = 1)
    (hd : PowerSeries.derivative A = PowerSeries.derivative F * A) :
    A = PowerSeries.subst F (PowerSeries.exp R) := by
  apply eq_of_linear_derivative (PowerSeries.derivative F) A _ hd
  · rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF),
      PowerSeries.derivative_exp, mul_comm]
  · rw [hA]
    symm
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF
      (PowerSeries.exp R)).trans (by simp)

/-- The weight `x ^ e(σ) * q ^ c(σ)` of permutations with cycle lengths at most `r`, pointing at
the cycle through the largest point. -/
private theorem rMinus_weight_succ_q {R : Type*} [CommRing R]
    (x q : R) (r n : ℕ) (hr : 2 ≤ r) :
    ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r (n + 1)),
        x ^ excedanceCount (n + 1) σ * q ^ cycleQuotientCount σ =
      q * ((∑ j ∈ Finset.Icc 1 (r - 1), if j ≤ n then (n.choose j : R) *
        ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + 1)) =>
          0 < j + 1 ∧ ∀ i k, σ.SameCycle i k), x ^ excedanceCount (j + 1) σ) *
        (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r (n - j)),
          x ^ excedanceCount (n - j) σ * q ^ cycleQuotientCount σ)) else 0) +
      ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r n),
        x ^ excedanceCount n σ * q ^ cycleQuotientCount σ) := by
  classical
  have hfilter (m : ℕ) : Finset.univ.filter (IsRMinusAssociatedCyclePerm r m) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        ∀ i, (Finset.univ.filter (σ.SameCycle i)).card ≤ r) :=
    Finset.filter_congr fun σ _ => isRMinusAssociatedCyclePerm_iff_card_sameCycle_le σ
  simp only [hfilter]
  rw [sum_cycleLengths_succ_weight (· ≤ r) x q n]
  congr 1
  set g : ℕ → R := fun j => (n.choose j : R) *
    ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + 1)) =>
      0 < j + 1 ∧ ∀ a b, σ.SameCycle a b), x ^ excedanceCount (j + 1) σ) *
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n - j)) =>
      ∀ i, (Finset.univ.filter (σ.SameCycle i)).card ≤ r),
      x ^ excedanceCount (n - j) σ * q ^ cycleQuotientCount σ) with hg
  have hswap : (∑ j ∈ Finset.range (n + 1), if j + 1 ≤ r then g j else 0) =
      ∑ j ∈ Finset.range r, if j ≤ n then g j else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsplit : (∑ j ∈ Finset.range r, if j ≤ n then g j else 0) =
      (if 0 ≤ n then g 0 else 0) + ∑ j ∈ Finset.Icc 1 (r - 1), if j ≤ n then g j else 0 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r),
      show Finset.Ico (0 + 1) r = Finset.Icc 1 (r - 1) by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega]
  have hcirc1 : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (0 + 1)) =>
      0 < 0 + 1 ∧ ∀ a b, σ.SameCycle a b), x ^ excedanceCount (0 + 1) σ) = 1 := by
    have hp (σ : Equiv.Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
    simp [hp, excedanceCount, Finset.filter_true_of_mem]
  simp only [Nat.zero_le, ↓reduceIte] at hsplit
  rw [hswap, hsplit, add_comm]
  congr 1
  simp only [hg, Nat.choose_zero_right, Nat.cast_one, one_mul, hcirc1, Nat.sub_zero]

private theorem factorial_succ_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a : R) :
    (((n + 1).factorial : ℚ)⁻¹) • a * (n + 1) = ((n.factorial : ℚ)⁻¹) • a := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_exp R)
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_exp] at h
  simpa only [Algebra.smul_def, one_div, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun c => c * a) h

private theorem factorial_choose_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    (n j : ℕ) (hj : j ≤ n) (a b : R) :
    (((j.factorial : ℚ)⁻¹) • a) * ((((n - j).factorial : ℚ)⁻¹) • b) =
      ((n.factorial : ℚ)⁻¹) • ((n.choose j : R) * a * b) := by
  have hc : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hjf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj : ((n - j).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - j)
  have hq : (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
    field_simp
    nlinarith [hc]
  simp only [Algebra.smul_def]
  calc
    _ = algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹) * (a * b) := by
      rw [map_mul]
      ring
    _ = _ := by rw [hq, map_mul, map_natCast]; ring

private theorem derivative_circular_bounded {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.derivative
      (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) =
      1 + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C (((j.factorial : ℚ)⁻¹) •
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + 1)) =>
            0 < j + 1 ∧ ∀ i k, σ.SameCycle i k), x ^ excedanceCount (j + 1) σ)) *
          PowerSeries.X ^ j := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, map_add, map_sum, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul_X_pow]
  cases n with
  | zero =>
    have hp (σ : Equiv.Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
    simp [hr, hp, excedanceCount]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    by_cases hn : n + 1 + 1 ≤ r
    · have hj : n + 1 ∈ Finset.Icc 1 (r - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (n + 1)]
      · simp only [hn, and_true, ite_true]
        exact factorial_succ_weight (n + 1) _
      · intro j _ hje
        exact ite_eq_right (by omega)
      · exact fun h => (h hj).elim
    · have he : ∀ j ∈ Finset.Icc 1 (r - 1), n + 1 ≠ j := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        omega
      simp only [hn, and_false, Finset.filter_false,
        Finset.sum_empty, smul_zero, zero_mul]
      symm
      exact Finset.sum_eq_zero (fun j hj => ite_eq_right (he j hj))

private theorem derivative_rMinus_q {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.derivative (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q) =
      (PowerSeries.C q * PowerSeries.derivative
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1)) *
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q := by
  classical
  rw [derivative_circular_bounded x r (by omega), mul_add, mul_one, add_mul, Finset.mul_sum,
    Finset.sum_mul]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF, map_add, map_sum,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [factorial_succ_weight, rMinus_weight_succ_q x q r n hr, mul_add, smul_add, add_comm]
  congr 1
  · exact (mul_smul_comm _ _ _).symm
  · rw [Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte]
      rw [factorial_choose_weight n j hjn, mul_smul_comm, mul_assoc]
    · simp only [hjn, ↓reduceIte, mul_zero, smul_zero]

@[expose] public section

/-- **Cycle-counting generating function for cycle lengths at most r.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, let $x, q \in R$ and let $r \ge 2$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (the $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its
number of cycles, fixed points included, and for $j \ge 1$ let
$A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over the permutations $\sigma$ of
$\{1, \dots, j\}$. Then, as formal power series in $u$ over $R$,
$$\sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} =
\exp\Bigl(q\Bigl(u + x \sum_{j=1}^{r-1} A_j(x) \frac{u^{j+1}}{(j+1)!}\Bigr)\Bigr),$$
where the inner sum on the left runs over the permutations $\sigma$ of $\{1, \dots, n\}$ all of
whose cycles have length at most $r$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 15 (`jis-2025-25.5.7-thm-15`). -/
public theorem rMinusAssociatedPermEGF_q_eq_exp {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1)))
        (PowerSeries.exp R) := by
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
    rw [cycleQuotientCount_eq]
    simp
  have hp : IsRMinusAssociatedCyclePerm r 0 (1 : Equiv.Perm (Fin 0)) := by
    simp [IsRMinusAssociatedCyclePerm]
  have hd : PowerSeries.derivative (PowerSeries.C q *
      permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) =
      PowerSeries.C q * PowerSeries.derivative
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  rw [← circularRMinusPermEGF_eq x r (by omega)]
  apply eq_subst_exp_of_derivative
  · have h0 : PowerSeries.constantCoeff (permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [coeff_permExcedanceCycleEGF]
    rw [map_mul, h0, mul_zero]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [coeff_permExcedanceCycleEGF, Finset.filter_singleton, hp, hc, excedanceCount]
  · rw [hd]
    exact derivative_rMinus_q x q r hr

/-- **Exponential generating function of permutations with cycle lengths at most $r$.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r \ge 2$ be a natural number. For a
permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances
(indices $i$ with $\sigma(i) > i$), and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements. Then
$$A^{r-}(x,u) = \exp\left(u + x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\right),$$
where $\exp$ of a series with zero constant term is its substitution into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 11 (`jis-2025-25.5.7-thm-11`). -/
public theorem rMinusAssociatedPermEGF_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 =
      PowerSeries.subst
        (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1))
        (PowerSeries.exp R)
    := by
  simpa only [map_one, one_mul] using rMinusAssociatedPermEGF_q_eq_exp x 1 r hr

end

end MetaMathlibExt
