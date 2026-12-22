/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# The Liouville gcd pairing on a full divisor lattice
-/

namespace LiouvillePairing
open Finset ArithmeticFunction Matrix Polynomial
private abbrev D (n : ℕ) :=
  { d : ℕ // d ∈ n.divisors }

private def w (d : ℕ) : ℤ :=
  liouville d * 2 ^ cardDistinctFactors d

private lemma sumMul {A : Type*} [CommSemiring A] (f : ℕ → A)
    (hf : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b) {n m : ℕ} (h : n.Coprime m) :
    ∑ d ∈ (n * m).divisors, f d = (∑ i ∈ n.divisors, f i) * (∑ j ∈ m.divisors, f j) := by
  rw [h.divisors_mul, sum_map]
  change
    (∑ x ∈ (n.divisors ×ˢ m.divisors).attach, (fun z : ℕ × ℕ => f (z.1 * z.2)) x.val) = _
  rw [sum_attach (n.divisors ×ˢ m.divisors) (fun z : ℕ × ℕ => f (z.1 * z.2)),
    sum_product' _ _ (fun i j => f (i * j)), sum_mul]
  apply sum_congr rfl; intro i hi; rw [mul_sum]; apply sum_congr rfl; intro j hj
  exact
    hf _ _
      ((h.coprime_dvd_left (Nat.mem_divisors.mp hi).1).coprime_dvd_right
        (Nat.mem_divisors.mp hj).1)

private lemma weightSum (n : ℕ) (nz : n ≠ 0) : ∑ d ∈ n.divisors, w d = liouville n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [w, liouville_apply_one]
  | coprime a b ha hb h ia ib =>
    rw [sumMul w
        (by
          intro u v cop; dsimp [w]
          rw [liouville_apply_mul, cardDistinctFactors_mul cop, pow_add]; ring)
        h,
      ia (by omega), ib (by omega), liouville_apply_mul]
  | prime_pow p k hp hk =>
    rw [Nat.sum_divisors_prime_pow hp]; clear nz hk
    induction k with
    | zero => simp [w, liouville_apply_one]
    | succ j ih =>
      rw [sum_range_succ, ih, w, cardDistinctFactors_apply_prime_pow hp (by omega),
        liouville_apply (pow_ne_zero _ hp.ne_zero),
        liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
        cardFactors_apply_prime_pow hp, pow_succ (-1 : ℤ)]
      ring

private def incidence (n : ℕ) : Matrix (D n) (D n) ℤ := fun d e =>
  if e.val ∣ d.val then 1 else 0

private def gcdMatrix (n : ℕ) : Matrix (D n) (D n) ℤ := fun d e =>
  liouville (d.val.gcd e.val)

private lemma incDet (n : ℕ) : (incidence n).det = 1 := by
  rw [det_of_isLowerTriangular]; swap
  · intro i j h; apply ite_eq_right; intro dv
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors i.prop) dv)) h
  simp [incidence]

private lemma congruence (n : ℕ) :
    (incidence n) * diagonal (fun d : D n => w d.val) * (incidence n).transpose =
      gcdMatrix n := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, incidence, gcdMatrix, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [← weightSum _ (Nat.gcd_ne_zero_left ((Nat.pos_of_mem_divisors i.prop).ne'))]
  let g := i.val.gcd j.val
  have eq (d : D n) :
    (if d.val ∣ j.val then if d.val ∣ i.val then w d.val else 0 else 0) =
      (if d.val ∣ g then w d.val else 0) :=
    by simp [g, Nat.dvd_gcd_iff]; split_ifs <;> tauto
  change
    (∑ d : D n, if d.val ∣ j.val then if d.val ∣ i.val then w d.val else 0 else 0) = _
  simp_rw [eq]; change (∑ d ∈ n.divisors.attach, if d.val ∣ g then w d.val else 0) = _
  rw [Finset.sum_attach n.divisors (fun d => if d ∣ g then w d else 0), ←
    Finset.sum_filter]
  congr 1; ext a; simp only [mem_filter, Nat.mem_divisors]
  have gd : g ∣ n := (Nat.gcd_dvd_left ..).trans (Nat.mem_divisors.mp i.prop).1
  have gn : g ≠ 0 := Nat.gcd_ne_zero_left ((Nat.pos_of_mem_divisors i.prop).ne')
  have nn : n ≠ 0 := (Nat.mem_divisors.mp i.prop).2
  exact ⟨fun h => ⟨h.2, gn⟩, fun h => ⟨⟨h.1.trans gd, nn⟩, h.1⟩⟩

private lemma multPol (n : ℕ) (nz : n ≠ 0) :
    (∑ d ∈ n.divisors, (X : ℕ[X]) ^ cardDistinctFactors d) =
      ∏ p ∈ n.primeFactors, (1 + C (n.factorization p) * X) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp
  | prime_pow p k hp hk =>
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
    simp only [cardDistinctFactors_apply_prime_pow hp (Nat.succ_ne_zero _), pow_one,
      cardDistinctFactors_one, pow_zero, sum_const, card_range]
    rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton, hp.factorization_pow]
    simp [nsmul_eq_mul, add_comm]
  | coprime a b ha hb h ia
    ib =>
    rw [sumMul (fun d => (X : ℕ[X]) ^ cardDistinctFactors d)
        (fun u v cop => by rw [cardDistinctFactors_mul cop, pow_add]) h,
      ia (by omega), ib (by omega), h.primeFactors_mul,
      prod_union h.disjoint_primeFactors]
    congr 1
    · apply prod_congr rfl; intro p hp
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun dv =>
            (Finset.disjoint_left.mp h.disjoint_primeFactors hp
              (Nat.mem_primeFactors.mpr
                ⟨Nat.prime_of_mem_primeFactors hp, dv, by omega⟩))),
        add_zero]
    · apply prod_congr rfl; intro p hp
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun dv =>
            (Finset.disjoint_right.mp h.disjoint_primeFactors hp
              (Nat.mem_primeFactors.mpr
                ⟨Nat.prime_of_mem_primeFactors hp, dv, by omega⟩))),
        zero_add]

private lemma signedSum (n : ℕ) (nz : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp [liouville_apply_one]
  | prime_pow p k hp
    _ =>
    have hsq : IsSquare (p ^ k) ↔ Even k :=
      ⟨fun h => by
        simpa [hp.factorization_pow] using Nat.isSquare_iff_even_factorization.mp h p hp,
        fun h => h.isSquare_pow p⟩
    rw [Nat.sum_divisors_prime_pow hp]; simp only [hsq]
    simp_rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
    by_cases h : Even k <;> simp [Nat.even_add_one, h]
  | coprime a b ha hb h ia
    ib =>
    have sq : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
      constructor
      · rintro ⟨r, hr⟩
        have fac {u v : ℕ} (cop : u.Coprime v) (e : u * v = r * r) : IsSquare u := by
          obtain ⟨s, hs⟩ :=
            exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop)
              (by simpa [sq] using e : u * v = r ^ 2)
          exact ⟨s, by simpa [sq] using hs⟩
        exact ⟨fac h hr, fac h.symm ((mul_comm ..).trans hr)⟩
      · exact fun ⟨u, v⟩ => u.mul v
    rw [sumMul liouville (fun a b _ => liouville_apply_mul a b) h, ia (by omega),
      ib (by omega)]
    simp only [sq]; split_ifs <;> simp_all

private lemma signChoice (n : ℕ) (h : n ≠ 0) : liouville n = 1 ∨ liouville n = -1 := by
  rw [liouville_apply h]; rcases Nat.even_or_odd (cardFactors n) with e | e
  · exact Or.inl e.neg_one_pow
  · exact Or.inr e.neg_one_pow

private lemma inertia (n : ℕ) (nz : n ≠ 0) :
    2 * ((n.divisors.filter (fun d => 0 < w d)).card : ℤ) =
        n.divisors.card + (if IsSquare n then 1 else 0) ∧
      2 * ((n.divisors.filter (fun d => w d < 0)).card : ℤ) =
        n.divisors.card - (if IsSquare n then 1 else 0) := by
  have pm (d : ℕ) (hd : d ∈ n.divisors) :
    (if 0 < w d then (1 : ℤ) else 0) - (if w d < 0 then 1 else 0) = liouville d ∧
      (if 0 < w d then (1 : ℤ) else 0) + (if w d < 0 then 1 else 0) = 1 := by
    rcases signChoice d (Nat.pos_of_mem_divisors hd).ne' with e | e <;>
      simp [w, e, pow_pos (by decide : 0 < (2 : ℤ))]
  have a := Finset.sum_congr rfl (fun d hd => (pm d hd).1)
  have b := Finset.sum_congr rfl (fun d hd => (pm d hd).2)
  simp only [sum_sub_distrib, sum_add_distrib, sum_boole, sum_const, nsmul_one,
    signedSum n nz] at a b
  exact ⟨by linarith, by linarith⟩

private lemma magnitude (n : ℕ) (nz : n ≠ 0) : (w n).natAbs = 2 ^ cardDistinctFactors n :=
  by rcases signChoice n nz with e | e <;> simp [w, e, Int.natAbs_pow]

private lemma spectrum (n j : ℕ) (nz : n ≠ 0) :
    ((∏ p ∈ n.primeFactors, (1 + Polynomial.C (n.factorization p) * X : ℕ[X])).coeff j) =
      (n.divisors.filter (fun d => (w d).natAbs = 2 ^ j)).card := by
  rw [← multPol n nz, Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole]; apply congrArg Finset.card
  apply filter_congr; intro d hd; rw [magnitude d (Nat.pos_of_mem_divisors hd).ne']
  exact
    ⟨fun e => by rw [e], fun e => (Nat.pow_right_injective (by decide : 2 ≤ 2) e).symm⟩

private lemma smith (n : ℕ) :
    ∃ U V : Matrix (D n) (D n) ℤ,
      IsUnit U ∧
        IsUnit V ∧
          U * gcdMatrix n * V = diagonal (fun i => (2 : ℤ) ^ cardDistinctFactors i.val) := by
  classical
  let Z := incidence n
  let S : Matrix (D n) (D n) ℤ := diagonal (fun i => liouville i.val)
  have u : IsUnit Z :=
    (Matrix.isUnit_iff_isUnit_det Z).mpr
      (by rw [show Z.det = 1 from incDet n]; exact isUnit_one)
  have ut : IsUnit Z.transpose :=
    (Matrix.isUnit_iff_isUnit_det Z.transpose).mpr
      (by rw [det_transpose, show Z.det = 1 from incDet n]; exact isUnit_one)
  have ss : S * S = 1 := by
    change diagonal _ * diagonal _ = _; rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases e : i = j
    · subst j
      rcases signChoice i.val (Nat.pos_of_mem_divisors i.prop).ne' with v | v <;> simp [v]
    · simp [e]
  have su : IsUnit S := ⟨⟨S, S, ss, ss⟩, rfl⟩
  refine ⟨S * ↑u.unit⁻¹, ↑ut.unit⁻¹, su.mul u.unit⁻¹.isUnit, ut.unit⁻¹.isUnit, ?_⟩
  rw [← congruence]
  change
    S * (↑u.unit⁻¹ : Matrix (D n) (D n) ℤ) * (Z * diagonal _ * Z.transpose) *
        (↑ut.unit⁻¹ : Matrix (D n) (D n) ℤ) =
      _
  simp only [Matrix.mul_assoc,
    show Z.transpose * (↑ut.unit⁻¹ : Matrix (D n) (D n) ℤ) = 1 from ut.unit.val_inv,
    mul_one]
  rw [← Matrix.mul_assoc (↑u.unit⁻¹ : Matrix (D n) (D n) ℤ),
    show (↑u.unit⁻¹ : Matrix (D n) (D n) ℤ) * Z = 1 from u.unit.inv_val, one_mul]
  rw [show S = diagonal (fun i : D n => liouville i.val) from rfl, diagonal_mul_diagonal]
  congr 1; funext i
  rcases signChoice i.val (Nat.pos_of_mem_divisors i.prop).ne' with v | v <;> simp [w, v]

private lemma determinant (n : ℕ) : (gcdMatrix n).det = ∏ d ∈ n.divisors, w d := by
  rw [← congruence, det_mul, det_mul, det_transpose, incDet, one_mul, mul_one,
    det_diagonal]
  exact Finset.prod_attach _ _

/-- **The Liouville gcd pairing on the divisors of an integer.**
Index a symmetric integer matrix by the positive divisors of a positive
integer $n$. Its entry at $d,e$ is the Liouville function of their greatest
common divisor. The divisibility incidence matrix has determinant one and
carries the diagonal with entries $\lambda(c)2^{\omega(c)}$ to this form
by integral congruence. Here $\omega$ counts distinct prime factors.

After the signs are removed and the entries sorted, the multiplicity of
$2^j$ is the coefficient of $T^j$ in the product of $1+eT$ over the exact
prime powers $p^e$ in $n$. There is no zero entry. The two real inertia
counts are half the number of divisors, respectively plus and minus half
the indicator that $n$ is a square. For 360 the positive Smith entries
$1,2,4,8$ have multiplicities $1,6,11,6$, the inertia is $(12,12)$ and the
determinant is positive $2^{46}$.

Source: Abhinav Kumar, MIT 18.781, [problem set 6](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/a65f640e111c526f4d88454a5506419b_MIT18_781S12_pset6.pdf#page=1),
problem 5, p. 1, poses complete multiplicativity and square detection by a
divisor sum. The integral form and its invariants are derived here. -/
public theorem liouville_gcd_pairing_on_the_divisors_of_an_integer :
    (∀ n : ℕ,
        n ≠ 0 →
          let D := { d : ℕ // d ∈ n.divisors }
          let A : Matrix D D ℤ := fun i j => liouville (i.val.gcd j.val)
          let Z : Matrix D D ℤ := fun i j => if j.val ∣ i.val then 1 else 0
          let v (d : ℕ) : ℤ := liouville d * 2 ^ cardDistinctFactors d
          Z.det = 1 ∧
            Z * diagonal (fun i => v i.val) * Z.transpose = A ∧
              (∃ U V : Matrix D D ℤ,
                  IsUnit U ∧
                    IsUnit V ∧
                      U * A * V =
                        diagonal (fun i => (2 : ℤ) ^ cardDistinctFactors i.val)) ∧
                (∀ j : ℕ,
                    ((∏ p ∈ n.primeFactors,
                            (1 + Polynomial.C (n.factorization p) * X : ℕ[X])).coeff
                        j) =
                      (n.divisors.filter (fun d => (v d).natAbs = 2 ^ j)).card) ∧
                  (∀ d ∈ n.divisors, v d ≠ 0) ∧
                    2 * ((n.divisors.filter (fun d => 0 < v d)).card : ℤ) =
                        n.divisors.card + (if IsSquare n then 1 else 0) ∧
                      2 * ((n.divisors.filter (fun d => v d < 0)).card : ℤ) =
                        n.divisors.card - (if IsSquare n then 1 else 0)) ∧
      (let A :
        Matrix { d : ℕ // d ∈ (360 : ℕ).divisors } { d : ℕ // d ∈ (360 : ℕ).divisors }
          ℤ :=
        fun i j => liouville (i.val.gcd j.val)
      A.det = 2 ^ 46 ∧
        (∀ i : Fin 4,
            ((360 : ℕ).divisors.filter
                  (fun d =>
                    (liouville d * 2 ^ cardDistinctFactors d).natAbs = 2 ^ i.val)).card =
              (![1, 6, 11, 6] : Fin 4 → ℕ) i) ∧
          ((360 : ℕ).divisors.filter
                  (fun d => 0 < liouville d * (2 : ℤ) ^ cardDistinctFactors d)).card =
              12 ∧
            ((360 : ℕ).divisors.filter
                  (fun d => liouville d * (2 : ℤ) ^ cardDistinctFactors d < 0)).card =
              12) := by
  constructor
  · intro n hn _ A Z v
    refine ⟨incDet n, congruence n, smith n, fun j => spectrum n j hn, ?_, inertia n hn⟩
    intro d hd
    exact
      mul_ne_zero (liouville_ne_zero (Nat.pos_of_mem_divisors hd).ne')
        (pow_ne_zero _ (by decide))
  · intro A; refine ⟨(determinant 360).trans ?_, ?_, ?_, ?_⟩ <;> decide +kernel


end LiouvillePairing
