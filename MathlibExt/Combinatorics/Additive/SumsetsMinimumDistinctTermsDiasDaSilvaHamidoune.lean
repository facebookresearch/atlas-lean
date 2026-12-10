/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The Dias da Silva–Hamidoune theorem

For a prime `p`, a nonempty `A ⊆ ZMod p` and `1 ≤ h ≤ |A|`, the set of sums of `h` distinct
elements of `A` has at least `min(p, h|A| - h² + 1)` elements.

## Proof

This is the polynomial method of Alon, Nathanson and Ruzsa, as presented in N. Alon,
"Combinatorial Nullstellensatz", Combin. Probab. Comput. 8 (1999): Theorem 4.1 applied to
`h(x) = ∏_{i < j} (x_j - x_i)`, with the coefficient formula of Lemma 4.4. The paper deduces
the theorem (its Theorem 4.6) through sets of distinct sizes (its Theorem 4.5); here all `h`
sets are `A` and the exponents are chosen instead.

Put `k = |A|` and `m = min(p - 1, hk - h²)`. If the restricted sumset had at most `m` elements,
put it inside a set `E` of exactly `m` elements. The polynomial
`Q = ∏_{i < j} (x_j - x_i) · ∏_{e ∈ E} (x_0 + ⋯ + x_{h-1} - e)` vanishes on `A^h`. Choose distinct
exponents `c_i < k` with `∑ c_i = m + h(h-1)/2 = deg Q`. The coefficient of `∏ x_i^{c_i}` in `Q`
is that of `(x_0 + ⋯ + x_{h-1})^m ∏_{i < j} (x_j - x_i)`, which equals
`m! / ∏ c_i! · ∏_{i < j} (c_j - c_i)` (Lemma 4.4). This is nonzero modulo `p` because `m < p` and
the `c_i` are distinct and less than `p`, contradicting Mathlib's Combinatorial Nullstellensatz
`MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero`.

The paper cites Lemma 4.4 without proof; it is derived here. Multiplying by `∏ c_i!` turns the
coefficient of `(x_0 + ⋯ + x_{h-1})^m x^a` into `m! ∏_i c_i (c_i - 1) ⋯ (c_i - a_i + 1)`, so the
coefficient becomes `m!` times the determinant of the falling factorials of the `c_i`, which is
their Vandermonde determinant (Mathlib's `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`).

## Main statements

* `MetaMathlibExt.dias_da_silva_hamidoune`

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 2 (Dias da Silva–Hamidoune theorem).
* Noga Alon, "Combinatorial Nullstellensatz", *Combin. Probab. Comput.* 8 (1999) 7–29,
  Theorem 4.1, Lemma 4.4 and Theorem 4.6.
-/

open Finset MvPolynomial

namespace MathlibExt.Combinatorics.Additive.DiasDaSilvaHamidoune

variable {R : Type*} [CommRing R]

/-- If $|a| + m = |c|$, then $(\prod_i c_i!)$ times the coefficient of $x^c$ in
$(x_0 + \dots + x_{n-1})^m \cdot r x^a$ is
$r \, m! \prod_i c_i (c_i - 1) \cdots (c_i - a_i + 1)$. -/
private theorem prod_factorial_mul_coeff {n : ℕ} (c a : Fin n →₀ ℕ) (r : R)
    (m : ℕ) (hdeg : a.degree + m = c.degree) :
    (∏ i, ((c i).factorial : R)) *
        ((∑ i, X i : MvPolynomial (Fin n) R) ^ m * monomial a r).coeff c =
      r * ((m.factorial : R) * ∏ i, ((c i).descFactorial (a i) : R)) := by
  rw [coeff_mul_monomial']
  split_ifs with hac
  · have hsub : (c - a).degree = m := by
      have : (c - a + a).degree = c.degree := by rw [tsub_add_cancel_of_le hac]
      rw [map_add] at this
      omega
    rw [coeff_sum_X_pow_of_fintype, ite_eq_left (by rw [← hsub]; rfl),
      ← Finsupp.multinomial_of_support_subset (subset_univ _)]
    have hspec := Nat.multinomial_spec (univ : Finset (Fin n)) (⇑(c - a))
    rw [← Finsupp.degree_eq_sum, hsub] at hspec
    have hfac : ∀ i, (c i).factorial = ((c - a) i).factorial * (c i).descFactorial (a i) :=
      fun i => by rw [Finsupp.tsub_apply, Nat.factorial_mul_descFactorial (hac i)]
    have key : (∏ i, (c i).factorial) * Nat.multinomial univ (c - a) =
        m.factorial * ∏ i, (c i).descFactorial (a i) := by
      rw [prod_congr rfl fun i _ => hfac i, prod_mul_distrib, mul_right_comm, hspec]
    have := congrArg (Nat.cast : ℕ → R) key
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [← mul_assoc, this, mul_comm]
  · obtain ⟨i, hi⟩ : ∃ i, c i < a i := by
      simpa [Finsupp.le_def, not_forall, not_le] using hac
    rw [mul_zero, prod_eq_zero (mem_univ i) (by simp [Nat.descFactorial_eq_zero_iff_lt.2 hi]),
      mul_zero, mul_zero]

/-- The exponent vector $j \mapsto \sigma^{-1}(j)$ of the term of the Vandermonde determinant given
by the permutation $\sigma$. -/
private noncomputable def permExp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => ((σ.symm j : Fin n) : ℕ)

private theorem degree_permExp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permExp σ).degree = n * (n - 1) / 2 := by
  rw [Finsupp.degree_eq_sum]
  simp only [permExp, Finsupp.coe_equivFunOnFinite_symm]
  rw [Equiv.sum_comp σ.symm (fun i : Fin n => (i : ℕ)), Fin.sum_univ_eq_sum_range (fun i => i) n,
    sum_range_id]

/-- The Vandermonde product $\prod_{i < j} (x_j - x_i)$ expanded as a signed sum of monomials. -/
private theorem vandermonde_eq_sum {n : ℕ} :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin n) R) =
      ∑ σ : Equiv.Perm (Fin n), monomial (permExp σ) ((Equiv.Perm.sign σ : ℤ) : R) := by
  rw [← Matrix.det_vandermonde, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial (Fin n) R),
    monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [← Equiv.prod_comp σ (fun x => (X x : MvPolynomial (Fin n) R) ^ permExp σ x)]
  simp [permExp, Matrix.vandermonde_apply]

/-- **Coefficient lemma of Alon–Nathanson–Ruzsa.** If $c_0 + \dots + c_{n-1} = m + \binom{n}{2}$,
then $(\prod_i c_i!)$ times the coefficient of $\prod_i x_i^{c_i}$ in
$(x_0 + \dots + x_{n-1})^m \prod_{i < j} (x_j - x_i)$ is $m! \prod_{i < j} (c_j - c_i)$. -/
private theorem prod_factorial_mul_coeff_vandermonde [IsDomain R] {n : ℕ} (c : Fin n →₀ ℕ) (m : ℕ)
    (hdeg : n * (n - 1) / 2 + m = c.degree) :
    (∏ i, ((c i).factorial : R)) *
      ((∑ i, X i : MvPolynomial (Fin n) R) ^ m * ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)).coeff c =
      (m.factorial : R) * ∏ i : Fin n, ∏ j ∈ Ioi i, ((c j : R) - c i) := by
  rw [vandermonde_eq_sum, mul_sum, coeff_sum, mul_sum]
  rw [sum_congr rfl fun σ _ =>
    prod_factorial_mul_coeff c (permExp σ) _ m (by rw [degree_permExp]; exact hdeg)]
  have hdet := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => (c i : R))
    (fun j => descPochhammer R j) (fun i => descPochhammer_natDegree R i)
    (fun i => monic_descPochhammer R i)
  rw [Matrix.det_vandermonde] at hdet
  rw [hdet, Matrix.det_apply, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, mul_left_comm]
  congr 2
  simp only [Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
  rw [← Equiv.prod_comp σ]
  simp [permExp]

/-- For $1 \le h \le k$ and $m \le hk - h^2$ there are $h$ distinct natural numbers below $k$
with sum $\binom{h}{2} + m$. -/
private theorem exists_exponents {h k m : ℕ} (hh : 1 ≤ h) (hhk : h ≤ k) (hm : m ≤ h * k - h ^ 2) :
    ∃ c : Fin h → ℕ, Function.Injective c ∧ (∀ i, c i < k) ∧
      ∑ i, c i = h * (h - 1) / 2 + m := by
  set q := m / h with hq
  set r := m % h with hr
  have hqr : h * q + r = m := Nat.div_add_mod m h
  have hrh : r < h := Nat.mod_lt m (by omega)
  have hkh : h * k - h ^ 2 = h * (k - h) := by rw [Nat.mul_sub, sq]
  have hq0 : q ≤ k - h := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < h)
  have hq1 : r ≠ 0 → q < k - h := fun hr0 =>
    Nat.lt_of_mul_lt_mul_left (a := h) (by omega)
  refine ⟨fun i => i + q + if h - r ≤ (i : ℕ) then 1 else 0, ?_, ?_, ?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    ext
    simp only at hij
    split_ifs at hij <;> omega
  · intro i
    have hi := i.isLt
    simp only
    split_ifs with h1
    · have := hq1 (by omega)
      omega
    · omega
  · rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun i => i) h, sum_range_id,
      Fin.sum_univ_eq_sum_range (fun i => if h - r ≤ i then 1 else 0) h, sum_boole]
    have : (range h).filter (fun i => h - r ≤ i) = Ico (h - r) h := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
    push_cast
    omega

/-- If $S$ has total degree at most $1$, then $\prod_{e \in E} (S - e) = S^{|E|} + D$ with
$D = 0$ or $D$ of total degree less than $|E|$. -/
private theorem exists_prod_sub_C_eq {σ : Type*} (S : MvPolynomial σ R) (hS : S.totalDegree ≤ 1)
    (E : Finset R) :
    ∃ D : MvPolynomial σ R, ∏ e ∈ E, (S - C e) = S ^ E.card + D ∧
      (D = 0 ∨ D.totalDegree < E.card) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | insert a E ha ih =>
    obtain ⟨D, hD, hDdeg⟩ := ih
    refine ⟨S * D - C a * (S ^ E.card + D), ?_, Or.inr ?_⟩
    · rw [prod_insert ha, hD, card_insert_of_notMem ha, pow_succ]
      ring
    · have h1 : (S * D).totalDegree ≤ E.card := by
        rcases hDdeg with rfl | hlt
        · simp
        · exact (totalDegree_mul _ _).trans (by omega)
      have h2 : (C a * (S ^ E.card + D)).totalDegree ≤ E.card := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_pow _ _).trans ?_) ?_)
        · calc E.card * S.totalDegree ≤ E.card * 1 := Nat.mul_le_mul_left _ hS
            _ = E.card := mul_one _
        · rcases hDdeg with rfl | hlt
          · simp
          · omega
      rw [card_insert_of_notMem ha]
      exact Nat.lt_succ_of_le ((totalDegree_sub _ _).trans (max_le h1 h2))

end MathlibExt.Combinatorics.Additive.DiasDaSilvaHamidoune

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Additive.DiasDaSilvaHamidoune

/-- **Dias da Silva–Hamidoune theorem.** Let $p$ be a prime, $A$ a nonempty subset of
$\mathbb{Z}/p\mathbb{Z}$ with $|A| = k$, and $h$ a natural number with $1 \le h \le k$. Then the
restricted sumset $h^{\wedge}A$ of sums of $h$ distinct elements of $A$ satisfies
$|h^{\wedge}A| \ge \min(p,\ hk - h^2 + 1)$. The hypothesis that $A$ is nonempty, stated in the
source, already follows from $1 \le h \le k$.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 2 (Dias da Silva–Hamidoune theorem) (`integers-2025-A12-thm-2`). -/
public theorem dias_da_silva_hamidoune {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p))
    (hA : A.Nonempty) (h : ℕ) (hh : 1 ≤ h) (hhk : h ≤ A.card) :
    min p (h * A.card - h ^ 2 + 1) ≤ (restrictedSumset h A).card := by
  have hfact : Fact p.Prime := ⟨hp⟩
  set k := A.card with hk
  have hkp : k ≤ p := by simpa [ZMod.card] using A.card_le_univ
  have hsq : h ^ 2 ≤ h * k := by rw [sq]; exact Nat.mul_le_mul_left h hhk
  have hp1 : 0 < p := (Finset.card_pos.mpr hA).trans_le hkp
  set m := min (p - 1) (h * k - h ^ 2) with hm
  have hmin : min p (h * k - h ^ 2 + 1) = m + 1 := by omega
  rw [hmin, Nat.add_one_le_iff]
  by_contra hlt
  push Not at hlt
  obtain ⟨E, hSE, hE⟩ := exists_superset_card_eq hlt (by rw [ZMod.card]; omega)
  obtain ⟨c, hcinj, hck, hcsum⟩ := exists_exponents hh hhk (min_le_right (p - 1) _)
  set t : Fin h →₀ ℕ := Finsupp.equivFunOnFinite.symm c with ht
  set V : MvPolynomial (Fin h) (ZMod p) := ∏ i : Fin h, ∏ j ∈ Ioi i, (X j - X i) with hV
  set S : MvPolynomial (Fin h) (ZMod p) := ∑ i, X i with hS
  set Q := V * ∏ e ∈ E, (S - C e) with hQ
  have htdeg : t.degree = h * (h - 1) / 2 + m := by
    rw [Finsupp.degree_eq_sum, ← hcsum]
    rfl
  have hVdeg : V.totalDegree ≤ h * (h - 1) / 2 := by
    rw [hV, vandermonde_eq_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [← degree_permExp σ]
    rfl
  have hSdeg : S.totalDegree ≤ 1 := by
    rw [hS]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    rw [totalDegree_X]
  obtain ⟨D, hD, hDdeg⟩ := exists_prod_sub_C_eq S hSdeg E
  have hcoeffQ : Q.coeff t = (S ^ m * V).coeff t := by
    rw [hQ, hD, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hE, mul_comm V, add_eq_left]
    rcases hDdeg with rfl | hlt
    · simp
    · apply coeff_eq_zero_of_totalDegree_lt
      have : t.degree = ∑ i ∈ t.support, t i := rfl
      rw [← this, htdeg]
      exact (totalDegree_mul _ _).trans_lt (by omega)
  have hne : Q.coeff t ≠ 0 := by
    rw [hcoeffQ]
    intro h0
    have key := prod_factorial_mul_coeff_vandermonde (R := ZMod p) t m (by rw [htdeg])
    rw [← hS, ← hV, h0, mul_zero] at key
    revert key
    refine (mul_ne_zero ?_ (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => ?_)).symm
    · rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hp]
      omega
    · change (c j : ZMod p) - c i ≠ 0
      rw [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((hck j).trans_le hkp),
        Nat.mod_eq_of_lt ((hck i).trans_le hkp)]
      exact fun hji => (mem_Ioi.1 hj).ne' (hcinj hji)
  have htot : Q.totalDegree = t.degree := by
    refine le_antisymm ?_ ?_
    · rw [htdeg, hQ, hD]
      refine (totalDegree_mul _ _).trans (add_le_add hVdeg ?_)
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_pow _ _).trans ?_) ?_)
      · calc E.card * S.totalDegree ≤ E.card * 1 := Nat.mul_le_mul_left _ hSdeg
          _ = m := by rw [mul_one, hE]
      · rcases hDdeg with rfl | hlt
        · simp
        · omega
    · exact le_totalDegree (mem_support_iff.2 hne)
  obtain ⟨x, hx, hQx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero Q t hne htot
    (fun _ => A) (fun i => by simpa [t] using hck i)
  apply hQx
  by_cases hinj : Function.Injective x
  · have hmem : ∑ i, x i ∈ restrictedSumset h A := by
      unfold restrictedSumset
      refine mem_image.2 ⟨univ.image x, mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
      · intro a ha
        obtain ⟨i, -, rfl⟩ := mem_image.1 ha
        exact hx i
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      · exact sum_image hinj.injOn
    rw [hQ, map_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [map_prod]
    exact prod_eq_zero (hSE hmem) (by simp [hS])
  · obtain ⟨i, j, hxij, hij⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      simpa [Function.Injective, not_forall] using hinj
    rw [hQ, map_mul]
    refine mul_eq_zero_of_left ?_ _
    have : eval x V = (Matrix.vandermonde x).det := by
      simp [hV, Matrix.det_vandermonde]
    rw [this, Matrix.det_vandermonde_eq_zero_iff]
    exact ⟨i, j, hxij, hij⟩

end MetaMathlibExt
