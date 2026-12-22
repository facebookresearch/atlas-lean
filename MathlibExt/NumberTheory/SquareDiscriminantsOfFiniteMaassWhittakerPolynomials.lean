/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# Discriminants of the polynomials of the Maass raising operator
-/
namespace MaassWhittakerDiscriminants
open Finset Polynomial
private def c (a n i : ℕ) : ℤ :=
  if i ≤ n then
    (-1 : ℤ) ^ (n - i) * n.choose i * ∏ j ∈ range (n - i), ((a + i + j : ℕ) : ℤ)
  else 0

private noncomputable def P (a n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n + 1), monomial i (c a n i)

private lemma cf (a n i : ℕ) : (P a n).coeff i = c a n i := by
  simp only [P, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · simp [c, show ¬i ≤ n by omega]

private lemma mono (a n : ℕ) : (P a n).natDegree = n ∧ (P a n).Monic := by
  have hi : (P a n).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => by simp [cf, c, hj.not_ge])
  have eq : (P a n).coeff n = 1 := by simp [cf, c]
  exact
    ⟨natDegree_eq_of_le_of_coeff_ne_zero hi (eq.trans_ne one_ne_zero),
      monic_of_natDegree_le_of_coeff_eq_one n hi eq⟩

private lemma start (a : ℕ) : P a 0 = 1 := by simp [P, c]

private def prev (a n : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => c a n i

private def ticket (a n i : ℕ) : Prop :=
  c a (n + 1) i = prev a n i - (a + n : ℕ) * c a n i - i * c a n i ∧
    c a (n + 1) (i + 1) * (i + 1 : ℕ) = (n + 1 : ℕ) * c (a + 1) n i ∧
      c a (n + 1) i = c (a + 1) (n + 1) i + (n + 1 : ℕ) * c (a + 1) n i ∧
        c a (n + 2) i =
          prev a (n + 1) i - (a + 2 * (n + 1) : ℕ) * c a (n + 1) i -
            ((n + 1) * (a + n) : ℕ) * c a n i

private instance instMaassCoefficientTest (a n i : ℕ) : Decidable (ticket a n i) := by
  unfold ticket; infer_instance

private lemma short (a : Fin 14) : ∀ n : Fin 12, ∀ i : Fin 15, ticket a.val n.val i.val :=
  by fin_cases a <;> decide +kernel

private lemma allC (a n i : ℕ) (ha : a < 14) (hn : n < 12) : ticket a n i := by
  by_cases h : i < 15
  · exact short ⟨a, ha⟩ ⟨n, hn⟩ ⟨i, h⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    unfold ticket
    simp [prev, c, show ¬k ≤ n by omega, show ¬k ≤ n + 1 by omega,
      show ¬k + 1 ≤ n by omega, show ¬k + 1 ≤ n + 1 by omega,
      show ¬k + 1 ≤ n + 2 by omega, show ¬k + 1 + 1 ≤ n + 1 by omega]

private lemma xc (a n i : ℕ) : (X * P a n).coeff i = prev a n i := by
  cases i with
  | zero => simp [prev]
  | succ i => rw [coeff_X_mul, cf]; rfl

private lemma dx (a n i : ℕ) : (X * (P a n).derivative).coeff i = i * c a n i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, cf, mul_comm]; simp

private lemma raise (a n : ℕ) (ha : a < 14) (hn : n < 12) :
    P a (n + 1) = (X - C ((a + n : ℕ) : ℤ)) * P a n - X * (P a n).derivative := by
  ext i
  simp only [sub_mul, coeff_sub, xc, dx, cf, coeff_C_mul]; exact (allC a n i ha hn).1

private lemma deriv (a n : ℕ) (ha : a < 14) (hn : n < 12) :
    (P a (n + 1)).derivative = C ((n + 1 : ℕ) : ℤ) * P (a + 1) n := by
  ext i
  rw [coeff_derivative, coeff_C_mul, cf, cf]; exact_mod_cast (allC a n i ha hn).2.1

private lemma shift (a n : ℕ) (ha : a < 14) (hn : n < 12) :
    P a (n + 1) = P (a + 1) (n + 1) + P (a + 1) n * C ((n + 1 : ℕ) : ℤ) := by
  ext i
  rw [coeff_add, mul_comm (P (a + 1) n), coeff_C_mul, cf, cf, cf]
  exact (allC a n i ha hn).2.2.1

private lemma three (a n : ℕ) (ha : a < 14) (hn : n < 12) :
    P a (n + 2) =
      C (-(((n + 1) * (a + n) : ℕ) : ℤ)) * P a n +
        P a (n + 1) * (X - C ((a + 2 * (n + 1) : ℕ) : ℤ)) := by
  ext i
  rw [mul_comm (P a (n + 1)), sub_mul, coeff_add, coeff_sub, xc, coeff_C_mul, coeff_C_mul,
    cf, cf, cf]
  linear_combination (allC a n i ha hn).2.2.2

private def res (a : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => (-(((n + 1) * (a + n) : ℕ) : ℤ)) ^ (n + 1) * res a n

private lemma resOK (a n : ℕ) (ha : a < 14) (hn : n < 12) :
    resultant (P a (n + 1)) (P a n) (n + 1) n = res a n := by
  induction n with
  | zero => simp [start, res]
  | succ n ih =>
    let u : ℤ := -(((n + 1) * (a + n) : ℕ) : ℤ)
    rw [three a n ha (by omega),
      resultant_add_mul_left _ _ _ _ _ (by rw [natDegree_X_sub_C]; omega)
        (mono a (n + 1)).1.le,
      resultant_C_mul_left,
      resultant_add_left_deg (P a n) (P a (n + 1)) n (n + 1) 2 (mono a n).1.le]
    have e : (P a (n + 1)).coeff (n + 1) = 1 := by simp [cf, c]
    rw [e, one_pow, mul_one, resultant_comm (P a n) (P a (n + 1)), ih (by omega)]
    change _ = u ^ (n + 1) * res a n
    have h₁ : (-1 : ℤ) ^ ((n + 1) * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    have h₂ : (-1 : ℤ) ^ (n * (n + 1)) = 1 :=
      (by decide +kernel : ∀ j : Fin 12, (-1 : ℤ) ^ (j.val * (j.val + 1)) = 1)
        ⟨n, by omega⟩
    simp only [h₁, h₂, one_mul]; rfl

private def actual (a n : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((n + 1) * n / 2) * ((n + 1 : ℕ) : ℤ) ^ (n + 1) * res (a + 1) n

private lemma actualOK (a n : ℕ) (ha : a < 13) (hn : n < 12) :
    (P a (n + 1)).discr = actual a n := by
  let f := P a (n + 1)
  have pos : 0 < f.degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [(mono a (n + 1)).1]; omega)
  have e := resultant_deriv pos
  change resultant (P a (n + 1)) (P a (n + 1)).derivative _ _ = _ at e
  dsimp only [f] at e
  rw [(mono a (n + 1)).1, Nat.add_sub_cancel, (mono a (n + 1)).2.leadingCoeff, mul_one,
    deriv a n (by omega) hn, resultant_C_mul_right, shift a n (by omega) hn,
    resultant_add_mul_left _ _ _ _ _ (by simp) (mono (a + 1) n).1.le,
    resOK (a + 1) n (by omega) hn] at e
  rw [← shift a n (by omega) hn] at e
  unfold actual; rw [mul_assoc, e, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

private def prodVal (a n : ℕ) : ℕ :=
  ∏ k ∈ range n, (k + 1) ^ (k + 1) * (a + k) ^ k

private lemma sq (a n : ℕ) :
    IsSquare (prodVal a n) ↔ (prodVal a n).sqrt ^ 2 = prodVal a n := by
  constructor
  · rintro ⟨k, h⟩; rw [h, pow_two]; have hh : (k * k).sqrt = k := Nat.sqrt_eq k
    rw [hh]
  · intro h; exact ⟨(prodVal a n).sqrt, by simpa only [pow_two] using h.symm⟩

private def weight (k : Fin 6) : ℕ :=
  2 * (k.val + 1)

private def good (a n : ℕ) : Prop :=
  n = 1 ∨ (a = 2 ∧ (n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 11)) ∨ (a = 8 ∧ n = 2)

private instance instWhittakerSquareCase (a n : ℕ) : Decidable (good a n) := by
  unfold good; infer_instance

private lemma check (k : Fin 6) :
    ∀ j : Fin 12,
      let a := weight k
      let n := j.val + 1
      actual a j.val = (prodVal a n : ℤ) ∧
        0 < prodVal a n ∧ ((prodVal a n).sqrt ^ 2 = prodVal a n ↔ good a n) :=
  by fin_cases k <;> decide +kernel

/-- **Square discriminants among Maass–Whittaker polynomials.**
For even weight $2\le\ell\le12$ start with $p_{\ell,0}=1$ and set
$$p_{\ell,j+1}(t)=(t-\ell-j)p_{\ell,j}(t)-t p'_{\ell,j}(t).$$
These are the monic polynomial factors of the raised archimedean Whittaker
coefficients. For $1\le j\le12$ their discriminants are positive and equal to
$$\prod_{k=1}^{j}k^k(\ell+k-1)^{k-1}.$$
All six weights give a square in degree one. In higher degrees the only squares
occur at weight two in degrees $3,5,7,8,9,11$, and at weight eight in degree two.

The derivative is $j p_{\ell+1,j-1}$, while the difference between the
polynomials at adjacent weights is a multiple of the lower-degree polynomial.
Consequently the discriminant reduces to the resultant of consecutive monic
polynomials. Their three-term recurrence determines that resultant including
its sign. No conclusion about a splitting field or its Galois group is needed.

Source: Kartik Prasanna, [Periods and special values of L-functions](https://swc-math.github.io/aws/2011/2011PrasannaNotesProject.pdf#page=34),
Appendix B, pp. 33–34, Proposition B.3 and Example B.4. The raising operator,
the monic factor and the first two examples are from the lectures. The exact
discriminants and square classification in the stated range are derived here. -/
public theorem square_discriminants_of_finite_maass_whittaker_polynomials :
    ∃ P : ℕ → ℕ → ℤ[X],
      (∀ a, P a 0 = 1) ∧
        (∀ a n, (P a n).natDegree = n ∧ (P a n).Monic) ∧
          (∀ a n : ℕ,
              a < 14 →
                n < 12 →
                  P a (n + 1) =
                    (X - C ((a + n : ℕ) : ℤ)) * P a n - X * (P a n).derivative) ∧
            ∀ k : Fin 6,
              ∀ j : Fin 12,
                let a := 2 * (k.val + 1)
                let n := j.val + 1
                let D := ∏ i ∈ range n, (i + 1) ^ (i + 1) * (a + i) ^ i
                (P a n).discr = (D : ℤ) ∧
                  0 < D ∧
                    (IsSquare D ↔
                      n = 1 ∨
                        (a = 2 ∧ (n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 11)) ∨
                          (a = 8 ∧ n = 2)) := by
  refine ⟨P, start, mono, raise, ?_⟩; intro k j a n D; have h := check k j
  refine
    ⟨(actualOK a j.val (by dsimp [a]; have := k.isLt; omega) j.isLt).trans h.1, h.2.1, ?_⟩
  exact (sq a n).trans h.2.2


end MaassWhittakerDiscriminants
