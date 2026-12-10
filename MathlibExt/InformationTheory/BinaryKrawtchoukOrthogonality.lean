/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryKrawtchouk
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the binary Krawtchouk polynomials

The binary Krawtchouk polynomials `binaryKrawtchouk n k` of
`MathlibExt.InformationTheory.BinaryKrawtchouk` are orthogonal for the binomial weights on
`{0, 1, …, n}`, obey a symmetry relation between their index and their argument, and satisfy a
three-term recurrence.

## Main results

* `sum_choose_mul_eval_binaryKrawtchouk_mul`:
  `∑ i ∈ range (n + 1), C(n, i) K_k(i) K_l(i)` is `2 ^ n * C(n, k)` for `k = l` and `0` otherwise;
* `choose_mul_eval_binaryKrawtchouk_comm`: `C(n, i) K_k(i) = C(n, k) K_i(k)`;
* `binaryKrawtchouk_recurrence`, for `1 ≤ k`:
  `(k + 1) K_{k+1} = (n - 2 X) K_k - (n - k + 1) K_{k-1}`, an identity of polynomials;
* `binaryKrawtchouk_zero`, `binaryKrawtchouk_one`: `K_0 = 1` and `K_1 = n - 2 X`, which together
  are the recurrence at `k = 0` read with `K_{-1} = 0`.

## Implementation notes

The first two results come from the character sum `eval_binaryKrawtchouk_eq_sum`: `K_k(|S|)` is
the sum of `(-1) ^ |T ∩ S|` over the `k`-element subsets `T` of `Fin n`. Orthogonality is then
the vanishing of `∑ S ⊆ Fin n, (-1) ^ |T ∩ S| (-1) ^ |T' ∩ S|` for `T ≠ T'`, which
`Finset.prod_add` turns into a product over the coordinates; the symmetry relation is the
exchange of the two sums. Both hold for every `k`, `l` and `i`, the binomial coefficients above
`n` being zero.

The recurrence comes from the definition, a convolution `K_k = ∑_{j + m = k} L_j R_m` of
`L_j = (-1) ^ j (X)_j / j!` and `R_m = (n - X)_m / m!`, where `(·)_j` is the falling factorial.
Each factor satisfies a one-step relation, `(j + 1) L_{j+1} = (j - X) L_j` and
`(m + 1) R_{m+1} = (n - m - X) R_m`. Weighting the convolution by `j` and by `m` gives two sums
whose total is `k K_k`; the relations turn each into a combination of the two sums at `k - 1`
and of `K_{k-1}`, and eliminating them leaves the recurrence, with no generating function.

## References

* R. Koekoek and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials
  and its q-analogue*, arXiv:math/9602214 (1996), Section 1.10: the definition (1.10.1), the
  orthogonality relation (1.10.2), the recurrence (1.10.3), the generating function (1.10.5)
  and, in the Remarks, its form for `x = 0, 1, …, N` and the self-duality.
* *NIST Digital Library of Mathematical Functions*, Sections 18.21 and 18.22: the self-duality
  (18.21.2) and the recurrence (18.22.2) with the coefficients of Table 18.22.1.

Both state the relations for the normalized Krawtchouk polynomials `K_k(x; p, N)`. At `p = 1/2`
the generating function shows that `binaryKrawtchouk n k` is `C(n, k) K_k(x; 1/2, n)` for
`k ≤ n`. The blueprint page also cites F. J. MacWilliams and N. J. A. Sloane, *The Theory of
Error-Correcting Codes*, North-Holland (1977), and V. I. Levenshtein, *Krawtchouk polynomials
and universal bounds for codes and designs in Hamming spaces*, IEEE Transactions on Information
Theory 41 (1995), 1303–1321; neither was read for this module.
-/

@[expose] public section

open Finset Polynomial
open scoped BigOperators

namespace MathlibExt.InformationTheory

/-! ### Orthogonality and symmetry -/

-- The signs of a subset: `∏ i ∈ S, (if i ∈ T then -1 else 1) = (-1) ^ |T ∩ S|`.
private theorem prod_ite_neg_one {n : ℕ} (T S : Finset (Fin n)) :
    ∏ i ∈ S, (if i ∈ T then (-1 : ℚ) else 1) = (-1) ^ (T ∩ S).card := by
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, inter_comm]

-- Character orthogonality on the cube: the signs of two subsets agree on every subset exactly
-- when the subsets are equal, and otherwise cancel over the subsets.
private theorem sum_powerset_sign_mul_sign {n : ℕ} (T T' : Finset (Fin n)) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℚ) ^ (T ∩ S).card * (-1) ^ (T' ∩ S).card =
      if T = T' then 2 ^ n else 0 := by
  classical
  set f : Fin n → ℚ := fun i => (if i ∈ T then (-1 : ℚ) else 1) * (if i ∈ T' then -1 else 1)
    with hf
  have hprod : ∏ i ∈ (univ : Finset (Fin n)), (f i + 1) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℚ) ^ (T ∩ S).card * (-1) ^ (T' ∩ S).card := by
    rw [prod_add f (fun _ => 1) univ]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const_one, mul_one, hf, prod_mul_distrib, prod_ite_neg_one, prod_ite_neg_one]
  rw [← hprod]
  by_cases hTT : T = T'
  · subst hTT
    have hone : ∀ i ∈ (univ : Finset (Fin n)), f i + 1 = 2 := fun i _ => by
      by_cases hi : i ∈ T <;> norm_num [hf, hi]
    rw [prod_congr rfl hone, prod_const, card_univ, Fintype.card_fin, ite_eq_left rfl]
  · obtain ⟨i, hi⟩ : ∃ i, (i ∈ T) ≠ (i ∈ T') := by
      by_contra h
      exact hTT (ext fun i => by
        simpa using not_ne_iff.1 fun hne => h ⟨i, hne⟩)
    have hzero : f i + 1 = 0 := by
      by_cases hiT : i ∈ T <;> by_cases hiT' : i ∈ T' <;> simp_all
    rw [prod_eq_zero (mem_univ i) hzero, ite_eq_right hTT]

/-- **Orthogonality of the binary Krawtchouk polynomials.** For all naturals `n`, `k` and `l`,

  `∑ i ∈ range (n + 1), C(n, i) * K_k(i) * K_l(i)`

is `2 ^ n * C(n, k)` when `k = l` and `0` otherwise, where `K_k = binaryKrawtchouk n k` and
`C(n, i)` is the binomial coefficient.

Source: R. Koekoek and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials
and its q-analogue*, arXiv:math/9602214 (1996), Section 1.10: the orthogonality relation (1.10.2) of
the Krawtchouk polynomials `K_k(x; p, N)`, stated for `0 < p < 1` and `0 ≤ k, l ≤ N`, read at
`p = 1/2` and `N = n`. By the generating function (1.10.5), in the form the Remarks of that section
give for `x = 0, 1, …, N`, the value of `binaryKrawtchouk n k` at such an `x` is
`C(n, k) K_k(x; 1/2, n)`, so (1.10.2), multiplied by `2 ^ n C(n, k) C(n, l)`, becomes this relation
for `k, l ≤ n`. The relation for indices above `n`, where both sides vanish, and the proof, from the
character sum `eval_binaryKrawtchouk_eq_sum`, are derived here. The page also cites F. J.
MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland (1977), and
V. I. Levenshtein, IEEE Transactions on Information Theory 41 (1995), 1303–1321; neither was
read. -/
theorem sum_choose_mul_eval_binaryKrawtchouk_mul (n k l : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℚ) * (binaryKrawtchouk n k).eval (i : ℚ) *
        (binaryKrawtchouk n l).eval (i : ℚ) =
      if k = l then 2 ^ n * (n.choose k : ℚ) else 0 := by
  classical
  have hcard : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
  have hsum : ∑ S ∈ (univ : Finset (Fin n)).powerset,
      (binaryKrawtchouk n k).eval (S.card : ℚ) * (binaryKrawtchouk n l).eval (S.card : ℚ) =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * (binaryKrawtchouk n k).eval (i : ℚ) *
        (binaryKrawtchouk n l).eval (i : ℚ) := by
    rw [Finset.sum_powerset (univ : Finset (Fin n))
      (fun S => (binaryKrawtchouk n k).eval (S.card : ℚ) *
        (binaryKrawtchouk n l).eval (S.card : ℚ)), hcard]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_powersetCard i (univ : Finset (Fin n))
      (fun c => (binaryKrawtchouk n k).eval (c : ℚ) * (binaryKrawtchouk n l).eval (c : ℚ)),
      hcard, nsmul_eq_mul, mul_assoc]
  rw [← hsum]
  have hexpand : ∀ S : Finset (Fin n),
      (binaryKrawtchouk n k).eval (S.card : ℚ) * (binaryKrawtchouk n l).eval (S.card : ℚ) =
        ∑ T ∈ univ.powersetCard k, ∑ T' ∈ univ.powersetCard l,
          (-1 : ℚ) ^ (T ∩ S).card * (-1) ^ (T' ∩ S).card := fun S => by
    rw [eval_binaryKrawtchouk_eq_sum, eval_binaryKrawtchouk_eq_sum, sum_mul_sum]
  rw [sum_congr rfl fun S _ => hexpand S, sum_comm]
  have hinner : ∀ T ∈ univ.powersetCard k,
      ∑ S ∈ (univ : Finset (Fin n)).powerset, ∑ T' ∈ univ.powersetCard l,
          (-1 : ℚ) ^ (T ∩ S).card * (-1) ^ (T' ∩ S).card =
        ∑ T' ∈ univ.powersetCard l, if T = T' then (2 : ℚ) ^ n else 0 := fun T _ => by
    rw [sum_comm]
    exact sum_congr rfl fun T' _ => sum_powerset_sign_mul_sign T T'
  rw [sum_congr rfl hinner]
  rcases eq_or_ne k l with rfl | hkl
  · have hone : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
        (∑ T' ∈ (univ : Finset (Fin n)).powersetCard k, if T = T' then (2 : ℚ) ^ n else 0) =
          2 ^ n := fun T hT => by
      rw [sum_ite_eq ((univ : Finset (Fin n)).powersetCard k) T (fun _ => (2 : ℚ) ^ n),
        ite_eq_left hT]
    rw [sum_congr rfl hone, sum_const, card_powersetCard, hcard, nsmul_eq_mul, mul_comm,
      ite_eq_left rfl]
  · rw [ite_eq_right hkl]
    refine sum_eq_zero fun T hT => sum_eq_zero fun T' hT' => ite_eq_right fun h => hkl ?_
    rw [← (mem_powersetCard.1 hT).2, ← (mem_powersetCard.1 hT').2, h]

/-- **Symmetry of the binary Krawtchouk polynomials.** For all naturals `n`, `i` and `k`,

  `C(n, i) * K_k(i) = C(n, k) * K_i(k)`,

where `K_k = binaryKrawtchouk n k` and `C(n, i)` is the binomial coefficient.

Source: *NIST Digital Library of Mathematical Functions*, Section 18.21, Equation (18.21.2): the
self-duality `K_k(x; p, N) = K_x(k; p, N)` of the Krawtchouk polynomials, stated for
`k, x = 0, 1, …, N`, read at `p = 1/2` and `N = n`; the Remarks of Section 1.10 of R. Koekoek and R.
F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*,
arXiv:math/9602214 (1996) state it too. By the generating function (1.10.5) there, in the form those
Remarks give for `x = 0, 1, …, N`, the value of `binaryKrawtchouk n k` at such an `x` is
`C(n, k) K_k(x; 1/2, n)`, so the self-duality, multiplied by `C(n, i) C(n, k)`, becomes this
relation for `i, k ≤ n`. The relation for indices above `n`, where both sides vanish, and the proof,
from the character sum `eval_binaryKrawtchouk_eq_sum`, are derived here. The page also cites F. J.
MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland (1977), and
V. I. Levenshtein, IEEE Transactions on Information Theory 41 (1995), 1303–1321; neither was
read. -/
theorem choose_mul_eval_binaryKrawtchouk_comm (n i k : ℕ) :
    (n.choose i : ℚ) * (binaryKrawtchouk n k).eval (i : ℚ) =
      (n.choose k : ℚ) * (binaryKrawtchouk n i).eval (k : ℚ) := by
  classical
  have hcard : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
  have h1 : ∀ S : Finset (Fin n),
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, (-1 : ℚ) ^ (T ∩ S).card =
      (binaryKrawtchouk n k).eval (S.card : ℚ) :=
    fun S => (eval_binaryKrawtchouk_eq_sum n k S).symm
  have h2 : ∀ T : Finset (Fin n),
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard i, (-1 : ℚ) ^ (S ∩ T).card =
      (binaryKrawtchouk n i).eval (T.card : ℚ) :=
    fun T => (eval_binaryKrawtchouk_eq_sum n i T).symm
  have hleft : ∑ S ∈ (univ : Finset (Fin n)).powersetCard i,
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
      (-1 : ℚ) ^ (T ∩ S).card = (n.choose i : ℚ) * (binaryKrawtchouk n k).eval (i : ℚ) := by
    rw [sum_congr rfl fun S _ => h1 S,
      Finset.sum_powersetCard i (univ : Finset (Fin n))
        (fun c => (binaryKrawtchouk n k).eval (c : ℚ)), hcard, nsmul_eq_mul]
  have hright : ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard i,
      (-1 : ℚ) ^ (S ∩ T).card = (n.choose k : ℚ) * (binaryKrawtchouk n i).eval (k : ℚ) := by
    rw [sum_congr rfl fun T _ => h2 T,
      Finset.sum_powersetCard k (univ : Finset (Fin n))
        (fun c => (binaryKrawtchouk n i).eval (c : ℚ)), hcard, nsmul_eq_mul]
  rw [← hleft, ← hright, sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by rw [inter_comm]

/-! ### The three-term recurrence -/

-- The left factor `(-1) ^ j (X)_j / j!` of the convolution defining `binaryKrawtchouk`.
private noncomputable def krawtchoukLeft (j : ℕ) : Polynomial ℚ :=
  C ((-1 : ℚ) ^ j / j.factorial) * descPochhammer ℚ j

-- The right factor `(n - X)_m / m!` of the convolution defining `binaryKrawtchouk`.
private noncomputable def krawtchoukRight (n m : ℕ) : Polynomial ℚ :=
  C (((m.factorial : ℚ))⁻¹) * (descPochhammer ℚ m).comp (C (n : ℚ) - X)

-- A term of the convolution.
private noncomputable def krawtchoukTerm (n : ℕ) (p : ℕ × ℕ) : Polynomial ℚ :=
  krawtchoukLeft p.1 * krawtchoukRight n p.2

-- The convolution weighted by the index of its left factor.
private noncomputable def leftWeighted (n k : ℕ) : Polynomial ℚ :=
  ∑ p ∈ Finset.antidiagonal k, C (p.1 : ℚ) * krawtchoukTerm n p

-- The convolution weighted by the index of its right factor.
private noncomputable def rightWeighted (n k : ℕ) : Polynomial ℚ :=
  ∑ p ∈ Finset.antidiagonal k, C (p.2 : ℚ) * krawtchoukTerm n p

private theorem binaryKrawtchouk_eq_sum_antidiagonal (n k : ℕ) :
    binaryKrawtchouk n k = ∑ p ∈ Finset.antidiagonal k, krawtchoukTerm n p := by
  rw [binaryKrawtchouk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j _ => ?_
  rw [krawtchoukTerm, krawtchoukLeft, krawtchoukRight, mul_mul_mul_comm, ← C_mul]
  have h1 : ((j.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have h2 : (((k - j).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - j))
  congr 1
  field_simp

private theorem succ_mul_krawtchoukLeft (j : ℕ) :
    C ((j : ℚ) + 1) * krawtchoukLeft (j + 1) = (C (j : ℚ) - X) * krawtchoukLeft j := by
  have hfac : ((j.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
  have hcoeff : ((j : ℚ) + 1) * ((-1 : ℚ) ^ (j + 1) / ((j + 1).factorial : ℚ)) =
      -((-1 : ℚ) ^ j / j.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  rw [krawtchoukLeft, krawtchoukLeft, descPochhammer_succ_right, ← mul_assoc, ← C_mul, hcoeff,
    map_neg, show ((j : ℚ[X])) = C (j : ℚ) from (C_eq_natCast j).symm]
  ring

private theorem succ_mul_krawtchoukRight (n m : ℕ) :
    C ((m : ℚ) + 1) * krawtchoukRight n (m + 1) =
      (C ((n : ℚ) - m) - X) * krawtchoukRight n m := by
  have hfac : ((m.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hcoeff : ((m : ℚ) + 1) * ((((m + 1).factorial : ℚ))⁻¹) = ((m.factorial : ℚ))⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [krawtchoukRight, krawtchoukRight, descPochhammer_succ_right, mul_comp, sub_comp, X_comp,
    natCast_comp, ← mul_assoc, ← C_mul, hcoeff, map_sub,
    show ((m : ℚ[X])) = C (m : ℚ) from (C_eq_natCast m).symm]
  ring

private theorem leftWeighted_succ (n k : ℕ) :
    leftWeighted n (k + 1) = leftWeighted n k - X * binaryKrawtchouk n k := by
  rw [leftWeighted, Finset.Nat.sum_antidiagonal_succ, leftWeighted,
    binaryKrawtchouk_eq_sum_antidiagonal, mul_sum, ← sum_sub_distrib]
  refine (add_eq_right.2 (by simp)).trans (sum_congr rfl fun p _ => ?_)
  rw [krawtchoukTerm, krawtchoukTerm, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    succ_mul_krawtchoukLeft]
  ring

private theorem rightWeighted_succ (n k : ℕ) :
    rightWeighted n (k + 1) = (C (n : ℚ) - X) * binaryKrawtchouk n k - rightWeighted n k := by
  rw [rightWeighted, Finset.Nat.sum_antidiagonal_succ', rightWeighted,
    binaryKrawtchouk_eq_sum_antidiagonal, mul_sum, ← sum_sub_distrib]
  refine (add_eq_right.2 (by simp)).trans (sum_congr rfl fun p _ => ?_)
  rw [krawtchoukTerm, krawtchoukTerm, Nat.cast_add, Nat.cast_one, mul_left_comm,
    succ_mul_krawtchoukRight, map_sub]
  ring

private theorem leftWeighted_add_rightWeighted (n k : ℕ) :
    leftWeighted n k + rightWeighted n k = C (k : ℚ) * binaryKrawtchouk n k := by
  rw [leftWeighted, rightWeighted, ← sum_add_distrib, binaryKrawtchouk_eq_sum_antidiagonal,
    mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← (List.Nat.mem_antidiagonal.1 hp : p.1 + p.2 = k), Nat.cast_add, map_add]
  ring

private theorem succ_succ_mul_binaryKrawtchouk (n k : ℕ) :
    C ((k : ℚ) + 2) * binaryKrawtchouk n (k + 2) =
      (C (n : ℚ) - 2 * X) * binaryKrawtchouk n (k + 1) -
        C ((n : ℚ) - k) * binaryKrawtchouk n k := by
  have htotal := leftWeighted_add_rightWeighted n (k + 2)
  have htotal' := leftWeighted_add_rightWeighted n k
  have hL := leftWeighted_succ n (k + 1)
  have hR := rightWeighted_succ n (k + 1)
  have hL' := leftWeighted_succ n k
  have hR' := rightWeighted_succ n k
  have hcast : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 2 := by push_cast; ring
  rw [hcast] at htotal
  have hdiff : leftWeighted n (k + 1) - rightWeighted n (k + 1) =
      (C (k : ℚ) - C (n : ℚ)) * binaryKrawtchouk n k := by
    rw [hL', hR']
    linear_combination htotal'
  rw [← htotal, hL, hR, map_sub]
  linear_combination hdiff

/-- **Three-term recurrence of the binary Krawtchouk polynomials.** For all naturals `n` and `k`
with `1 ≤ k`, as polynomials,

  `(k + 1) * K_{k+1} = (n - 2 X) * K_k - (n - k + 1) * K_{k-1}`,

where `K_k = binaryKrawtchouk n k`.

Source: *NIST Digital Library of Mathematical Functions*, Section 18.22, Equation (18.22.2):
`-x p_k(x) = A_k p_{k+1}(x) - (A_k + C_k) p_k(x) + C_k p_{k-1}(x)`, with `A_k = p (N - k)` and
`C_k = k (1 - p)` for the Krawtchouk polynomials `p_k = K_k(x; p, N)` (Table 18.22.1); R. Koekoek
and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*,
arXiv:math/9602214 (1996), Section 1.10, Equation (1.10.3), states the same recurrence for the
`K_k(x; p, N)`, `k = 0, 1, …, N`, of its definition (1.10.1). Both are read at `p = 1/2` and
`N = n`. By the generating function (1.10.5), in the form the Remarks of that section give for
`x = 0, 1, …, N`, `binaryKrawtchouk n k` agrees with `C(n, k) K_k(x; 1/2, n)` at those `n + 1`
points for `k ≤ n`, hence as polynomials, so the recurrence, multiplied by `2 C(n, k)`, becomes this
one for `k + 1 ≤ n`. The identity for `k + 1 > n` and the proof, from the definition of
`binaryKrawtchouk` as a convolution, are derived here. The page also cites F. J. MacWilliams and N.
J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland (1977), and V. I. Levenshtein,
IEEE Transactions on Information Theory 41 (1995), 1303–1321; neither was read. -/
theorem binaryKrawtchouk_recurrence (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    C ((k : ℚ) + 1) * binaryKrawtchouk n (k + 1) =
      (C (n : ℚ) - 2 * X) * binaryKrawtchouk n k -
        C ((n : ℚ) - k + 1) * binaryKrawtchouk n (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := succ_succ_mul_binaryKrawtchouk n j
  have hc : ((j + 1 : ℕ) : ℚ) + 1 = (j : ℚ) + 2 := by push_cast; ring
  have hn : (n : ℚ) - ((j + 1 : ℕ) : ℚ) + 1 = (n : ℚ) - j := by push_cast; ring
  rw [hc, hn, Nat.add_sub_cancel]
  exact h

/-- **The binary Krawtchouk polynomial of index zero.** For every natural `n`,

  `binaryKrawtchouk n 0 = 1`.

Source: R. Koekoek and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials
and its q-analogue*, arXiv:math/9602214 (1996), Section 1.10, Equation (1.10.1), the hypergeometric
definition of `K_k(x; p, N)`, at `k = 0`, where the series reduces to its constant term `1`, read at
`p = 1/2` and `N = n`, with the factor `C(n, 0) = 1` of the generating function (1.10.5), in the
form the Remarks of that section give for `x = 0, 1, …, N`. The proof, from the definition of
`binaryKrawtchouk`, is derived here. The page also cites F. J. MacWilliams and N. J. A. Sloane, *The
Theory of Error-Correcting Codes*, North-Holland (1977), and V. I. Levenshtein, IEEE Transactions on
Information Theory 41 (1995), 1303–1321; neither was read. -/
theorem binaryKrawtchouk_zero (n : ℕ) : binaryKrawtchouk n 0 = 1 := by
  simp [binaryKrawtchouk]

/-- **The binary Krawtchouk polynomial of index one.** For every natural `n`,

  `binaryKrawtchouk n 1 = n - 2 X`.

Source: R. Koekoek and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials
and its q-analogue*, arXiv:math/9602214 (1996), Section 1.10, Equation (1.10.1), the hypergeometric
definition of `K_k(x; p, N)` for `k = 0, 1, …, N`, at `k = 1`, where the series is `1 - x / (p N)`,
that is `1 - 2 x / N` at `p = 1/2`, for `N ≥ 1`; with the factor `C(n, 1) = n` of the generating
function (1.10.5), in the form the Remarks of that section give for `x = 0, 1, …, N`, it becomes
`n - 2 X` for `n ≥ 1`. The case `n = 0` and the proof, from the definition of `binaryKrawtchouk`,
are derived here. With `binaryKrawtchouk_zero`, the identity is the three-term recurrence at `k = 0`
read with `K_{-1} = 0`. The page also cites F. J. MacWilliams and N. J. A. Sloane, *The Theory of
Error-Correcting Codes*, North-Holland (1977), and V. I. Levenshtein, IEEE Transactions on
Information Theory 41 (1995), 1303–1321; neither was read. -/
theorem binaryKrawtchouk_one (n : ℕ) : binaryKrawtchouk n 1 = C (n : ℚ) - 2 * X := by
  rw [binaryKrawtchouk]
  simp [Finset.sum_range_succ, descPochhammer_succ_right, descPochhammer_zero, X_comp]
  ring

end MathlibExt.InformationTheory
