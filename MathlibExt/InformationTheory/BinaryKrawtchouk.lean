/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Krawtchouk polynomials

For natural numbers `n` and `k`, the rational polynomial `binaryKrawtchouk n k` has degree `k`.
At a weight `0 ≤ i ≤ n` it is the signed binomial sum. Equivalently, on the `n`-cube it is the
character sum over weight-`k` words and the eigenvalue of the distance-`k` summation operator
on each character of weight `i`. This operator is unnormalized; at `k = 0` it is the identity.
For `k > n` the polynomial still has degree `k`, but the weight sphere is empty.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16 (1977), Chapter 5, §2, Eq. (14), p. 130, and Chapter 21, §3, Theorem 5,
  pp. 657–658 (eigenvalues of the Hamming association scheme).
* Philippe Delsarte, *An algebraic approach to the association schemes of coding theory*,
  Philips Research Reports Supplements 10 (1973), vi + 97 pp. (Hamming association scheme).
-/

@[expose] public section

open Finset Polynomial
open scoped BigOperators

namespace MathlibExt.InformationTheory

/-- **Binary Krawtchouk polynomial.** For natural numbers `n` and `k`, this is the rational
polynomial $K_k(X) = \sum_{j=0}^k (-1)^j \binom{X}{j}\binom{n-X}{k-j}$. Each
$\binom{U}{m}$ is the falling-factorial polynomial in $U$ divided by $m!$, with empty product
`1`; in particular `n - X` is polynomial subtraction. This gives $K_0 = 1$ even at `n = 0`.
The formula of F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
Chapter 5, §2, Eq. (14), p. 130, is stated for positive `n`; here the same polynomial formula
is used for all `n` and `k`, including `k > n`. -/
noncomputable def binaryKrawtchouk (n k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (k + 1),
    C ((-1 : ℚ) ^ j / ((j.factorial : ℚ) * ((k - j).factorial : ℚ))) *
      (descPochhammer ℚ j * (descPochhammer ℚ (k - j)).comp (C (n : ℚ) - X))

private theorem coeff_binaryKrawtchouk_self (n k : ℕ) :
    (binaryKrawtchouk n k).coeff k = (-2 : ℚ) ^ k / k.factorial := by
  have hd : (C (n : ℚ) - X).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  have hl : (C (n : ℚ) - X).leadingCoeff = -1 := by
    rw [← neg_sub, leadingCoeff_neg, leadingCoeff_X_sub_C]
  have hsum : (∑ j ∈ range (k + 1), (k.choose j : ℚ)) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [binaryKrawtchouk, finsetSum_coeff, show (-2 : ℚ) = -1 * 2 by norm_num, mul_pow,
    ← hsum, mul_div_assoc, sum_div, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have hcomp : ((descPochhammer ℚ (k - j)).comp (C (n : ℚ) - X)).natDegree = k - j := by
    rw [natDegree_comp, descPochhammer_natDegree, hd, mul_one]
  have hcoeff :
      (descPochhammer ℚ j * (descPochhammer ℚ (k - j)).comp (C (n : ℚ) - X)).coeff k =
        (-1 : ℚ) ^ (k - j) := by
    have he : (descPochhammer ℚ j).natDegree +
        ((descPochhammer ℚ (k - j)).comp (C (n : ℚ) - X)).natDegree = k := by
      rw [descPochhammer_natDegree, hcomp, Nat.add_sub_of_le hle]
    have h := coeff_mul_degree_add_degree (descPochhammer ℚ j)
      ((descPochhammer ℚ (k - j)).comp (C (n : ℚ) - X))
    rw [he] at h
    rw [h, leadingCoeff_comp (hd.trans_ne one_ne_zero), hl,
      (monic_descPochhammer ℚ j).leadingCoeff, (monic_descPochhammer ℚ (k - j)).leadingCoeff,
      one_mul, one_mul, descPochhammer_natDegree]
  rw [coeff_C_mul, hcoeff, Nat.cast_choose ℚ hle, div_mul_eq_mul_div, ← pow_add,
    Nat.add_sub_of_le hle]
  have hfac (m : ℕ) : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]

/-- **Degree of the binary Krawtchouk polynomial.** For every natural `n` and `k`,
`binaryKrawtchouk n k` has degree exactly `k`, including when `k > n`. -/
theorem degree_binaryKrawtchouk (n k : ℕ) : (binaryKrawtchouk n k).degree = k := by
  have hne : (binaryKrawtchouk n k).coeff k ≠ 0 := by
    rw [coeff_binaryKrawtchouk_self]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hd : (C (n : ℚ) - X).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  have hupper : (binaryKrawtchouk n k).natDegree ≤ k := by
    unfold binaryKrawtchouk
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [descPochhammer_natDegree, natDegree_comp, descPochhammer_natDegree, hd, mul_one,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [degree_eq_natDegree (fun h ↦ hne (by simp [h])),
    le_antisymm hupper (le_natDegree_of_ne_zero hne)]

/-- **Binary Krawtchouk values at weights.** If `i ≤ n`, then for every natural `k`,
$K_k(i) = \sum_{j=0}^k (-1)^j \binom{i}{j}\binom{n-i}{k-j}$, with ordinary natural-number
binomial coefficients cast to `ℚ` (zero when the lower index exceeds the upper index). -/
theorem eval_binaryKrawtchouk_natCast {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    (binaryKrawtchouk n k).eval (i : ℚ) =
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ j * (i.choose j : ℚ) * (n - i).choose (k - j) := by
  rw [binaryKrawtchouk, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, ← Nat.cast_sub hi,
    Nat.cast_choose_eq_descPochhammer_div]
  ring

private theorem card_powersetCard_filter_inter {α : Type*} [DecidableEq α]
    {E S : Finset α} (hS : S ⊆ E) {j k : ℕ} (hj : j ≤ k) :
    ((E.powersetCard k).filter fun T ↦ (T ∩ S).card = j).card =
      S.card.choose j * (E.card - S.card).choose (k - j) := by
  rw [← card_sdiff_of_subset hS, ← card_powersetCard j S,
    ← card_powersetCard (k - j) (E \ S), ← card_product]
  -- Split each subset into the part in `S` and the part outside `S`.
  refine card_bij' (fun T _ ↦ (T ∩ S, T \ S)) (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTE, hTk⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
    have hTj := (mem_filter.mp hT).2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hTj⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left S hTE, ?_⟩⟩
    rw [← hTk, ← card_inter_add_card_sdiff T S, hTj, Nat.add_sub_cancel_left]
  · rintro ⟨A, B⟩ hp
    obtain ⟨⟨hAS, hAj⟩, ⟨hBES, hBk⟩⟩ := (mem_product.mp hp).imp mem_powersetCard.mp
      mem_powersetCard.mp
    have hBS : Disjoint B S := disjoint_of_subset_left hBES disjoint_sdiff_self_left
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hAS.trans hS)
      (hBES.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint ((hBS.mono_right hAS).symm), hAj, hBk, Nat.add_sub_of_le hj]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hAS, disjoint_iff_inter_eq_empty.mp hBS,
        union_empty, hAj]
  · intro T _
    rw [union_comm, sdiff_union_inter]
  · rintro ⟨A, B⟩ hp
    obtain ⟨⟨hAS, _⟩, ⟨hBES, _⟩⟩ := (mem_product.mp hp).imp mem_powersetCard.mp
      mem_powersetCard.mp
    have hBS : Disjoint B S := disjoint_of_subset_left hBES disjoint_sdiff_self_left
    simp [union_inter_distrib_right, inter_eq_left.mpr hAS, disjoint_iff_inter_eq_empty.mp hBS,
      union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hAS, sdiff_eq_self_of_disjoint hBS]

/-- **Binary Krawtchouk values as character sums.** For every natural `n` and `k` and every
support `S` of a binary word of length `n`, $K_k(|S|)$ is the sum of $(-1)^{|S\cap T|}$ over
all supports `T` of size `k`. Supports are finite subsets of `Fin n`; the exponent counts the
common `1` coordinates, whose parity is the binary dot product. The sum is empty for `k > n`. -/
theorem eval_binaryKrawtchouk_eq_sum (n k : ℕ) (S : Finset (Fin n)) :
    (binaryKrawtchouk n k).eval (S.card : ℚ) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, (-1 : ℚ) ^ (T ∩ S).card := by
  have hS : S.card ≤ n := by simpa using card_le_univ S
  rw [eval_binaryKrawtchouk_natCast hS]
  have hmap : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
      (T ∩ S).card ∈ range (k + 1) := by
    intro T hT
    rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.mp hT).2]
    exact card_le_card inter_subset_left
  rw [← sum_fiberwise_of_maps_to' hmap (fun j ↦ (-1 : ℚ) ^ j)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard_filter_inter (subset_univ S)
    (Nat.le_of_lt_succ (mem_range.mp hj)), card_univ, Fintype.card_fin, Nat.cast_mul]
  ring

private def toggle {n : ℕ} (T : Finset (Fin n)) (x : BooleanCube.BoolCube n) :
    BooleanCube.BoolCube n := fun i ↦ if i ∈ T then !x i else x i

open BooleanCube in
private theorem cubeChi_toggle {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S (toggle T x) = (-1 : ℝ) ^ (T ∩ S).card * cubeChi n S x := by
  induction T using Finset.induction_on with
  | empty =>
    have ht : toggle ∅ x = x := funext fun i ↦ by simp [toggle]
    simp [ht]
  | @insert i T hi ih =>
    have ht : toggle (insert i T) x = flipCoord (toggle T x) i := by
      funext a
      rcases eq_or_ne a i with rfl | ha
      · simp [toggle, hi]
      · simp [toggle, ha, flipCoord_apply_of_ne]
    rw [ht, cubeChi_flipCoord, ih]
    by_cases his : i ∈ S
    · rw [ite_eq_left his, insert_inter_of_mem his, card_insert_of_notMem
        (fun h ↦ hi (mem_inter.mp h).1), pow_succ]
      ring
    · rw [ite_eq_right his, insert_inter_of_notMem his]

open BooleanCube in
/-- **Distance summation on a cube character.** For every natural `n` and `k`, support `S` of a
character, and binary word `x` of length `n`, summing the real-valued character `cubeChi n S`
over all words at Hamming distance `k` from `x` yields `cubeChi n S x` times the rational
value $K_k(|S|)$ cast to `ℝ`. The Boolean cube uses `true` for sign `+1` (binary `0`) and
`false` for sign `-1` (binary `1`). There is no averaging. At `k = 0` the sum includes `x`
itself; for `k > n` it is empty. For the adjacency eigenvalues, see F. J. MacWilliams and
N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Chapter 21, §3, Theorem 5. -/
theorem sum_cubeChi_hammingDist {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (x : BoolCube n) :
    (∑ y ∈ univ.filter (fun y : BoolCube n ↦ hammingDist x y = k), cubeChi n S y) =
      Rat.castHom ℝ ((binaryKrawtchouk n k).eval (S.card : ℚ)) * cubeChi n S x := by
  have hsupport (T : Finset (Fin n)) : univ.filter (fun i ↦ x i ≠ toggle T x i) = T := by
    ext i
    by_cases hi : i ∈ T <;> cases x i <;> simp [toggle, hi]
  have htoggle (y : BoolCube n) : toggle (univ.filter (fun i ↦ x i ≠ y i)) x = y := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [toggle, hx, hy]
  calc
    _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, cubeChi n S (toggle T x) := by
      refine sum_bij' (fun y _ ↦ univ.filter (fun i ↦ x i ≠ y i)) (fun T _ ↦ toggle T x)
        (fun y hy ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hy).2⟩) ?_
        (fun y _ ↦ htoggle y) (fun T _ ↦ hsupport T)
        (fun y _ ↦ congrArg (cubeChi n S) (htoggle y).symm)
      intro T hT
      simp [hammingDist, hsupport, (mem_powersetCard.mp hT).2]
    _ = _ := by
      simp_rw [cubeChi_toggle, ← sum_mul, eval_binaryKrawtchouk_eq_sum, map_sum,
        map_pow, map_neg, map_one]

end MathlibExt.InformationTheory
