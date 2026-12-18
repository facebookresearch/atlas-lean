/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Recovering a binary Reed–Muller coefficient by face majorities

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.9, p. 287.
-/

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial Finset

local notation "B" => ZMod 2
variable {m : ℕ}

/-- **Point in a coordinate face.** In the binary cube of dimension $m$, let $S$ be the free
coordinates. Given assignments $a$ on $S$ and $b$ outside $S$, combine them into one point.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.2.1, Definition 13.2.3, p. 279, and §13.4, Exercise 13.9, p.
287. -/
@[expose] public def facePoint (S : Finset (Fin m)) (a : S → B) (b : {i // i ∉ S} → B)
    (i : Fin m) : B := if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, hi⟩

/-- **One parity vote.** For a binary received table $y$ on $m$ bits and free coordinates $S$,
fix the outside coordinates to $b$. Sum the $2^{|S|}$ values of $y$ on that face in $\mathbb F_2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.9, p. 287 (face parity). -/
@[expose] public def faceParity (S : Finset (Fin m)) (y : (Fin m → B) → B)
    (b : {i // i ∉ S} → B) : B := ∑ a : S → B, y (facePoint S a b)

/-- **Majority decoder for one coefficient.** For a binary received table on $m$ bits and a
chosen set $S$ of free coordinates, compute one parity per assignment outside $S$. Return
one exactly when strictly more than half the votes are one; a tie returns zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.2, pp. 279–280, and §13.4, Exercise 13.9, p. 287. The exercise
asks for recovery by majority for two choices of coordinates. This rule is defined for every
subset and returns zero on a tie. -/
@[expose] public def faceMajority (S : Finset (Fin m)) (y : (Fin m → B) → B) : B :=
  if Fintype.card ({i // i ∉ S} → B) < 2 * (univ.filter (fun b ↦ faceParity S y b = 1)).card
  then 1 else 0

private noncomputable abbrev expS (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  Finsupp.indicator S fun _ _ ↦ 1

private lemma full_exp (S : Finset (Fin m)) {d : Fin m →₀ ℕ} (hd : d.degree ≤ S.card)
    (h : ∀ i ∈ S, d i ≠ 0) : d = expS S := by
  have hle (i : Fin m) (_ : i ∈ univ) : expS S i ≤ d i := by
    by_cases hi : i ∈ S
    · rw [expS, Finsupp.indicator_of_mem hi]; exact Nat.pos_of_ne_zero (h i hi)
    · rw [expS, Finsupp.indicator_of_notMem hi]; exact Nat.zero_le _
  have hsum : (∑ i, expS S i) = S.card := by simp [expS, Finsupp.indicator_apply]
  have he : ∑ i, expS S i = ∑ i, d i := le_antisymm (sum_le_sum hle)
    (by rw [hsum, ← Finsupp.degree_eq_sum]; exact hd)
  ext i
  exact ((sum_eq_sum_iff_of_le hle).mp he i (mem_univ i)).symm

private lemma face_term (S : Finset (Fin m)) (b : {i // i ∉ S} → B) (d : Fin m →₀ ℕ)
    (hd : d.degree ≤ S.card) :
    (∑ a : S → B, ∏ i : Fin m, facePoint S a b i ^ d i) = if d = expS S then 1 else 0 := by
  have h (a : S → B) : (∏ i : Fin m, facePoint S a b i ^ d i) =
      (∏ i : S, a i ^ d i.val) * ∏ i : {i // i ∉ S}, b i ^ d i.val := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i ∈ S)]
    apply congrArg₂ (· * ·)
    · exact prod_congr (by ext; simp) fun (i : S) _ ↦ by simp [facePoint, i.property]
    · exact prod_congr (by ext; simp) fun (i : {j // j ∉ S}) _ ↦ by simp [facePoint, i.property]
  simp_rw [h]
  rw [← sum_mul, ← Fintype.prod_sum (fun (i : S) (z : B) ↦ z ^ d i.val)]
  by_cases he : d = expS S
  · subst d
    have hin (i : S) : expS S i.val = 1 := Finsupp.indicator_of_mem i.property _
    have hout (i : {j // j ∉ S}) : expS S i.val = 0 := Finsupp.indicator_of_notMem i.property _
    have hz : ∑ z : B, z = 1 := by decide
    simp only [ite_true, hin, hout, pow_one, pow_zero, hz, prod_const_one, mul_one]
  · obtain ⟨i, hi, hz⟩ : ∃ i ∈ S, d i = 0 := by
      by_contra! hn
      exact he (full_exp S hd hn)
    have h0 : (∑ z : B, z ^ d i) = 0 := by
      rw [hz]; simp only [pow_zero, sum_const, card_univ, ZMod.card, nsmul_one]; decide
    rw [prod_eq_zero (mem_univ (⟨i, hi⟩ : S)) h0, zero_mul, ite_eq_right he]

/-- **Every clean face returns the top coefficient.** For a binary polynomial $P$ in $m$
variables with total degree at most $|S|$, let $S$ be any coordinate subset. Fix any outside
assignment $b$. Summing $P$ on the corresponding face returns the coefficient of the squarefree
monomial $\prod_{i∈S} X_i$, independently of $b$. This includes multilinear Reed–Muller messages.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.2, Proposition 13.2.1, pp. 278–279; §13.4, Exercise 13.9, p.
287. The proposition states the clean parity formula for the first r coordinates. Here the
identity is proved for every subset S and total degree at most |S|. -/
public theorem faceParity_eval (P : MvPolynomial (Fin m) B) (S : Finset (Fin m))
    (hP : P.totalDegree ≤ S.card) (b : {i // i ∉ S} → B) :
    faceParity S (fun x ↦ eval x P) b = P.coeff (Finsupp.indicator S fun _ _ ↦ 1) := by
  classical
  have h (x : Fin m → B) : eval x P = ∑ d ∈ P.support, P.coeff d * ∏ i, x i ^ d i := by
    rw [eval_eq]
    refine sum_congr rfl fun d _ ↦ congrArg (P.coeff d * ·) ?_
    exact Finsupp.prod_fintype d _ (by simp)
  unfold faceParity
  simp_rw [h, sum_comm (t := P.support), ← mul_sum]
  calc
    _ = ∑ d ∈ P.support, if d = expS S then P.coeff d else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [face_term _ _ _ ((le_totalDegree hd).trans hP)]
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by rw [sum_ite_eq']; split_ifs with h
                · rfl
                · exact (notMem_support_iff.mp h).symm

/-- **Erroneous parity votes are bounded by point errors.** For two binary tables $u,v$ on
$m$ variables and any set $S$ of free coordinates, the number of faces on which their parity
votes disagree is no greater than their Hamming distance as full evaluation tables.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.11, p. 287, asks to bound the number of faces
containing a disagreement by the number of differing points. Here that bound is proved for
faces whose binary parity changes. -/
public theorem faceParity_distance (S : Finset (Fin m)) (u v : (Fin m → B) → B) :
    hammingDist (faceParity S u) (faceParity S v) ≤ hammingDist u v := by
  let E := univ.filter fun x ↦ u x ≠ v x
  let out (x : Fin m → B) (i : {i // i ∉ S}) := x i.val
  apply le_trans _ (card_image_le (s := E) (f := out))
  apply card_le_card
  intro b hb
  have hn := (mem_filter.mp hb).2
  obtain ⟨a, ha⟩ : ∃ a : S → B, u (facePoint S a b) ≠ v (facePoint S a b) := by
    by_contra! hall
    exact hn (sum_congr rfl fun a _ ↦ hall a)
  refine mem_image.mpr ⟨facePoint S a b, mem_filter.mpr ⟨mem_univ _, ha⟩, ?_⟩
  funext i
  simp [out, facePoint, i.property]

/-- **Majority recovers the coefficient below half the face count.** Fix $S$ in the binary
$m$-cube and a polynomial $P$ of total degree at most $|S|$. If the binary received word $y$
differs from its evaluation table at $e$ points with $2e<2^{m-|S|}$, the face-majority
decoder outputs the coefficient of $\prod_{i∈S}X_i$. Since $S$ is a coordinate subset,
$m-|S|$ is nonnegative. The decoder uses only the received table and $S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.2, Lemma 13.2.5 and its proof, pp. 279–280; §13.4, Exercise
13.9, p. 287. The exercise asks for the first and last degree-r monomials. Here the top
coefficient for any subset S is recovered when 2e<2^(m−|S|). -/
public theorem faceMajority_correct (P : MvPolynomial (Fin m) B) (S : Finset (Fin m))
    (hP : P.totalDegree ≤ S.card) (y : (Fin m → B) → B)
    (herr : 2 * hammingDist y (fun x ↦ eval x P) < 2 ^ (m - S.card)) :
    faceMajority S y = P.coeff (Finsupp.indicator S fun _ _ ↦ 1) := by
  let c := P.coeff (expS S)
  let vote := faceParity S y
  have htrue : faceParity S (fun x ↦ eval x P) = fun _ ↦ c := funext (faceParity_eval P S hP)
  have hbad := faceParity_distance S y (fun x ↦ eval x P)
  rw [htrue] at hbad
  have hN : Fintype.card ({i // i ∉ S} → B) = 2 ^ (m - S.card) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  change 2 * _ < _ at herr
  have hlt : 2 * (univ.filter (fun b ↦ vote b ≠ c)).card < Fintype.card ({i // i ∉ S} → B) := by
    rw [hN]; exact (Nat.mul_le_mul_left 2 hbad).trans_lt herr
  change (if _ < 2 * (univ.filter (fun b ↦ vote b = 1)).card then (1 : B) else 0) = c
  rcases (show ∀ x : B, x = 0 ∨ x = 1 by decide) c with hc | hc
  · have he (b) : vote b ≠ 0 ↔ vote b = 1 := (show ∀ x : B, x ≠ 0 ↔ x = 1 by decide) _
    simp only [hc, he] at hlt
    rw [hc, ite_eq_right (by omega)]
  · have hh := card_filter_add_card_filter_not (s := univ) (fun b ↦ vote b = 1)
    rw [card_univ] at hh
    rw [hc] at hlt ⊢
    simp only [ne_eq] at hlt
    rw [ite_eq_left (by omega)]

end Cslib.CodingTheory.ReedMuller
