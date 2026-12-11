/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Tactic

/-!
# A sharp leading-monomial bound on a rectangular grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §2.5, Problem 2.1, pp. 40–41. The source bounds the zero probability using
total degree and a single uniform sampling set. The rectangular, exponent-sensitive support
estimate and its explicit attainment are proved here.
-/

open Fin Finset Fintype MvPolynomial

namespace MathlibExt.PolynomialGridFootprint

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Exponent vector from successive leading coefficients.** Regard a polynomial in $n+1$
ordered variables as univariate in the first one. Record its natural degree, then recurse
on its leading coefficient in the remaining variables. At zero variables the vector is empty.
Only for a nonzero polynomial do we claim that this selects a supported monomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.1, pp. 40–41, asks for the total-degree bound. This ordered exponent keeps
information lost when the induction retains only total degree. -/
public noncomputable def lead : {n : ℕ} → MvPolynomial (Fin n) R → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n + 1, p => let Q := finSuccEquiv R n p; Fin.cons Q.natDegree (lead Q.leadingCoeff)

/-- **Nonzero grid evaluations.** On a finite product of node sets $S_i$ in a commutative
ring, count each tuple once when formal evaluation of $p$ on it is nonzero. The ring itself
need not be finite, and an empty axis makes the grid empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, samples coordinates independently from a common set. Here a count on
arbitrary rectangular grids replaces probability notation. -/
@[expose] public noncomputable def hits [DecidableEq R] (p : MvPolynomial (Fin n) R)
    (S : Fin n → Finset R) := (piFinset S).filter fun x ↦ eval x p ≠ 0

private theorem lead_mem {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) :
    ∃ e ∈ p.support, ∀ i, e i = lead p i := by
  induction n with
  | zero => obtain ⟨e, he⟩ := support_nonempty.mpr hp; exact ⟨e, he, fun i ↦ i.elim0⟩
  | succ n ih =>
    let Q := finSuccEquiv R n p
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
    obtain ⟨d, hd, he⟩ := ih (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    refine ⟨Finsupp.cons Q.natDegree d, mem_support_coeff_finSuccEquiv.mp hd, ?_⟩
    exact Fin.cases (by simp [lead, Q]) (fun i ↦ by simp [lead, Q, he])

private theorem slices [DecidableEq R] (p : MvPolynomial (Fin (n + 1)) R)
    (S : Fin (n + 1) → Finset R) :
    (hits p S).card = ∑ y ∈ piFinset (Fin.tail S),
      ((S 0).filter fun a ↦ eval (Fin.cons a y) p ≠ 0).card := by
  classical
  have hS : piFinset S = ((S 0) ×ˢ piFinset (Fin.tail S)).map (Fin.consEquiv _).toEmbedding := by
    simpa using filter_piFinset_eq_map_consEquiv S (fun _ ↦ True)
  rw [hits, card_filter, hS, sum_map, sum_product, sum_comm]
  apply Finset.sum_congr rfl; intro y _; rw [card_filter]; rfl

private theorem good_slice [IsDomain R] [DecidableEq R] (p : MvPolynomial (Fin (n + 1)) R)
    (U : Finset R) (y : Fin n → R) (hy : eval y ((finSuccEquiv R n p).leadingCoeff) ≠ 0) :
    U.card - (finSuccEquiv R n p).natDegree ≤
      (U.filter fun a ↦ eval (Fin.cons a y) p ≠ 0).card := by
  classical
  let Q := finSuccEquiv R n p
  let f := Q.map (eval y)
  have hd : f.natDegree = Q.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hy
  have hf : f ≠ 0 := by
    intro h
    have hc : f.coeff Q.natDegree = (eval y) (Q.coeff Q.natDegree) := Polynomial.coeff_map ..
    rw [h, Polynomial.coeff_zero] at hc; exact hy hc.symm
  have hzero : (U.filter fun a ↦ eval (Fin.cons a y) p = 0) ⊆ f.roots.toFinset := by
    intro a ha; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr
      (by change f.eval a = 0; simpa only [eval_eq_eval_mv_eval'] using (mem_filter.mp ha).2))
  have hc := (card_le_card hzero).trans (f.roots.toFinset_card_le.trans f.card_roots')
  have split := card_filter_add_card_filter_not (s := U) (fun a ↦ eval (Fin.cons a y) p = 0)
  change _ + (U.filter fun a ↦ eval (Fin.cons a y) p ≠ 0).card = U.card at split
  rw [hd] at hc; change U.card - Q.natDegree ≤ _; omega

/-- **Rectangular grid footprint.** For a nonzero polynomial over an integral domain, use
its recursively selected leading exponent $e$. At least $\prod_i\max(0,|S_i|-e_i)$ tuples
of any finite rectangular grid have nonzero evaluation. Empty node sets are allowed, and a
coordinate bound exceeding the axis size gives the trivial lower bound zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, states a common-grid total-degree estimate; Problem 2.1, pp. 40–41, asks
for its proof. This multiplicative refinement counts the surviving fibers of the successive
leading coefficients. -/
public theorem footprint [IsDomain R] [DecidableEq R] (p : MvPolynomial (Fin n) R) (hp : p ≠ 0)
    (S : Fin n → Finset R) : (∏ i, ((S i).card - lead p i)) ≤ (hits p S).card := by
  classical
  induction n with
  | zero => rw [p.eq_C_of_isEmpty] at hp ⊢; simp [hits, C_ne_zero.mp hp]
  | succ n ih =>
    let Q := finSuccEquiv R n p
    let c := Q.leadingCoeff
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have ht := ih c hc (Fin.tail S)
    rw [Fin.prod_univ_succ, slices]; simp only [lead, cons_zero, cons_succ]
    change ((S 0).card - Q.natDegree) * _ ≤ _
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    let v (y : Fin n → R) := ((S 0).filter fun a ↦ eval (Fin.cons a y) p ≠ 0).card
    calc _ = ∑ _y ∈ hits c (Fin.tail S), ((S 0).card - Q.natDegree) := by simp [mul_comm]
         _ ≤ ∑ y ∈ hits c (Fin.tail S), v y :=
           sum_le_sum fun y hy ↦ good_slice p _ y (mem_filter.mp hy).2
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ Nat.zero_le _)

/-- **Coordinate-root product.** Given finite sets $T_i$ in a commutative ring, take the
product of $X_i-a$ over axes $i$ and all $a∈T_i$. An empty factor list contributes one.
For sharpness the sets $T_i$ will be chosen inside the corresponding grid axes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, gives a zero bound. This explicit product is used here to attain the
rectangular nonzero count for prescribed leading exponents. -/
@[expose] public noncomputable def factors (T : Fin n → Finset R) : MvPolynomial (Fin n) R :=
  ∏ i, ∏ a ∈ T i, (X i - C a)

private theorem factors_split (T : Fin (n + 1) → Finset R) :
    finSuccEquiv R n (factors T) =
      (∏ a ∈ T 0, (Polynomial.X - Polynomial.C (C a))) * Polynomial.C (factors (Fin.tail T)) := by
  have hC (a : R) : finSuccEquiv R n (C a) = Polynomial.C (C a) := by
    rw [finSuccEquiv_apply]; simp
  unfold factors; rw [Fin.prod_univ_succ]; simp only [map_mul, map_prod, map_sub,
    finSuccEquiv_X_zero, finSuccEquiv_X_succ, hC, Fin.tail]

/-- **Leading exponent of the attaining polynomial.** Over an integral domain the
coordinate-root product is nonzero, and its recursively selected exponent on each axis is
exactly the number of chosen roots on that axis, regardless of their values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.1, pp. 40–41, asks for the common-grid bound. The leading coefficients and
exponents of this family of witnesses are calculated here. -/
public theorem factors_lead [IsDomain R] (T : Fin n → Finset R) :
    factors T ≠ 0 ∧ ∀ i, lead (factors T) i = (T i).card := by
  induction n with
  | zero => exact ⟨by simp [factors], fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨hn, he⟩ := ih (Fin.tail T)
    let U : Polynomial (MvPolynomial (Fin n) R) := ∏ a ∈ T 0, (Polynomial.X - Polynomial.C (C a))
    have hm : U.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _
    have hdeg : U.natDegree = (T 0).card := by
      dsimp only [U]
      rw [Polynomial.natDegree_prod _ _ fun a _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]; simp
    have hh := factors_split T
    change finSuccEquiv R n (factors T) = U * Polynomial.C (factors (Fin.tail T)) at hh
    refine ⟨fun hz ↦ ?_, ?_⟩
    · rw [hz, map_zero] at hh
      exact (mul_ne_zero hm.ne_zero (Polynomial.C_ne_zero.mpr hn)) hh.symm
    · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [lead, hh, hdeg, Polynomial.natDegree_mul_C hn]
      · simpa [lead, hh, Polynomial.leadingCoeff_mul, hm.leadingCoeff, Fin.tail] using he j

/-- **Exact set and count of nonzeros for coordinate roots.** Over an integral domain, if
$T_i⊆S_i$ on every axis then the nonzero grid tuples of the product are *exactly* the grid
with the selected roots removed coordinatewise. Its count is the product of the differences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, bounds the zero probability. The exact set of evaluations for these
rectangular sharpness witnesses is computed here. -/
public theorem factors_hits [IsDomain R] [DecidableEq R] (S T : Fin n → Finset R)
    (h : ∀ i, T i ⊆ S i) : hits (factors T) S = piFinset (fun i ↦ S i \ T i) ∧
      (hits (factors T) S).card = ∏ i, ((S i).card - (T i).card) := by
  have hv (x : Fin n → R) : eval x (factors T) ≠ 0 ↔ ∀ i, x i ∉ T i := by
    simp only [factors, map_prod, map_sub, eval_X, eval_C, prod_ne_zero_iff, mem_univ,
      forall_const, sub_ne_zero]
    exact forall_congr' fun i ↦ ⟨fun hh hx ↦ hh _ hx rfl, fun hh a ha e ↦ hh (e ▸ ha)⟩
  have eqn : hits (factors T) S = piFinset (fun i ↦ S i \ T i) := by
    ext x; simp [hits, Fintype.mem_piFinset, hv, forall_and]
  exact ⟨eqn, by rw [eqn, Fintype.card_piFinset]; simp [card_sdiff_of_subset, h]⟩

/-- **The rectangular footprint is sharp at every admissible exponent.** For any finite
grid over an integral domain and any nonnegative $e_i≤|S_i|$, choose $e_i$ roots per axis.
Their product has precisely the requested leading exponent and exactly the predicted number
of nonzero grid values. Equality $e_i=|S_i|$ is allowed: the formal polynomial need not
vanish identically even when all of its grid evaluations do.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4 and §2.5, Problem 2.1, pp. 14, 40–41, concern a common-grid total-degree bound.
This exact extremal construction is proved here. -/
public theorem sharp [IsDomain R] [DecidableEq R] (S : Fin n → Finset R) (e : Fin n → ℕ)
    (h : ∀ i, e i ≤ (S i).card) : ∃ p : MvPolynomial (Fin n) R,
    p ≠ 0 ∧ lead p = e ∧ (hits p S).card = ∏ i, ((S i).card - e i) := by
  choose T hT hc using fun i ↦ exists_subset_card_eq (h i)
  exact ⟨factors T, (factors_lead T).1, funext fun i ↦ ((factors_lead T).2 i).trans (hc i),
    by simpa only [hc] using (factors_hits S T hT).2⟩

/-- **The leading chain selects a genuine monomial.** For any nonzero formal polynomial in
$n$ variables over a commutative ring, its support contains an exponent agreeing with the
recursive vector on all axes. Consequently the sum of that vector is at most the total degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, uses total degree. Here the monomial witness relates the successive
degrees in the rectangular estimate to that quantity. -/
public theorem supported {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) :
    (∃ e ∈ p.support, ∀ i, e i = lead p i) ∧ (∑ i, lead p i) ≤ p.totalDegree := by
  obtain ⟨e, he, h⟩ := lead_mem hp
  refine ⟨⟨e, he, h⟩, ?_⟩
  simpa only [Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl), h] using le_totalDegree he

/-- **Lexicographic maximality in the support.** Over a commutative ring, if a supported
exponent $a$ agrees with the leading chain on each axis before $i$, then $a_i≤e_i$. Thus
at the first discrepancy it is strictly smaller. Axes are compared in increasing index order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.1, pp. 40–41, asks for an induction on the number of variables. Here the
recursive chain is identified with ordered lexicographic priority. -/
public theorem lex_max {p : MvPolynomial (Fin n) R} {a : Fin n →₀ ℕ} (ha : a ∈ p.support)
    (i : Fin n) (h : ∀ j < i, a j = lead p j) : a i ≤ lead p i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    let Q := finSuccEquiv R n p
    revert h; refine Fin.cases ?_ (fun k ↦ ?_) i
    · intro _; simpa [lead, natDegree_finSuccEquiv] using monomial_le_degreeOf 0 ha
    · intro hh
      have head : a 0 = Q.natDegree := hh 0 (by simp)
      have ht : a.tail ∈ Q.leadingCoeff.support := by
        rw [← Polynomial.coeff_natDegree, ← head]
        exact mem_support_coeff_finSuccEquiv.mpr (by simpa using ha)
      apply ih ht k; intro j hj; exact hh j.succ (Fin.succ_lt_succ_iff.mpr hj)

private theorem prod_complement {α : Type*} (s : Finset α) (t : α → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hu : ∀ i ∈ s, t i ≤ 1) : 1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hl := ih (fun i hi ↦ ht i (mem_insert_of_mem hi)) (fun i hi ↦ hu i (mem_insert_of_mem hi))
    have ha0 := ht a (mem_insert_self ..); have ha1 := hu a (mem_insert_self ..)
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha1),
      mul_nonneg ha0 (sum_nonneg (fun i hi ↦ ht i (mem_insert_of_mem hi)))]

/-- **Recovery of the common-grid total-degree bound.** Draw each coordinate independently
and uniformly from a nonempty finite set $S$ in an integral domain. For a nonzero polynomial
$p$ the fraction of grid zeros is at most $\deg(p)/|S|$. The intermediate product bound can
be strictly better when the leading monomial uses multiple variables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, states this final common-grid inequality; §2.5, Problem 2.1, pp. 40–41,
asks for its proof. Here it is derived from the footprint. -/
public theorem common_grid [IsDomain R] [DecidableEq R] (p : MvPolynomial (Fin n) R) (hp : p ≠ 0)
    (S : Finset R) (hS : S.Nonempty) :
    let G := piFinset fun _ : Fin n ↦ S
    ((G.filter fun x ↦ eval x p = 0).card : ℝ) / G.card ≤ p.totalDegree / S.card := by
  intro G
  let e := lead p
  let H := hits p (fun _ ↦ S)
  have htot : G.card = S.card ^ n := by simp [G, card_piFinset]
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have size : (0 : ℝ) < G.card := by rw [htot, Nat.cast_pow]; positivity
  have split : (G.filter fun x ↦ eval x p = 0).card + H.card = G.card :=
    card_filter_add_card_filter_not (s := G) (fun x ↦ eval x p = 0)
  have hd := (supported hp).2
  by_cases h : ∀ i, e i ≤ S.card
  · have b := prod_complement univ (fun i ↦ (e i : ℝ) / S.card) (fun _ _ ↦ by positivity)
      (fun i _ ↦ (div_le_one hpos).mpr (by exact_mod_cast h i))
    have he (i) : 1 - (e i : ℝ) / S.card = ((S.card - e i : ℕ) : ℝ) / S.card := by
      rw [Nat.cast_sub (h i), sub_div, div_self hpos.ne']
    simp_rw [he] at b
    rw [prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin, ← sum_div, ← Nat.cast_sum,
      ← Nat.cast_prod, ← Nat.cast_pow, ← htot] at b
    have hf : ((∏ i, (S.card - e i) : ℕ) : ℝ) ≤ H.card := by
      exact_mod_cast footprint p hp (fun _ ↦ S)
    have hs : ((G.filter fun x ↦ eval x p = 0).card : ℝ) + H.card = G.card := by
      exact_mod_cast split
    have hl := b.trans (div_le_div_of_nonneg_right hf size.le)
    have hh : ((∑ i, e i : ℕ) : ℝ) / S.card ≤ p.totalDegree / S.card := by gcongr
    apply le_trans _ hh; rw [le_div_iff₀ size] at hl; rw [div_le_iff₀ size]; nlinarith
  · push Not at h; obtain ⟨i, hi⟩ := h
    have he : S.card ≤ p.totalDegree := hi.le.trans ((single_le_sum (f := e)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hd)
    exact ((div_le_one size).mpr (by exact_mod_cast card_le_card (filter_subset ..))).trans
      ((le_div_iff₀ hpos).mpr (by
        simpa using (show (S.card : ℝ) ≤ p.totalDegree by exact_mod_cast he)))

/-- **Uniform-grid detection probability.** Pick each coordinate independently and uniformly
from its nonempty finite set $S_i$ in an integral domain. For a nonzero polynomial $p$ with
leading exponents $e_i≤|S_i|$, its probability of evaluating nonzero is at least the product
of $1-e_i/|S_i|$. These are counts divided by the number of distinct grid tuples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, bounds the zero probability on a common grid. The rectangular product
lower bound for detection is obtained here from cardinalities. -/
public theorem detection [IsDomain R] [DecidableEq R] (p : MvPolynomial (Fin n) R) (hp : p ≠ 0)
    (S : Fin n → Finset R) (hs : ∀ i, (S i).Nonempty) (h : ∀ i, lead p i ≤ (S i).card) :
    (∏ i, (1 - (lead p i : ℝ) / (S i).card)) ≤ (hits p S).card / ((piFinset S).card : ℝ) := by
  have he (i) : 1 - (lead p i : ℝ) / (S i).card =
      (((S i).card - lead p i : ℕ) : ℝ) / (S i).card := by
    rw [Nat.cast_sub (h i), sub_div, div_self (by exact_mod_cast (card_pos.mpr (hs i)).ne')]
  simp_rw [he]; rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, card_piFinset]
  exact div_le_div_of_nonneg_right (by exact_mod_cast footprint p hp S) (by positivity)

end MathlibExt.PolynomialGridFootprint
