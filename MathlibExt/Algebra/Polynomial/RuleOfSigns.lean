/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.Parity
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Descartes' rule of signs: parity, and multiplication by `X + 1`

Mathlib's `Polynomial.roots_countP_pos_le_signVariations` bounds the number of positive roots of
a polynomial over a linearly ordered commutative ring, counted with multiplicity, by the number of
sign changes of its coefficients. This module adds the parity half of Descartes' rule of signs for
real polynomials, and the fact that multiplying by `X + 1` does not increase the number of sign
changes.

## Main results

* `Polynomial.even_signVariations_iff`: a nonzero polynomial over a linearly ordered ring has an
  even number of sign changes exactly when its leading and trailing coefficients have the same
  sign;
* `Polynomial.even_roots_countP_pos_iff`: a nonzero real polynomial has an even number of positive
  roots, counted with multiplicity, exactly when its leading and trailing coefficients have the
  same sign;
* `Polynomial.exists_signVariations_eq_roots_countP_pos_add_two_mul`: Descartes' rule of signs
  with parity, the number of sign changes of a nonzero real polynomial is the number of its
  positive roots counted with multiplicity plus an even number;
* `Polynomial.signVariations_X_add_one_mul_le`: multiplying a polynomial over a linearly ordered
  ring by `X + 1` does not increase the number of sign changes;
* `Polynomial.antitone_signVariations_X_add_one_pow_mul`: for a polynomial `P` over a linearly
  ordered ring, the number of sign changes of `(X + 1) ^ n * P` is non-increasing in `n`.

## Implementation notes

The parity of the number of sign changes follows from
`Polynomial.signVariations_eq_eraseLead_add_ite` by induction on the degree. The parity of the
number of positive roots follows by dividing out the positive roots one at a time, which flips the
sign of the trailing coefficient and keeps that of the leading one, down to a polynomial with no
positive root, whose leading and trailing coefficients have the same sign by the intermediate value
theorem. For the multiplication by `X + 1`, the coefficients of `(X + 1) * P` from the top are
`x₀ + x₁, x₁ + x₂, …, x_n + x_{n+1}, x_{n+1}` for the list `x = 0, a_n, …, a_0` of the coefficients
of `P` with a zero in front, and an induction along the list compares the sign changes of the two
lists after a common first entry.

## References

* M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation in
  deterministic and random games*, Dynamic Games and Applications 10 (2020) 641–663, Lemma 2.5 and
  Theorem 2.7 in the numbering of arXiv:1904.09805v2.
* M. Avendaño, *Descartes' rule of signs is exact!*, Journal of Algebra 324 (2010) 2884–2892, as
  credited there for Theorem 2.7.
-/

@[expose] public section

open Filter

namespace Polynomial

section Parity

-- Erasing the leading term keeps the trailing coefficient, unless nothing is left.
private theorem trailingCoeff_eraseLead_of_ne_zero {R : Type*} [Semiring R] {P : R[X]}
    (h : P.eraseLead ≠ 0) :
    P.eraseLead.trailingCoeff = P.trailingCoeff := by
  have hP : P ≠ 0 := fun h0 => h (by simp [h0])
  have hej : P.eraseLead.coeff P.eraseLead.natTrailingDegree ≠ 0 :=
    mt trailingCoeff_eq_zero.1 h
  have hjn : P.eraseLead.natTrailingDegree ≠ P.natDegree := by
    intro hjn
    apply hej
    rw [hjn]
    exact eraseLead_coeff_natDegree
  have hkn : P.natTrailingDegree ≠ P.natDegree := by
    intro hkn
    have hPj : P.coeff P.eraseLead.natTrailingDegree ≠ 0 := by
      rwa [eraseLead_coeff_of_ne _ hjn] at hej
    have h1 := natTrailingDegree_le_of_ne_zero hPj
    have h2 := natTrailingDegree_le_natDegree P.eraseLead
    have h3 : P.eraseLead.natDegree < P.natDegree := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h' | h'
      · exact h'
      · exact absurd h' h
    omega
  have hPk : P.coeff P.natTrailingDegree ≠ 0 := mt trailingCoeff_eq_zero.1 hP
  have hjk : P.eraseLead.natTrailingDegree ≤ P.natTrailingDegree := by
    apply natTrailingDegree_le_of_ne_zero
    rwa [eraseLead_coeff_of_ne _ hkn]
  have hkj : P.natTrailingDegree ≤ P.eraseLead.natTrailingDegree := by
    apply natTrailingDegree_le_of_ne_zero
    rwa [eraseLead_coeff_of_ne _ hjn] at hej
  have hjk' : P.eraseLead.natTrailingDegree = P.natTrailingDegree := le_antisymm hjk hkj
  rw [trailingCoeff, trailingCoeff, hjk', eraseLead_coeff_of_ne _ hkn]

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
-- The sign form of the parity of the sign changes.
private theorem sign_mul_sign_eq_neg_one_pow_signVariations {P : R[X]} (hP : P ≠ 0) :
    SignType.sign P.leadingCoeff * SignType.sign P.trailingCoeff =
      (-1) ^ P.signVariations := by
  generalize hn : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  have hl : SignType.sign P.leadingCoeff ≠ 0 := by simp [hP]
  rcases eq_or_ne P.eraseLead 0 with he | he
  · have hmono : P = monomial P.natDegree P.leadingCoeff := by
      simpa [he] using P.eraseLead_add_monomial_natDegree_leadingCoeff.symm
    have ht : P.trailingCoeff = P.leadingCoeff := by
      rw [trailingCoeff, hmono, natTrailingDegree_monomial (leadingCoeff_ne_zero.2 hP),
        coeff_monomial_same, ← hmono]
    rw [signVariations_eq_eraseLead_add_ite hP, he, ht]
    rcases (leadingCoeff_ne_zero.2 hP).lt_or_gt with h | h <;> simp [sign_neg, sign_pos, h]
  · have hlt : P.eraseLead.natDegree < n := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h' | h'
      · omega
      · exact absurd h' he
    have hih := ih _ hlt he rfl
    have hle : SignType.sign P.eraseLead.leadingCoeff ≠ 0 := by simp [he]
    rw [signVariations_eq_eraseLead_add_ite hP, pow_add, ← hih,
      trailingCoeff_eraseLead_of_ne_zero he]
    generalize SignType.sign P.leadingCoeff = σ at hl ⊢
    generalize SignType.sign P.eraseLead.leadingCoeff = ε at hle ⊢
    generalize SignType.sign P.trailingCoeff = τ
    revert hl hle
    cases σ <;> cases ε <;> cases τ <;> decide

-- In `SignType`, `(-1) ^ n = 1` exactly when `n` is even.
private theorem neg_one_pow_eq_one_iff_even' (n : ℕ) : ((-1 : SignType) ^ n = 1 ↔ Even n) :=
  neg_one_pow_eq_one_iff_even (by decide)

/-- **The parity of the number of sign changes.** For a nonzero polynomial `P` over a linearly
ordered ring, the number of sign changes of the coefficients of `P` is even exactly when the
leading and the trailing coefficient of `P`, its highest and its lowest nonzero coefficient, have
the same sign: `Even P.signVariations ↔ 0 < P.leadingCoeff * P.trailingCoeff`.

Source: derived here. -/
theorem even_signVariations_iff {P : R[X]} (hP : P ≠ 0) :
    Even P.signVariations ↔ 0 < P.leadingCoeff * P.trailingCoeff := by
  rw [← neg_one_pow_eq_one_iff_even', ← sign_mul_sign_eq_neg_one_pow_signVariations hP,
    ← sign_mul, sign_eq_one_iff]

end Parity

section RealRoots

-- A real polynomial whose leading and trailing coefficients have opposite signs has a positive
-- root, by the intermediate value theorem.
private theorem exists_pos_isRoot_of_leadingCoeff_mul_trailingCoeff_neg {P : ℝ[X]}
    (h : P.leadingCoeff * P.trailingCoeff < 0) : ∃ c : ℝ, 0 < c ∧ P.IsRoot c := by
  wlog hl : 0 < P.leadingCoeff generalizing P with H
  · have hl' : P.leadingCoeff < 0 := by
      rcases lt_trichotomy P.leadingCoeff 0 with h' | h' | h'
      · exact h'
      · rw [h', zero_mul] at h
        exact absurd h (lt_irrefl 0)
      · exact absurd h' hl
    obtain ⟨c, hc, hroot⟩ := H (P := -P)
      (by rw [leadingCoeff_neg, trailingCoeff_neg, neg_mul_neg]; exact h)
      (by rw [leadingCoeff_neg]; exact neg_pos.2 hl')
    exact ⟨c, hc, by simpa using hroot⟩
  have ht : P.trailingCoeff < 0 := by
    by_contra ht
    nlinarith [mul_nonneg hl.le (not_lt.1 ht)]
  set k := P.natTrailingDegree with hk
  obtain ⟨Q, hQ⟩ : X ^ k ∣ P :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hQ0 : Q.eval 0 = P.trailingCoeff := by
    rw [← coeff_zero_eq_eval_zero, trailingCoeff, ← hk, hQ, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self]
  have hlQ : Q.leadingCoeff = P.leadingCoeff := by
    rw [hQ, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
  have hdeg : 0 < Q.degree := by
    by_contra hd
    replace hd := not_lt.1 hd
    have h1 : Q.eval 0 = Q.leadingCoeff := by
      rw [leadingCoeff, natDegree_eq_zero_iff_degree_le_zero.2 hd, coeff_zero_eq_eval_zero]
    linarith
  have htend := tendsto_atTop_of_leadingCoeff_nonneg hdeg (hlQ ▸ hl.le)
  obtain ⟨T, hQT, hT⟩ :=
    ((htend.eventually (eventually_gt_atTop 0)).and (eventually_gt_atTop 0)).exists
  obtain ⟨c, ⟨hc0, -⟩, hc⟩ : ∃ c ∈ Set.Icc 0 T, Q.eval c = 0 :=
    intermediate_value_Icc hT.le Q.continuous.continuousOn ⟨by linarith, hQT.le⟩
  have hcpos : 0 < c := by
    rcases hc0.lt_or_eq with hc0 | hc0
    · exact hc0
    · rw [← hc0] at hc
      linarith
  exact ⟨c, hcpos, by rw [IsRoot, hQ, eval_mul, hc, mul_zero]⟩

-- The sign form of the parity of the positive roots.
private theorem sign_mul_sign_eq_neg_one_pow_roots_countP {P : ℝ[X]} (hP : P ≠ 0) :
    SignType.sign P.leadingCoeff * SignType.sign P.trailingCoeff =
      (-1) ^ P.roots.countP (0 < ·) := by
  generalize h : P.roots.countP (0 < ·) = n
  induction n generalizing P with
  | zero =>
    rw [pow_zero, ← sign_mul, sign_eq_one_iff]
    by_contra hneg
    have hne : P.leadingCoeff * P.trailingCoeff ≠ 0 :=
      mul_ne_zero (leadingCoeff_ne_zero.2 hP) (mt trailingCoeff_eq_zero.1 hP)
    obtain ⟨c, hc, hroot⟩ :=
      exists_pos_isRoot_of_leadingCoeff_mul_trailingCoeff_neg (lt_of_le_of_ne (not_lt.1 hneg) hne)
    have : 0 < P.roots.countP (0 < ·) := Multiset.countP_pos.2 ⟨c, (mem_roots hP).2 hroot, hc⟩
    rw [h] at this
    exact lt_irrefl 0 this
  | succ n ih =>
    obtain ⟨η, hη, hηpos⟩ : ∃ x ∈ P.roots, 0 < x :=
      Multiset.countP_pos.1 (by rw [h]; exact Nat.succ_pos n)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 (isRoot_of_mem_roots hη)
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    have hcount : Q.roots.countP (0 < ·) = n := by
      rw [roots_mul hP, roots_X_sub_C, Multiset.countP_add, ← Multiset.cons_zero,
        Multiset.countP_cons_of_pos _ hηpos, Multiset.countP_zero] at h
      omega
    have htX : (X - C η).trailingCoeff = -η := by
      rw [trailingCoeff, natTrailingDegree_eq_zero.2 (Or.inr (by simp [hηpos.ne']))]
      simp
    rw [leadingCoeff_mul, trailingCoeff_mul, leadingCoeff_X_sub_C, htX, one_mul, pow_succ,
      ← ih hQ hcount, sign_mul, Left.sign_neg, sign_pos hηpos]
    simp only [neg_mul, one_mul, mul_neg, mul_one]

/-- **The parity of the number of positive roots.** For a nonzero real polynomial `P`, the number
of positive roots of `P` counted with multiplicity is even exactly when the leading and the
trailing coefficient of `P`, its highest and its lowest nonzero coefficient, have the same sign:
`Even (P.roots.countP (0 < ·)) ↔ 0 < P.leadingCoeff * P.trailingCoeff`.

Source: derived here. -/
theorem even_roots_countP_pos_iff {P : ℝ[X]} (hP : P ≠ 0) :
    Even (P.roots.countP (0 < ·)) ↔ 0 < P.leadingCoeff * P.trailingCoeff := by
  rw [← neg_one_pow_eq_one_iff_even', ← sign_mul_sign_eq_neg_one_pow_roots_countP hP,
    ← sign_mul, sign_eq_one_iff]

/-- **Descartes' rule of signs with parity.** For a nonzero real polynomial `P`, the number of
sign changes of the coefficients of `P`, zero coefficients disregarded, equals the number of
positive roots of `P` counted with multiplicity plus an even number:
`P.signVariations = P.roots.countP (0 < ·) + 2 * m` for some natural number `m`.

Source: derived here. M. H. Duong and T. A. Han, *On equilibrium properties of the
replicator–mutator equation in deterministic and random games*, Dynamic Games and Applications 10
(2020) 641–663, Lemma 2.5 in the numbering of arXiv:1904.09805v2, state the rule in this form, as
Descartes' rule of signs, for the polynomial whose positive roots count the equilibria of the
replicator–mutator dynamics. -/
theorem exists_signVariations_eq_roots_countP_pos_add_two_mul {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ m : ℕ, P.signVariations = P.roots.countP (0 < ·) + 2 * m := by
  have hle := roots_countP_pos_le_signVariations P
  have hpar : Even P.signVariations ↔ Even (P.roots.countP (0 < ·)) :=
    (even_signVariations_iff hP).trans (even_roots_countP_pos_iff hP).symm
  obtain ⟨m, hm⟩ := (Nat.even_sub hle).2 hpar
  exact ⟨m, by omega⟩

end RealRoots

section XAddOne

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

-- The sign of a sum of two nonzero elements with a nonzero sum.
private theorem sign_add_of_ne_zero {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    (SignType.sign x = SignType.sign y → SignType.sign (x + y) = SignType.sign x) ∧
      (SignType.sign (x + y) = SignType.sign x ∨ SignType.sign (x + y) = SignType.sign y) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rcases hxy.lt_or_gt with hs | hs
    · simp only [sign_neg, hx, hy, hs]
      decide
    · exact absurd hs (lt_asymm (add_neg hx hy))
  · rcases hxy.lt_or_gt with hs | hs <;> simp only [sign_neg, sign_pos, hx, hy, hs] <;> decide
  · rcases hxy.lt_or_gt with hs | hs <;> simp only [sign_neg, sign_pos, hx, hy, hs] <;> decide
  · rcases hxy.lt_or_gt with hs | hs
    · exact absurd hs (lt_asymm (add_pos hx hy))
    · simp only [sign_pos, hx, hy, hs]
      decide

-- One step of the comparison of sign changes along the coefficient lists, after a common first
-- entry `s`.
private theorem signVariations_cons_add_le (s x₀ x₁ : R) (T L : List R)
    (ih : ∀ s' : R, (s' :: T).signVariations ≤ (s' :: x₁ :: L).signVariations) :
    (s :: (x₀ + x₁) :: T).signVariations ≤ (s :: x₀ :: x₁ :: L).signVariations := by
  by_cases h0 : x₀ = 0
  · subst h0
    rw [zero_add, List.signVariations_cons_zero_cons]
    by_cases h1 : x₁ = 0
    · subst h1
      simpa only [List.signVariations_cons_zero_cons] using ih s
    · have hx : (x₁ :: T).signVariations ≤ (x₁ :: L).signVariations := by
        have := ih x₁
        rwa [List.signVariations_cons_cons_of_ne_zero _ h1 h1, ite_eq_left rfl, add_zero] at this
      by_cases hs : s = 0
      · subst hs
        simpa only [List.signVariations_zero_cons] using hx
      · rw [List.signVariations_cons_cons_of_ne_zero _ hs h1,
          List.signVariations_cons_cons_of_ne_zero _ hs h1]
        omega
  · by_cases hu : x₀ + x₁ = 0
    · have hx₁ : x₁ = -x₀ := eq_neg_of_add_eq_zero_right hu
      have h1 : x₁ ≠ 0 := by rw [hx₁]; exact neg_ne_zero.2 h0
      have hsgn : SignType.sign x₀ ≠ SignType.sign x₁ := by
        rw [hx₁, Left.sign_neg]
        rcases Ne.lt_or_gt h0 with h | h <;> simp [sign_neg, sign_pos, h]
      rw [hu, List.signVariations_cons_zero_cons]
      refine (ih s).trans ?_
      have hV : (x₀ :: x₁ :: L).signVariations = (x₁ :: L).signVariations + 1 := by
        rw [List.signVariations_cons_cons_of_ne_zero _ h0 h1, ite_eq_right hsgn]
      by_cases hs : s = 0
      · subst hs
        simp only [List.signVariations_zero_cons]
        omega
      · rw [List.signVariations_cons_cons_of_ne_zero _ hs h1,
          List.signVariations_cons_cons_of_ne_zero _ hs h0, hV]
        split_ifs <;> omega
    · have hih := ih (x₀ + x₁)
      by_cases h1 : x₁ = 0
      · subst h1
        simp only [add_zero] at hih ⊢
        by_cases hs : s = 0
        · subst hs
          simpa only [List.signVariations_zero_cons] using hih
        · rw [List.signVariations_cons_cons_of_ne_zero _ hs h0,
            List.signVariations_cons_cons_of_ne_zero _ hs h0]
          omega
      · rw [List.signVariations_cons_cons_of_ne_zero _ hu h1] at hih
        have hV := List.signVariations_cons_cons_of_ne_zero L h0 h1
        obtain ⟨hsame, hor⟩ := sign_add_of_ne_zero h0 h1 hu
        by_cases hs : s = 0
        · subst hs
          simp only [List.signVariations_zero_cons]
          rw [hV]
          by_cases he : SignType.sign x₀ = SignType.sign x₁
          · rw [hsame he, ite_eq_left he] at hih
            rw [ite_eq_left he]
            exact hih
          · rw [ite_eq_right he]
            split_ifs at hih <;> omega
        · rw [List.signVariations_cons_cons_of_ne_zero _ hs hu,
            List.signVariations_cons_cons_of_ne_zero _ hs h0, hV]
          by_cases he : SignType.sign x₀ = SignType.sign x₁
          · rw [hsame he, ite_eq_left he] at hih ⊢
            omega
          · rw [ite_eq_right he]
            rcases hor with ho | ho
            · rw [ho, ite_eq_right he] at hih
              rw [ho]
              omega
            · rw [ho, ite_eq_left rfl] at hih
              split_ifs <;> omega

-- The comparison along the coefficient lists, read from the top, for `d i = c i + c (i - 1)`.
private theorem signVariations_cons_map_range_le (c d : ℕ → R) (hd0 : d 0 = c 0)
    (hd : ∀ i, d (i + 1) = c (i + 1) + c i) :
    ∀ (N : ℕ) (s : R), (s :: (List.range N).reverse.map d).signVariations ≤
      (s :: (List.range N).reverse.map c).signVariations
  | 0, s => le_rfl
  | 1, s => by simp [hd0]
  | N + 2, s => by
    have hrange : ∀ (f : ℕ → R) (M : ℕ),
        (List.range (M + 1)).reverse.map f = f M :: (List.range M).reverse.map f := by
      intro f M
      simp [List.range_succ]
    rw [hrange d (N + 1), hrange c (N + 1), hrange c N, hd N]
    refine signVariations_cons_add_le s (c (N + 1)) (c N) _ _ fun s' => ?_
    have := signVariations_cons_map_range_le c d hd0 hd (N + 1) s'
    rwa [hrange c N] at this

/-- **Multiplying by `X + 1` does not increase the number of sign changes.** For a polynomial `P`
over a linearly ordered ring, the coefficients of `(X + 1) * P` have at most as many sign changes
as those of `P`, zero coefficients disregarded: `((X + 1) * P).signVariations ≤ P.signVariations`.

Source: derived here. It is the step behind the monotonicity in M. H. Duong and T. A. Han, *On
equilibrium properties of the replicator–mutator equation in deterministic and random games*,
Dynamic Games and Applications 10 (2020) 641–663, Theorem 2.7(ii) in the numbering of
arXiv:1904.09805v2, which states that the number of sign changes of `(X + 1) ^ n * P` is monotone
decreasing in `n` for a nonzero real polynomial `P` and credits M. Avendaño, *Descartes' rule of
signs is exact!*, Journal of Algebra 324 (2010) 2884–2892, for it. -/
theorem signVariations_X_add_one_mul_le (P : R[X]) :
    ((X + 1) * P).signVariations ≤ P.signVariations := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hmonic : (X + 1 : R[X]).Monic := by simpa using monic_X_add_C (1 : R)
  have hdeg1 : (X + 1 : R[X]).natDegree = 1 := by simp
  have hXP : (X + 1) * P ≠ 0 := hmonic.mul_right_ne_zero hP
  have hdeg : ((X + 1) * P).natDegree = P.natDegree + 1 := by
    rw [hmonic.natDegree_mul' hP, hdeg1, add_comm]
  have hcoeff0 : ((X + 1) * P).coeff 0 = P.coeff 0 := by simp [add_mul]
  have hcoeff : ∀ i, ((X + 1) * P).coeff (i + 1) = P.coeff (i + 1) + P.coeff i := by
    intro i
    simp [add_mul, coeff_X_mul, add_comm]
  have key := signVariations_cons_map_range_le P.coeff ((X + 1) * P).coeff hcoeff0 hcoeff
    (P.natDegree + 1 + 1) 0
  rw [List.signVariations_zero_cons, List.signVariations_zero_cons] at key
  rw [signVariations, signVariations, coeffList_of_ne_zero hXP, coeffList_of_ne_zero hP, hdeg]
  refine key.trans (le_of_eq ?_)
  have hrange : (List.range (P.natDegree + 1 + 1)).reverse.map P.coeff =
      P.coeff (P.natDegree + 1) :: (List.range (P.natDegree + 1)).reverse.map P.coeff := by
    simp [List.range_succ]
  rw [hrange, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), List.signVariations_zero_cons]

/-- **The sign changes of `(X + 1) ^ n * P` are non-increasing in `n`.** For a polynomial `P`
over a linearly ordered ring, `n ↦ ((X + 1) ^ n * P).signVariations` is antitone.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation
in deterministic and random games*, Dynamic Games and Applications 10 (2020) 641–663,
Theorem 2.7(ii) in the numbering of arXiv:1904.09805v2, which states that this sequence is
monotone decreasing for a nonzero real polynomial `P` and credits M. Avendaño, *Descartes' rule of
signs is exact!*, Journal of Algebra 324 (2010) 2884–2892, for it; the proof is derived here. -/
theorem antitone_signVariations_X_add_one_pow_mul (P : R[X]) :
    Antitone fun n : ℕ => (((X : R[X]) + 1) ^ n * P).signVariations :=
  antitone_nat_of_succ_le fun n => by
    rw [pow_succ', mul_assoc]
    exact signVariations_X_add_one_mul_le _

end XAddOne

end Polynomial
