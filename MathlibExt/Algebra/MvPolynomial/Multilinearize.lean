/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import MathlibExt.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Ideal.Operations

/-!
# Multilinearization of multivariate polynomials

Multilinearization replaces positive exponents by one and adds the coefficients of
monomials that become equal. It is additive, neither increases total degree nor increases
the number of monomials, and keeps the values on the Boolean cube. Over a commutative ring
it preserves the residue class modulo the equations `X i ^ 2 - X i`. Over an integral domain,
a polynomial of degree at most one in each variable is determined by its values on the
Boolean cube.
-/

@[expose] public section

namespace MvPolynomial

open scoped BigOperators

variable {R σ : Type*}

/-- Read Boolean values as zero and one in the coefficient type. -/
def bit (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Replace every positive exponent by `1`, retaining the support of the monomial. -/
noncomputable def squarefreeExponent (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m.mapRange (fun n => min n 1) (by simp)

section CommSemiring

variable [CommSemiring R]

/-- Clip exponents at `1` and collect the coefficients of the resulting monomials. -/
noncomputable def multilinearize (f : MvPolynomial σ R) : MvPolynomial σ R :=
  AddMonoidAlgebra.mapDomain squarefreeExponent f

@[simp] theorem multilinearize_monomial (m : σ →₀ ℕ) (a : R) :
    multilinearize (monomial m a) = monomial (squarefreeExponent m) a :=
  AddMonoidAlgebra.mapDomain_single

@[simp] theorem multilinearize_add (f g : MvPolynomial σ R) :
    multilinearize (f + g) = multilinearize f + multilinearize g :=
  AddMonoidAlgebra.mapDomain_add _ f g

@[simp] theorem multilinearize_zero : multilinearize (0 : MvPolynomial σ R) = 0 :=
  AddMonoidAlgebra.mapDomain_zero _

@[simp] theorem multilinearize_one : multilinearize (1 : MvPolynomial σ R) = 1 := by
  rw [one_def, multilinearize_monomial]
  simp [squarefreeExponent]

/-- Every positive power of one variable has the same multilinearization. -/
@[simp] theorem multilinearize_X_pow_succ (i : σ) (n : ℕ) :
    multilinearize ((X i : MvPolynomial σ R) ^ (n + 1)) = X i := by
  rw [X_pow_eq_monomial, multilinearize_monomial]
  have h : squarefreeExponent (Finsupp.single i (n + 1)) = Finsupp.single i 1 := by
    classical
    ext j
    by_cases e : i = j <;> simp [squarefreeExponent, e]
  rw [h, ← X_pow_eq_monomial, pow_one]

@[simp] theorem multilinearize_X (i : σ) : multilinearize (X i : MvPolynomial σ R) = X i := by
  simpa only [Nat.zero_add, pow_one] using (multilinearize_X_pow_succ (R := R) i 0)

private theorem multilinearize_as_sum (f : MvPolynomial σ R) :
    multilinearize f = ∑ m ∈ f.support, monomial (squarefreeExponent m) (f.coeff m) := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [multilinearize, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapDomain_apply, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rfl

private theorem support_multilinearize_subset [DecidableEq σ] (f : MvPolynomial σ R) :
    (multilinearize f).support ⊆ f.support.image squarefreeExponent := by
  classical
  intro e he
  by_contra h
  apply mem_support_iff.mp he
  rw [multilinearize_as_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hne : squarefreeExponent m ≠ e := fun heq => h (Finset.mem_image.mpr ⟨m, hm, heq⟩)
  simp [coeff_monomial, hne]

/-- Every monomial retained after multilinearization is squarefree. -/
theorem exponent_le_one_of_mem_multilinearize_support {f : MvPolynomial σ R} {m : σ →₀ ℕ}
    (hm : m ∈ (multilinearize f).support) (i : σ) : m i ≤ 1 := by
  classical
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (support_multilinearize_subset f hm)
  exact min_le_right _ _

/-- Clipping exponents and collecting terms cannot increase the number of monomials. -/
theorem card_support_multilinearize_le (f : MvPolynomial σ R) :
    (multilinearize f).support.card ≤ f.support.card := by
  classical
  exact (Finset.card_le_card (support_multilinearize_subset f)).trans Finset.card_image_le

/-- Clipping exponents and collecting terms cannot increase total degree. -/
theorem totalDegree_multilinearize_le (f : MvPolynomial σ R) :
    (multilinearize f).totalDegree ≤ f.totalDegree := by
  classical
  rw [multilinearize_as_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  refine (totalDegree_monomial_le _ _).trans (?_ : (squarefreeExponent m).sum (fun _ => id) ≤
    f.totalDegree)
  apply le_trans _ (le_totalDegree hm)
  rw [squarefreeExponent, Finsupp.sum_mapRange_index (fun _ => rfl)]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

/-- **Multilinearization keeps the values on the Boolean cube.** For a polynomial $f$ over a
commutative semiring $R$, its multilinearization $\tilde f$ (`multilinearize f`, in which every
positive exponent becomes $1$) satisfies $\tilde f(\rho) = f(\rho)$ at every point
$\rho \in \{0, 1\}^\sigma$, given as `ρ : σ → Bool` with coordinates read in $R$ through `bit`. -/
theorem eval_multilinearize (ρ : σ → Bool) (f : MvPolynomial σ R) :
    eval (fun i => bit R (ρ i)) (multilinearize f) = eval (fun i => bit R (ρ i)) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [multilinearize_monomial, eval_monomial, eval_monomial, squarefreeExponent,
      Finsupp.prod_mapRange_index (fun _ => pow_zero _)]
    congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    have hm : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [Nat.min_eq_right (Nat.one_le_iff_ne_zero.mpr hm), pow_one]
    cases ρ i <;> simp [bit, hm]
  | add p q hp hq => rw [multilinearize_add, map_add, map_add, hp, hq]

end CommSemiring

section CommRing

variable [CommRing R]

@[simp] theorem multilinearize_sub (f g : MvPolynomial σ R) :
    multilinearize (f - g) = multilinearize f - multilinearize g := by
  apply eq_sub_of_add_eq
  rw [← multilinearize_add, sub_add_cancel]

/-- The equation expressing that variable `i` is Boolean. -/
noncomputable def booleanAxiom (R : Type*) [CommRing R] (i : σ) : MvPolynomial σ R :=
  X i ^ 2 - X i

@[simp] theorem eval_booleanAxiom (ρ : σ → Bool) (i : σ) :
    eval (fun k => bit R (ρ k)) (booleanAxiom R i) = 0 := by
  cases h : ρ i <;> simp [booleanAxiom, bit, h]

theorem totalDegree_booleanAxiom_le (i : σ) : (booleanAxiom R i).totalDegree ≤ 2 := by
  have hX : (X i : MvPolynomial σ R).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ 2).trans ?_) (hX.trans ?_)) <;>
    omega

theorem booleanAxiom_mul_mem_restrictTotalDegree {d : ℕ} (i : σ) {r : MvPolynomial σ R}
    (h : r.totalDegree + 2 ≤ d) : booleanAxiom R i * r ∈ restrictTotalDegree σ R d :=
  mul_mem_restrictTotalDegree (by have := totalDegree_booleanAxiom_le (R := R) i; omega)

/-- The ideal generated by the Boolean equations. -/
noncomputable def booleanIdeal (R σ : Type*) [CommRing R] : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range (booleanAxiom R : σ → MvPolynomial σ R))

/-- The Boolean axioms vanish in the quotient. -/
@[simp] theorem quotient_mk_booleanAxiom (i : σ) :
    Ideal.Quotient.mk (booleanIdeal R σ) (booleanAxiom R i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self (f := booleanAxiom R))

private theorem pow_min_one {S : Type*} [Monoid S] {x : S} (hx : IsIdempotentElem x) (n : ℕ) :
    x ^ min n 1 = x ^ n := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le n)), pow_one, hx.pow_succ_eq n]

/-- Multilinearization preserves the polynomial's class in the Boolean quotient. -/
theorem quotient_mk_multilinearize (f : MvPolynomial σ R) :
    Ideal.Quotient.mk (booleanIdeal R σ) (multilinearize f) =
      Ideal.Quotient.mk (booleanIdeal R σ) f := by
  classical
  let q := Ideal.Quotient.mk (booleanIdeal R σ)
  have hx (i : σ) : IsIdempotentElem (q (X i)) := by
    simpa only [q, booleanAxiom, IsIdempotentElem, pow_two, map_sub, map_mul, sub_eq_zero] using
      (quotient_mk_booleanAxiom (R := R) i)
  change q (multilinearize f) = q f
  calc
    q (multilinearize f) = ∑ m ∈ f.support, q (monomial (squarefreeExponent m) (f.coeff m)) := by
      simp only [multilinearize_as_sum, map_sum]
    _ = ∑ m ∈ f.support, q (monomial m (f.coeff m)) := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [monomial_eq, map_mul]
      congr 1
      rw [squarefreeExponent, Finsupp.prod_mapRange_index (fun _ => pow_zero _)]
      simp only [Finsupp.prod, map_prod, map_pow, pow_min_one (hx _)]
    _ = q f := by rw [← map_sum, ← f.as_sum]

end CommRing

/-- Over an integral domain with a finite set of variables, polynomials of degree at most one
in every variable are determined by their evaluations on the Boolean cube `{0, 1}^σ`.
This is the two-point case of the finite-grid vanishing theorem.
See [Buhrman and de Wolf, §2.2, Lemma 1](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf)
for the corresponding uniqueness of the real representation of a Boolean function. -/
theorem multilinear_eq_of_eval_on_cube [Finite σ] [CommRing R] [IsDomain R]
    (p q : MvPolynomial σ R) (hp : ∀ i, p.degreeOf i ≤ 1) (hq : ∀ i, q.degreeOf i ≤ 1)
    (he : ∀ x : σ → Bool, eval (fun i => bit R (x i)) p = eval (fun i => bit R (x i)) q) :
    p = q := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset (S := fun _ => {0, 1})
  · intro i
    have hd := (degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
    simpa using Nat.lt_succ_of_le hd
  · intro a ha
    let x : σ → Bool := fun i => decide (a i = 1)
    have e : (fun i => bit R (x i)) = a := by
      funext i
      rcases Finset.mem_insert.mp (ha i) with h | h
      · simp [x, h, bit]
      · have hi : a i = 1 := Finset.mem_singleton.mp h
        simp [x, hi, bit]
    rw [map_sub, ← e, he x, sub_self]

end MvPolynomial
