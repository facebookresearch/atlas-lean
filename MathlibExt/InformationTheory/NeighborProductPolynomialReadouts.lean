/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# Adjacent-product evaluation codes up to sign

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp.
139–140. Vadhan bounds agreements of polynomial evaluation words. The neighboring-product
observation and its sign ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.NeighborProductPolynomialReadouts
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Neighboring product readout polynomial.** With shift $h$, multiply the
polynomial at the original variable by the same polynomial at the translated variable.
Evaluation gives the product of the two site values, without division at roots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp.
139–140. Vadhan evaluates polynomial codewords at field points. The adjacent-product measurement
is specified here. -/
noncomputable def scan (h : F) (p : F[X]) := p*p.comp (X+C h)

/-- **Identification from corrupted adjacent-product measurements.** Take two polynomials
of degree bounded by $d$, over a field with $2\ne0$. Equality of their entire readout
polynomials is equivalent to equality up to a global sign. More than $2d$ common
uncorrupted sites force that same conclusion. Thus a received word at distances at most
$e,f$ from the respective product readouts cannot fit both inequivalent candidates when
there are more than $2d+e+f$ distinct sites. No nonzero-value or nonzero-shift assumption
is needed and no decoding algorithm or optimality of this bound is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp.
139–140. Vadhan bounds agreement of ordinary evaluation words by polynomial roots. The
neighboring-product transform, its sign ambiguity and its finite error certificate are proved
here. -/
theorem separate (h : F) (two : (2 : F) ≠ 0) (p q : F[X]) (d : ℕ)
    (pd : p.natDegree ≤ d) (qd : q.natDegree ≤ d) :
    (scan h p=scan h q ↔ p=q ∨ p= -q) ∧ ∀ (S : Finset F) (r : F → F) (e f : ℕ),
      (S.filter (fun i ↦ p.eval i*p.eval (i+h)≠r i)).card≤e →
      (S.filter (fun i ↦ q.eval i*q.eval (i+h)≠r i)).card≤f → 2*d+e+f<S.card → p=q ∨ p= -q := by
  classical
  let shift := fun a : F[X] ↦ a.comp (X+C h)
  have lc (a : F[X]) : (shift a).leadingCoeff=a.leadingCoeff := by
    dsimp [shift]; rw [leadingCoeff_comp]; · simp
    · simp
  have identify : scan h p=scan h q ↔ p=q ∨ p= -q := by
    constructor
    · intro same; by_contra! both
      let u := p-q; let v := p+q
      have un : u≠0 := sub_ne_zero.mpr both.1
      have vn : v≠0 := fun z ↦ both.2 (eq_neg_of_add_eq_zero_left z)
      have eq : u*shift v= -(v*shift u) := by
        dsimp only [u,v,shift]; rw [add_comp,sub_comp]; change p*shift p=q*shift q at same
        dsimp only [shift] at same; linear_combination 2*same
      have l := congrArg Polynomial.leadingCoeff eq
      change (u*shift v).leadingCoeff=(-(v*shift u)).leadingCoeff at l
      rw [leadingCoeff_mul,leadingCoeff_neg,leadingCoeff_mul,lc,lc] at l
      apply (mul_ne_zero two
        (mul_ne_zero (leadingCoeff_ne_zero.mpr un) (leadingCoeff_ne_zero.mpr vn)))
      linear_combination l
    · rintro (rfl|rfl); · rfl
      dsimp [scan]; rw [neg_comp,neg_mul_neg]
  refine ⟨identify,?_⟩; intro S r e f ep eq big; apply identify.mp; by_contra ne
  let A := S.filter (fun i ↦ p.eval i*p.eval (i+h)≠r i)
  let B := S.filter (fun i ↦ q.eval i*q.eval (i+h)≠r i)
  let H := scan h p-scan h q; let Z := S.filter (fun i ↦ H.eval i=0)
  have root : Z.val ⊆ H.roots := fun x hx ↦
    (mem_roots (sub_ne_zero.mpr ne)).mpr (mem_filter.mp (show x ∈ Z from hx)).2
  have degree (a : F[X]) (bd : a.natDegree≤d) : (scan h a).natDegree≤2*d := by
    dsimp [scan]; apply (natDegree_mul_le ..).trans; rw [natDegree_comp]; simp; omega
  have small := (card_le_degree_of_subset_roots root).trans
    ((natDegree_sub_le ..).trans (max_le (degree p pd) (degree q qd)))
  have ev (a : F[X]) i : (scan h a).eval i=a.eval i*a.eval (i+h) := by simp [scan,eval_comp]
  have cover : S ⊆ Z ∪ (A ∪ B) := by
    intro i hi; by_cases a : i ∈ A; · exact mem_union_right _ (mem_union_left _ a)
    by_cases b : i ∈ B; · exact mem_union_right _ (mem_union_right _ b)
    have get (x : F[X]) (notin : i ∉ S.filter (fun j ↦ x.eval j*x.eval (j+h)≠r j)) :
        (scan h x).eval i=r i := by
      rw [ev]; by_contra bad; exact notin (mem_filter.mpr ⟨hi,bad⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,by
      dsimp [H]; rw [eval_sub,get p a,get q b,sub_self]⟩)
  have ct := (card_le_card cover).trans (card_union_le ..); have ub := card_union_le A B
  change A.card≤e at ep; change B.card≤f at eq; change Z.card≤2*d at small; omega

end MathlibExt.InformationTheory.NeighborProductPolynomialReadouts
