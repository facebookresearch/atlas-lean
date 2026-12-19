/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic

/-!
# Polynomial evaluation with unoriented reciprocal symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp.
139–140. Vadhan bounds agreements of evaluation words by polynomial roots. The reciprocal-orbit
observation and its error certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ReciprocalOrbitEvaluationWords
open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Unlabelled reciprocal symbol.** Report the set containing the evaluation and
its field inverse. Inversion fixes zero under the field convention used here; zero is
therefore never confused with a nonzero evaluation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp.
139–140. Vadhan defines field evaluation codewords. Local inversion ambiguity is part of this
observation model. -/
def symbol (x : F) : Finset F := {x,x⁻¹}

/-- **Reciprocal-orbit agreements and corrupted readouts.** On distinct field
sites the agreements are precisely the union of the equality locus and the locus on
which the two evaluations multiply to one. Their overlap consists of equal values
squaring to one. Apart from identical polynomials and constant reciprocal pairs, the
number of agreements is at most the maximum input degree plus the sum of the degrees.
With strictly more sites than that bound plus both corruption budgets, a shared report
therefore certifies one of those two exceptional cases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp.
139–140. Vadhan uses the root bound for ordinary evaluation words. The reciprocal-symbol
agreements and resulting two-budget certificate are proved here. -/
theorem agreement (S : Finset F) (p q : F[X]) :
    let A := S.filter (fun i ↦ symbol (p.eval i)=symbol (q.eval i))
    let E := S.filter (fun i ↦ p.eval i=q.eval i)
    let V := S.filter (fun i ↦ p.eval i*q.eval i=1)
    let except := p=q ∨ ∃ c : F,c≠0 ∧ p=C c ∧ q=C c⁻¹
    let bound := max p.natDegree q.natDegree+(p.natDegree+q.natDegree)
    A=E ∪ V ∧ E ∩ V=S.filter (fun i ↦ p.eval i=q.eval i ∧ (p.eval i)^2=1) ∧
      (¬except → A.card≤bound) ∧ ∀ (r : F → Finset F) (e f : ℕ),
        (S.filter (fun i ↦ symbol (p.eval i)≠r i)).card≤e →
        (S.filter (fun i ↦ symbol (q.eval i)≠r i)).card≤f → bound+e+f<S.card → except := by
  intro A E V except bound
  have one (a b : F) : symbol a=symbol b ↔ a=b ∨ a*b=1 := by
    constructor
    · intro h; have mem : a ∈ symbol b := h ▸ (by simp [symbol] : a ∈ symbol a)
      rcases (by simpa [symbol] using mem : a=b ∨ a=b⁻¹) with eq|eq; · exact Or.inl eq
      by_cases z : b=0; · left; simpa [z] using eq
      right; rw [eq,inv_mul_cancel₀ z]
    · rintro (rfl|prod); · rfl
      have ne : b≠0 := by rintro rfl; simp at prod
      have eq : a=b⁻¹ := by apply (mul_left_inj' ne).mp; simpa [ne] using prod
      rw [eq]; simp [symbol,Finset.pair_comm]
  have same : A=E ∪ V := by ext i; simp [A,E,V,one,and_or_left]
  have inter : E ∩ V=S.filter (fun i ↦ p.eval i=q.eval i ∧ (p.eval i)^2=1) := by
    ext i; simp only [E,V,mem_inter,mem_filter,sq]; grind
  have small (bad : ¬except) : A.card≤bound := by
    have ne : p≠q := fun h ↦ bad (Or.inl h)
    have mul : p*q≠1 := by
      intro unit; have deg := congrArg Polynomial.natDegree unit
      have pn : p≠0 := by rintro rfl; simp at unit
      have qn : q≠0 := by rintro rfl; simp at unit
      rw [natDegree_mul pn qn,natDegree_one] at deg
      have cp := eq_C_of_natDegree_eq_zero (show p.natDegree=0 by omega)
      have cq := eq_C_of_natDegree_eq_zero (show q.natDegree=0 by omega)
      have val : p.coeff 0*q.coeff 0=1 := by
        simpa [coeff_mul] using congrArg (fun a : F[X] ↦ a.coeff 0) unit
      have zn : p.coeff 0≠0 := by intro z; simp [z] at val
      apply bad; right; refine ⟨_,zn,cp,?_⟩; rw [cq]; congr 1
      apply (mul_right_inj' zn).mp; simpa [zn] using val
    have eR : E.val ⊆ (p-q).roots := fun i hi ↦ (mem_roots (sub_ne_zero.mpr ne)).mpr
      (by change (p-q).eval i=0; rw [eval_sub,(mem_filter.mp (show i ∈ E from hi)).2,sub_self])
    have vR : V.val ⊆ (p*q-1).roots := fun i hi ↦ (mem_roots (sub_ne_zero.mpr mul)).mpr
      (by change (p*q-1).eval i=0
          simp only [eval_sub,eval_mul,eval_one,(mem_filter.mp (show i ∈ V from hi)).2,sub_self])
    have le := (card_le_degree_of_subset_roots eR).trans (natDegree_sub_le ..)
    have lv := (card_le_degree_of_subset_roots vR).trans (natDegree_sub_le ..)
    simp only [natDegree_one,Nat.max_zero] at lv
    rw [same]; exact (card_union_le E V).trans (Nat.add_le_add le (lv.trans (natDegree_mul_le ..)))
  refine ⟨same,inter,small,?_⟩; intro r e f ep eq big; by_contra bad
  let P := S.filter (fun i ↦ symbol (p.eval i)≠r i)
  let Q := S.filter (fun i ↦ symbol (q.eval i)≠r i)
  have cover : S ⊆ A ∪ (P ∪ Q) := by intro i hi; simp [A,P,Q,hi]; grind
  have ct := (card_le_card cover).trans (card_union_le ..); have ub := card_union_le P Q
  have sz := small bad; change P.card≤e at ep; change Q.card≤f at eq; omega

end MathlibExt.InformationTheory.ReciprocalOrbitEvaluationWords
