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
# Multiplicative windows in polynomial evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §5.1, evaluation words and Proposition 5.15, pp. 139–140. Vadhan uses
polynomial root bounds and univariate evaluation codes. Products of translated values and their
exact separation degree are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ShiftedProductEvaluationSeparation
open Polynomial Finset
variable {F : Type*} [Field F]

/-- **Multiplicative window at a translated evaluation site.** Multiply one copy
of a polynomial for every offset, shifting the argument by that offset. An empty list gives
the constant one, and repeated offsets are retained with multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §5.1, evaluation words and Proposition 5.15, pp. 139–140. Vadhan uses
polynomial evaluations as code symbols. The translated product word is defined here. -/
noncomputable def window (p : F[X]) : List F → F[X]
  | [] => 1
  | h::L => p.comp (X+C h)*window p L

private theorem size {p : F[X]} (mon : p.Monic) (L : List F) :
    (window p L).Monic ∧ (window p L).natDegree=L.length*p.natDegree := by
  induction L with
  | nil => simp [window]
  | cons h L ih =>
    have m := mon.comp (monic_X_add_C h) (natDegree_X_add_C h ▸ one_ne_zero)
    refine ⟨m.mul ih.1,?_⟩; rw [window,natDegree_mul m.ne_zero ih.1.ne_zero,natDegree_comp,
      natDegree_X_add_C,ih.2,List.length_cons]; ring

/-- **Exact difference degree of multiplicative evaluation windows.** Let two
distinct monic messages over a characteristic-zero field have equal degree $d$, and let their
difference have degree $r$. A nonempty window with $k+1$ entries produces a difference of
degree $kd+r$, with leading coefficient $k+1$ times the original difference's leading
coefficient. Hence at most $kd+r$ distinct sites agree. If more sites than this plus two
substitution budgets are supplied, no received word fits both messages within those budgets.
Offsets need not be distinct and the zero polynomial is excluded by monicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14; §5.1, evaluation words and Proposition 5.15, pp. 139–140. Vadhan gives a
univariate root bound and evaluates polynomial messages. The translated products and exact
cancellation degree are proved here. -/
theorem separation [CharZero F] [DecidableEq F] (p q : F[X]) (mp : p.Monic) (mq : q.Monic)
    (deg : p.natDegree = q.natDegree) (ne : p ≠ q) (h : F) (L : List F) (S : Finset F) :
    let A := window p (h::L); let B := window q (h::L); let D := p-q
    (A-B).natDegree=L.length*p.natDegree+D.natDegree ∧
      (A-B).leadingCoeff=(L.length+1:F)*D.leadingCoeff ∧
      (S.filter (fun x ↦ A.eval x=B.eval x)).card ≤ L.length*p.natDegree+D.natDegree ∧
      ∀ w : F → F,∀ s t : ℕ,(S.filter (fun x ↦ A.eval x≠w x)).card ≤ s →
        (S.filter (fun x ↦ B.eval x≠w x)).card ≤ t →
          S.card ≤ L.length*p.natDegree+D.natDegree+s+t := by
  classical
  intro A B D; have nz : D≠0 := sub_ne_zero.mpr ne
  have shift (f : F[X]) (x : F) : (f.comp (X+C x)).leadingCoeff=f.leadingCoeff := by
    rw [leadingCoeff_comp (natDegree_X_add_C x ▸ one_ne_zero),
      (monic_X_add_C x).leadingCoeff,one_pow,mul_one]
  have all (K : List F) (x : F) :
      let E := window p (x::K)-window q (x::K)
      E.natDegree=K.length*p.natDegree+D.natDegree ∧
        E.leadingCoeff=(K.length+1:F)*D.leadingCoeff := by
    induction K generalizing x with
    | nil => simp [window,← sub_comp,D,natDegree_comp,shift]
    | cons y K ih =>
      intro E; let P := window p (y::K); let Q := window q (y::K); let V := P-Q
      obtain ⟨vd,vl⟩ := ih y; change V.natDegree=_ at vd; change V.leadingCoeff=_ at vl
      have vn : V≠0 := leadingCoeff_ne_zero.mp
        (vl ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero K.length)
          (leadingCoeff_ne_zero.mpr nz))
      let U := D.comp (X+C x)*P; let W := q.comp (X+C x)*V
      have d0 (f : F[X]) : (f.comp (X+C x)).natDegree=f.natDegree := by simp [natDegree_comp]
      have leadU : U.leadingCoeff=D.leadingCoeff := by
        rw [show U=_ from rfl,leadingCoeff_mul,shift,(size mp (y::K)).1.leadingCoeff,mul_one]
      have leadW : W.leadingCoeff=(K.length+1:F)*D.leadingCoeff := by
        rw [show W=_ from rfl,leadingCoeff_mul,shift,mq.leadingCoeff,one_mul,vl]
      have un : U≠0 := leadingCoeff_ne_zero.mp (leadU ▸ leadingCoeff_ne_zero.mpr nz)
      have wn : W≠0 :=
        mul_ne_zero (leadingCoeff_ne_zero.mp (by rw [shift,mq.leadingCoeff]; exact one_ne_zero)) vn
      have du : U.natDegree=(K.length+1)*p.natDegree+D.natDegree := by
        dsimp only [U]
        rw [natDegree_mul (leadingCoeff_ne_zero.mp (by
          rw [shift]; exact leadingCoeff_ne_zero.mpr nz))
          (size mp _).1.ne_zero,d0,(size mp _).2,List.length_cons,add_comm]
      have dw : W.natDegree=U.natDegree := by
        dsimp only [W]
        rw [natDegree_mul (leadingCoeff_ne_zero.mp (by
          rw [shift,mq.leadingCoeff]; exact one_ne_zero))
          vn,d0,vd,du,← deg]; ring
      have eq : E=U+W := by dsimp [E,U,W,D,P,Q,V,window]; rw [sub_comp]; ring
      have deq : U.degree=W.degree := by rw [degree_eq_natDegree un,degree_eq_natDegree wn,dw]
      have sum : U.leadingCoeff+W.leadingCoeff=(K.length+1+1:F)*D.leadingCoeff := by
        rw [leadU,leadW]; ring
      have non : U.leadingCoeff+W.leadingCoeff≠0 := by
        rw [sum]; exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (K.length+1))
          (leadingCoeff_ne_zero.mpr nz)
      rw [eq]; constructor
      · have e := degree_add_eq_of_leadingCoeff_add_ne_zero non; rw [← deq,max_self] at e
        simpa only [List.length_cons] using (natDegree_eq_of_degree_eq e).trans du
      · rw [leadingCoeff_add_of_degree_eq deq non,sum,List.length_cons]; push_cast; ring
  obtain ⟨degree,lead⟩ := all L h; change (A-B).natDegree=_ at degree
  change (A-B).leadingCoeff=_ at lead
  have non : A-B≠0 := leadingCoeff_ne_zero.mp
    (lead ▸ mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero L.length) (leadingCoeff_ne_zero.mpr nz))
  let G := S.filter (fun x ↦ A.eval x=B.eval x)
  have bound : G.card ≤ L.length*p.natDegree+D.natDegree := by
    rw [← degree]; apply card_le_degree_of_subset_roots; intro x hx
    exact (mem_roots non).mpr (by simp [IsRoot,(mem_filter.mp hx).2])
  refine ⟨degree,lead,bound,?_⟩; intro w s t a b
  have sub : S⊆G ∪ (S.filter (fun x ↦ A.eval x≠w x) ∪ S.filter (fun x ↦ B.eval x≠w x)) := by
    intro x hx; by_cases e : A.eval x=B.eval x; · exact mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)
    by_cases u : A.eval x=w x
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,fun v ↦ e (u.trans v.symm)⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,u⟩))
  have l := (card_le_card sub).trans (card_union_le ..)
  have r := card_union_le (S.filter (fun x ↦ A.eval x≠w x))
    (S.filter (fun x ↦ B.eval x≠w x)); omega

end MathlibExt.InformationTheory.ShiftedProductEvaluationSeparation
