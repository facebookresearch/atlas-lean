/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Input and output zero-point ambiguity of evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, polynomial evaluation codes, pp. 139–140. Vadhan
bounds agreements of polynomial evaluations by roots. Canonical offsets and a corrupted-readout
certificate for translated inputs and outputs are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.TranslatedEvaluationNormalForm
open Polynomial Finset
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- **Polynomial with two displaced zero points.** Replace the evaluation argument
by the labelled coordinate plus $a$, and shift every resulting output by $b$.
Both offsets apply to the whole word; they cannot vary from one site to another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, polynomial evaluation codes, pp. 139–140. Vadhan
describes polynomial evaluation codes. Independent changes of the input and output zero points
are the observation convention here. -/
noncomputable def move (p : F[X]) (a b : F) := taylor a p+C b

/-- **Translation calibration and an error certificate.** In characteristic zero,
let the input polynomial have exact degree $d=n+2$. The coefficient at degree $d-1$
and the constant term of a proposed output uniquely prescribe the two offsets in any
exact fit. Setting both target coefficients to zero gives the unique centered member
of the orbit. For two candidates of degree $d$, if translated words fit a common
received word outside separate error budgets whose sum is less than the site count
minus $d$, the prescribed relative offsets give an exact polynomial fit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, polynomial evaluation codes, pp. 139–140. Vadhan
separates ordinary evaluation words by their root bound. The canonical calibration and two-budget
separation modulo translations are proved here. -/
theorem calibrate (p q : F[X]) (n : ℕ) (deg : p.natDegree = n + 2) (dq : q.natDegree = n + 2) :
    let k := n+1; let v := ((n+2:ℕ):F)*p.leadingCoeff
    let a := (q.coeff k-p.coeff k)/v; let b := q.coeff 0-p.eval a
    let c := -(p.coeff k)/v
    (∀ h t,move p h t=q ↔ h=a ∧ t=b ∧ move p a b=q) ∧
      (∀ h t,(move p h t).coeff k=0 ∧ (move p h t).coeff 0=0 ↔ h=c ∧ t= -p.eval c) ∧
      ∀ (S : Finset F) (z : F → F) (h t h' t' : F) (e f : ℕ),
        (S.filter (fun i ↦ (move p h t).eval i≠z i)).card≤e →
        (S.filter (fun i ↦ (move q h' t').eval i≠z i)).card≤f → n+2+e+f<S.card → move p a b=q := by
  classical
  intro k v a b c
  have pn : p≠0 := by intro eq; simp [eq] at deg
  have vn : v≠0 :=
    mul_ne_zero (by exact_mod_cast (show n+2≠0 by omega)) (leadingCoeff_ne_zero.mpr pn)
  have second h t : (move p h t).coeff k=p.coeff k+v*h := by
    have kn : k≠0 := Nat.succ_ne_zero _
    have small : (hasseDeriv k p).natDegree≤1 :=
      (natDegree_hasseDeriv_le ..).trans (by dsimp [k]; omega)
    have ld : p.coeff (1+k)=p.leadingCoeff := by
      rw [show 1+k=p.natDegree by dsimp [k]; omega,coeff_natDegree]
    dsimp only [move]; rw [coeff_add,coeff_C_of_ne_zero kn,add_zero,taylor_coeff]
    rw [eq_X_add_C_of_natDegree_le_one small,eval_add,eval_mul,eval_C,eval_X,eval_C]
    simp only [hasseDeriv_coeff,zero_add,ld,Nat.choose_self,Nat.cast_one,one_mul]
    rw [Nat.add_comm 1 k,Nat.choose_succ_self_right]; dsimp only [k,v]; push_cast; ring
  have first h t : (move p h t).coeff 0=p.eval h+t := by simp [move]
  have fit h t (eq : move p h t=q) : h=a ∧ t=b := by
    have hi := second h t; have lo := first h t; rw [eq] at hi lo
    have x : h=a := (eq_div_iff vn).mpr (by linear_combination -hi)
    exact ⟨x,by dsimp only [b]; rw [← x]; linear_combination -lo⟩
  refine ⟨?_,?_,?_⟩
  · intro h t; constructor; · intro eq; obtain ⟨rfl,rfl⟩ := fit _ _ eq; exact ⟨rfl,rfl,eq⟩
    rintro ⟨rfl,rfl,eq⟩; exact eq
  · intro h t; rw [second,first]; constructor
    · rintro ⟨hi,lo⟩; have eq : h=c := (eq_div_iff vn).mpr (by linear_combination hi)
      exact ⟨eq,by rw [← eq]; linear_combination lo⟩
    · rintro ⟨rfl,rfl⟩; constructor; · dsimp [c]; field_simp [vn]; ring
      ring
  · intro S z h t h' t' e f ep eq big
    let P := move p h t; let Q := move q h' t'; let Z := S.filter (fun i ↦ P.eval i=Q.eval i)
    let E := S.filter (fun i ↦ P.eval i≠z i); let G := S.filter (fun i ↦ Q.eval i≠z i)
    have cover : S ⊆ Z ∪ (E ∪ G) := by intro i hi; simp [Z,E,G,hi]; grind
    have ct := (card_le_card cover).trans (card_union_le ..); have ub := card_union_le E G
    have poly : P=Q := by
      by_contra ne
      have roots : Z.val ⊆ (P-Q).roots := fun i hi ↦ (mem_roots (sub_ne_zero.mpr ne)).mpr
        (by change (P-Q).eval i=0; rw [eval_sub,(mem_filter.mp (show i ∈ Z from hi)).2,sub_self])
      have sz := (card_le_degree_of_subset_roots roots).trans (natDegree_sub_le ..)
      simp [P,Q,move,deg,dq] at sz; change E.card≤e at ep; change G.card≤f at eq; omega
    have shift (p : F[X]) a b c d : move (move p a b) c d=move p (c+a) (b+d) := by
      simp [move,taylor_taylor,add_assoc]
    have undo := congrArg (fun r ↦ move r (-h') (-t')) poly
    change move (move p h t) (-h') (-t')=move (move q h' t') (-h') (-t') at undo
    rw [shift,shift] at undo; simp only [neg_add_cancel,add_neg_cancel] at undo
    have restore : move q 0 0=q := by simp [move]
    rw [restore] at undo; obtain ⟨x,y⟩ := fit _ _ undo; rwa [← x,← y]

end MathlibExt.InformationTheory.TranslatedEvaluationNormalForm
