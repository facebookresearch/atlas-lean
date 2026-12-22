/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Maximum atoms of pairwise independent tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(2)–(3), p. 75. Vadhan asks for the cardinality
bound for a uniform hash family. The weighted atom inequality, agreement-moment proof and equality
classification are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairwiseTableAtomCertificate
open Finset
variable {S I B : Type*} [Fintype S] [Fintype I] [DecidableEq B]

/-- **Centered match score.** For a real parameter $q$, a row `s` of a hash table `H`, a
target row `t` and a key `i`, the score is $q-1$ if `H s i = t i` and $-1$ otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(2)–(3), p. 75. The book's size exercise
suggests an orthogonal-vector proof. These one-label contrast variables adapt it to one fixed
target table. -/
noncomputable def score (q : ℝ) (H : S → I → B) (t : I → B) (s : S) (i : I) :=
  (if H s i=t i then q else 0)-1

open Classical in
/-- **Weighted atom bound, with an exact slack certificate.** Fix a target row $t$ on $k$
keys (finitely many), a real parameter $q\ge 1$ (the alphabet size in the uniform special case)
and nonnegative weights $p_s$ on finitely many rows summing to one. Assume every key matches
$t$ with total weight $1/q$, and every two distinct keys match $t$ simultaneously with total
weight $1/q^2$. Let $D=1+k(q-1)$, let $A$ be the set of rows equal to $t$, and for a row $s$
with $m_s$ matching keys let $Z_s=1+q m_s-k$. Then $D^2 p(A)+\sum_{s\notin A}p_s Z_s^2=D$,
hence $p(A)\le 1/D$, and $p(A)=1/D$ holds exactly when $Z_s=0$ for every row $s\notin A$
with $p_s>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(2)–(3), p. 75. Problem 3.5 asks for a
uniform-family size lower bound. The weighted target atom, slack sum and equality condition are
derived here. -/
theorem bound (q : ℝ) (hq : 1 ≤ q) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (unit : ∑ s, p s = 1)
    (H : S → I → B) (t : I → B)
    (one : ∀ i, (∑ s, if H s i = t i then p s else 0) * q = 1)
    (two : ∀ i j, i ≠ j → (∑ s, if H s i = t i ∧ H s j = t j then p s else 0) * q ^ 2 = 1) :
    let D := 1 + (Fintype.card I : ℝ)*(q-1)
    let Z := fun s ↦ 1 + ∑ i,score q H t s i
    let A := univ.filter (fun s ↦ H s=t)
    D^2*(∑ s ∈ A,p s) + (∑ s ∈ Aᶜ,p s*(Z s)^2) = D ∧
      (∑ s ∈ A,p s) ≤ 1/D ∧ ((∑ s ∈ A,p s)=1/D ↔ ∀ s ∉ A, 0 < p s → Z s=0) := by
  classical
  intro D Z A
  let v := score q H t
  -- `one` and `unit` give each score coordinate mean zero under `p`.
  have avg i : (∑ s,p s*v s i)=0 := by
    have eq s : p s*v s i=(if H s i=t i then p s else 0)*q-p s := by
      dsimp [v,score]; split_ifs <;> ring
    simp_rw [eq,sum_sub_distrib,← sum_mul,one,unit,sub_self]
  have dot i j : (∑ s,p s*(v s i*v s j)) = if i=j then q-1 else 0 := by
    have eq s : p s*(v s i*v s j) = (if H s i=t i ∧ H s j=t j then p s else 0)*q^2 -
        (if H s i=t i then p s else 0)*q - (if H s j=t j then p s else 0)*q + p s := by
      dsimp [v,score]; split_ifs <;> grind
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,← sum_mul,one,unit]
    by_cases e : i=j
    · subst j; simp only [and_self,ite_true]; rw [sq,← mul_assoc,one]; ring
    · rw [two i j e,ite_eq_right e]; ring
  have mean : (∑ s,p s*(∑ i,v s i))=0 := by
    simp_rw [mul_sum]; rw [sum_comm]; simp_rw [avg,sum_const_zero]
  have second : (∑ s,p s*(∑ i,v s i)^2) = (Fintype.card I:ℝ)*(q-1) := by
    simp_rw [sq,sum_mul_sum,mul_sum]; rw [sum_comm]
    apply Eq.trans (sum_congr rfl fun i _ ↦ sum_comm ..)
    simp_rw [dot]; simp; ring
  have all : (∑ s,p s*Z s^2)=D := by
    have eq s : p s*Z s^2=p s + 2*(p s*∑ i,v s i)+p s*(∑ i,v s i)^2 := by dsimp [Z,v]; ring
    simp_rw [eq,sum_add_distrib,← mul_sum,mean,unit,second]; dsimp [D]; ring
  have same s (hs : s ∈ A) : Z s=D := by have h := (mem_filter.mp hs).2; simp [Z,D,score,h]; ring
  rw [← sum_add_sum_compl A] at all
  rw [sum_congr rfl (fun s hs ↦ show p s*Z s^2 = p s*D^2 by rw [same s hs]),← sum_mul] at all
  have pos : 0 < D := by dsimp [D]; positivity
  have non s : 0 ≤ p s*(Z s)^2 := mul_nonneg (hp s) (sq_nonneg _)
  have ub : (∑ s ∈ A,p s) ≤ 1/D := by
    apply (le_div_iff₀ pos).mpr; nlinarith [sum_nonneg (s := Aᶜ) fun s _ ↦ non s]
  refine ⟨by simpa only [mul_comm (D^2)] using all,ub,?_⟩; constructor
  · intro e s hs ps; have k := (eq_div_iff pos.ne').mp e
    have z : (∑ s ∈ Aᶜ,p s*(Z s)^2)=0 := by nlinarith [congrArg (fun x : ℝ ↦ x*D) k]
    have w := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ non s)).mp z s (mem_compl.mpr hs)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp w).resolve_left ps.ne')
  · intro h; have z : (∑ s ∈ Aᶜ,p s*(Z s)^2)=0 := by
      apply sum_eq_zero; intro s hs; by_cases e : p s=0
      · simp [e]
      · simp [h s (mem_compl.mp hs) ((hp s).lt_of_ne (Ne.symm e))]
    apply (eq_div_iff pos.ne').mpr; nlinarith [mul_self_pos.mpr pos.ne']

end MathlibExt.Probability.PairwiseTableAtomCertificate
