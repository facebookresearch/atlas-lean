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
# Leave-one-ticket variation of a flat source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, flat-source discussion, pp. 173–174. Vadhan
defines statistical distance and flat sources. The finite leave-one-out correction here concerns a
supplied labeled support and a given comparison law, not the construction of an extractor.
-/

@[expose] public section
namespace MathlibExt.Probability.FlatTicketDeletionVariation
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **Signed cell discrepancy in ticket units.** Compare a label count $c$ in a pool
of size $n$ with reference proportion $q$. This is the numerator of its deviation from
reference mass. When $q$ is a probability vector on the labels, half the sum of the absolute
numerators, divided by $n$, is the statistical difference between the label proportions and
$q$ (Vadhan, Lemma 6.3(7)).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, flat-source discussion, pp. 173–174. Vadhan
measures statistical distance by an absolute-sum formula. Ticket units make it possible to
compare sizes before and after deletion explicitly. -/
def dev (n c : ℕ) (q : ℝ) := (c:ℝ)-n*q

/-- **Cancellation loss after deleting one ticket.** Let $X$ have $n \ge 2$ elements, and
let $f : X \to Y$ and $q : Y \to \mathbb R$ with $Y$ finite. Write $c_y = \#\{x \mid f(x) = y\}$,
$z_y = c_y - n q_y$, $a_y = c_y (z_y + q_y - 1)$ and $b_y = (n - c_y)(z_y + q_y)$. Let
`before` be half the $\ell^1$ distance between $(c_y / n)_y$ and $q$, and `after` the mean
over $x \in X$ of half the $\ell^1$ distance between $((c_y - [f(x) = y])/(n - 1))_y$ and $q$,
where $[f(x) = y]$ is $1$ if $f(x) = y$ and $0$ otherwise. Then
$\mathrm{after} - \mathrm{before} = \sum_y (|a_y| + |b_y| - |a_y + b_y|) / (2n(n-1))$, so
$\mathrm{before} \le \mathrm{after}$, with equality iff $a_y b_y \ge 0$ for every label $y$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, flat-source discussion, pp. 173–174. The
source discusses deterministic outputs of flat sources and statistical distance. The
leave-one-ticket identity is derived for a single fixed labeling and reference law. -/
theorem excess (f : X → Y) (q : Y → ℝ) (size : 2 ≤ Fintype.card X) :
    let n : ℝ := Fintype.card X; let c := fun y ↦ #{x : X | f x=y}
    let z := fun y ↦ dev (Fintype.card X) (c y) (q y)
    let a := fun y ↦ (c y:ℝ)*(z y+q y-1)
    let b := fun y ↦ (n-c y)*(z y+q y)
    let before := (∑ y,|z y|)/(2*n)
    let after := (∑ x : X,∑ y,|z y+q y-(if f x=y then 1 else 0)|)/(2*n*(n-1))
    after-before=(∑ y,(|a y|+|b y|-|a y+b y|))/(2*n*(n-1)) ∧
      before ≤ after ∧ (before=after ↔ ∀ y,0 ≤ a y*b y) := by
  classical
  intro n c z a b before after
  have two : (2:ℝ) ≤ n := by dsimp [n]; exact_mod_cast size
  have pos : 0 < 2*n*(n-1) := mul_pos (by linarith) (by linarith)
  have non y : 0 ≤ n-c y := by dsimp [n,c]; exact_mod_cast (show 0 ≤ (Fintype.card X:ℤ)-
        (#{x : X | f x=y}:ℕ) by have h := card_le_univ (univ.filter (fun x : X ↦ f x=y)); omega)
  have balance y : a y+b y=(n-1)*z y := by dsimp [a,b,z,n,dev]; ring
  have cell y : (∑ x : X,|z y+q y-(if f x=y then 1 else 0)|)=|a y|+|b y| := by
    have t x : |z y+q y-(if f x=y then 1 else 0)|=
        (if f x=y then |z y+q y-1| else 0)+(if f x=y then 0 else |z y+q y|) := by
      by_cases h : f x=y <;> simp [h]
    simp_rw [t,sum_add_distrib,← sum_filter,sum_ite,sum_const_zero,zero_add,sum_const,nsmul_eq_mul]
    have sz := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x ↦ f x=y)
    have sum : (c y:ℝ)+(#{x : X | ¬ f x=y}:ℝ)=n := by
      dsimp [c,n]; simp only [card_univ] at sz; exact_mod_cast sz
    have co : (#{x : X | ¬ f x=y}:ℝ)=n-c y := by linarith
    rw [co]; simp [a,b,abs_mul,abs_of_nonneg (non y),c]
  let delta := fun y ↦ |a y|+|b y|-|a y+b y|
  have ge y : 0 ≤ delta y := sub_nonneg.mpr (abs_add_le ..)
  have id : after-before=(∑ y,delta y)/(2*n*(n-1)) := by
    dsimp only [after,before]; rw [sum_comm]; simp_rw [cell]
    have bsum : (∑ y,|a y+b y|)=(n-1)*∑ y,|z y| := by
      simp_rw [balance,abs_mul,abs_of_nonneg (show 0 ≤ n-1 by linarith),mul_sum]
    dsimp only [delta]; rw [sum_sub_distrib,bsum]
    field_simp [show n ≠ 0 by linarith,show n-1 ≠ 0 by linarith]
  have zero (u v : ℝ) : |u|+|v|-|u+v|=0 ↔ 0 ≤ u*v := by
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
      simp only [abs,max_def] at * <;> split_ifs <;> constructor <;> intro h <;> nlinarith
  have le : 0 ≤ (∑ y,delta y)/(2*n*(n-1)) := div_nonneg (sum_nonneg fun y _ ↦ ge y) pos.le
  refine ⟨id,by linarith,⟨?_,?_⟩⟩
  · intro eq; rw [eq,sub_self] at id
    have h := (div_eq_zero_iff.mp id.symm).resolve_right pos.ne'
    intro y; exact (zero ..).mp ((sum_eq_zero_iff_of_nonneg (fun y _ ↦ ge y)).mp h y (mem_univ _))
  · intro all; have zz (y : Y) : delta y=0 := (zero ..).mpr (all y)
    simp_rw [zz,sum_const_zero,zero_div] at id; linarith

end MathlibExt.Probability.FlatTicketDeletionVariation
