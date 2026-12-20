/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Best agreement when positions are shuffled

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan's distance is relative: the fraction of
coordinates where two words differ, with no shuffling. This development instead counts matching
sites after permuting positions, without dividing by the length (so it also covers empty words).
The exact optimization over position permutations is derived here, not over alphabet relabelings.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ShuffledWordHistogramAgreement
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq A]

/-- **Agreement sites for a position matching.** Compare the first word at site $i$ with
the second at the permuted site. Alphabet labels themselves cannot be changed. This set
contains sites, not distinct symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. The source defines agreement by comparing corresponding
coordinates. This set permits a position permutation. -/
def hits (x y : I → A) (σ : Equiv.Perm I) := univ.filter fun i ↦ x i=y (σ i)

/-- **All optimal position matchings.** Let $x,y : I\to A$ be two words on a finite index set
$I$ over a finite alphabet $A$ with decidable equality, and for each symbol $a$ let $m_a$ be the
smaller of the numbers of positions where $x$ equals $a$ and where $y$ equals $a$. For a
permutation $\sigma$ of $I$, count the agreement sites $i$ with $x_i=y_{\sigma(i)}$ (an integer
count, not divided by the length of the words). Then some $\sigma$ has exactly $\sum_a m_a$
agreement sites; every $\sigma$ has at most $\sum_a m_a$; and $\sigma$ attains $\sum_a m_a$ if and
only if, for every symbol $a$, the number of agreement sites $i$ with $x_i=a$ equals $m_a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan's distance is relative: the fraction of
coordinates where two words differ, with no shuffling. This theorem counts matching sites after
permuting positions, without dividing by the length (so it also covers empty words). The free
position-shuffle optimization, including ties, is derived here. -/
theorem optimum [Fintype A] (x y : I → A) :
    let m := fun a ↦ min (#{i | x i=a}) (#{i | y i=a})
    let c := fun (σ : Equiv.Perm I) a ↦ ((hits x y σ).filter fun i ↦ x i=a).card
    (∃ σ, (hits x y σ).card=∑ a,m a) ∧ ∀ σ,
      ((hits x y σ).card=∑ a,m a ↔ ∀ a,c σ a=m a) ∧ (hits x y σ).card ≤ ∑ a,m a := by
  classical
  intro m c
  have split σ : (hits x y σ).card=∑ a,c σ a := card_eq_sum_card_fiberwise fun i _ ↦ mem_univ (x i)
  have part (σ : Equiv.Perm I) a : (hits x y σ).filter (fun i ↦ x i=a) =
      (univ.filter (fun i ↦ x i=a)) ∩ (univ.filter (fun i ↦ y (σ i)=a)) := by
    ext i; simp [hits]; grind
  have sizeY (σ : Equiv.Perm I) a : #{i | y (σ i)=a}=#{i | y i=a} :=
    card_equiv σ (by intro i; simp)
  have le (σ : Equiv.Perm I) a : c σ a ≤ m a := by
    dsimp [c,m]; rw [part,← sizeY σ]
    exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  obtain ⟨σ,_,mx⟩ := univ.exists_max_image (fun τ : Equiv.Perm I ↦ (hits x y τ).card) univ_nonempty
  -- At a maximizing `σ`, if some symbol fell short of its bound, two unmatched positions could
  -- swap partners to gain a match without losing any current one, contradicting maximality.
  have tight (a : A) : c σ a=m a := by
    by_contra! ne; have small := lt_of_le_of_ne (le σ a) ne
    let X := univ.filter (fun i ↦ x i=a); let Y := univ.filter (fun i ↦ y (σ i)=a)
    have h : (X ∩ Y).card < min X.card Y.card := by simpa only [m,c,part,sizeY,X,Y] using small
    have p : ¬X ⊆ Y := fun sub ↦ by rw [inter_eq_left.mpr sub] at h; omega
    have q : ¬Y ⊆ X := fun sub ↦ by rw [inter_eq_right.mpr sub] at h; omega
    obtain ⟨i,xi,yi⟩ := not_subset.mp p; obtain ⟨j,yj,xj⟩ := not_subset.mp q
    simp only [X,Y,mem_filter,mem_univ,true_and] at xi yi yj xj
    let τ := (Equiv.swap i j).trans σ
    have subset : hits x y σ ⊆ hits x y τ := by
      intro k hk; have good := (mem_filter.mp hk).2
      have ki : k ≠ i := by rintro rfl; exact yi (good.symm.trans xi)
      have kj : k ≠ j := by rintro rfl; exact xj (good.trans yj)
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      simpa only [τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ki kj] using good
    have newHit : i ∈ hits x y τ := by
      apply mem_filter.mpr; exact ⟨mem_univ _,by simpa [τ] using xi.trans yj.symm⟩
    have oldMiss : i ∉ hits x y σ := by simp [hits,xi,Ne.symm yi]
    have bigger := card_lt_card ((ssubset_iff_of_subset subset).mpr ⟨i,newHit,oldMiss⟩)
    exact (not_lt_of_ge (mx τ (mem_univ _))) bigger
  refine ⟨⟨σ,by rw [split]; simp_rw [tight]⟩,?_⟩; intro τ; rw [split]
  refine ⟨?_,sum_le_sum fun a _ ↦ le τ a⟩
  constructor
  · intro eq a; by_contra! ne; have v := lt_of_le_of_ne (le τ a) ne
    have strict := sum_lt_sum (s := univ) (fun j _ ↦ le τ j) ⟨a,mem_univ _,v⟩; omega
  · intro eq; simp_rw [eq]

end MathlibExt.InformationTheory.ShuffledWordHistogramAgreement
