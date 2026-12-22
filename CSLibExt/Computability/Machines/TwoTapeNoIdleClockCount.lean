/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Nonidle clock alignments of two ordered action streams -/

@[expose] public section
namespace HeadClock
open Finset

/-- **A schedule records the tick sets used by the left and right itineraries.**
Both sets lie in a common clock of length $t$. Every tick must be occupied. Within each
stream the recorded moves occur in their given order; they are not permuted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads and multiple tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes independent heads and tapes. Defined here. -/
def Clocks (t m n : Nat) := {p : Finset (Fin t) × Finset (Fin t) //
  p.1.card=m ∧ p.2.card=n ∧ p.1 ∪ p.2=univ}

/-- **A nonidle schedule is specified by its left ticks and the left-only ticks among them.**
For prescribed move counts $m,n$ on a clock of length $t$, the left-only set has size
$t-n$ when the right count does not exceed the clock. The right ticks are its complement.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads and multiple tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the separate-head setting. Defined here. -/
def code (t m n : Nat) (hn : n ≤ t) : Clocks t m n ≃
    {p : (_i : Finset (Fin t)) × Finset (Fin t) //
      p ∈ (univ.powersetCard m).sigma (fun l => l.powersetCard (t-n))} where
  toFun x := ⟨⟨x.val.1,x.val.2ᶜ⟩,by
    obtain ⟨lm,rn,full⟩ := x.property
    simp only [mem_sigma,mem_powersetCard,subset_univ,true_and,card_compl,Fintype.card_fin,lm,rn]
    refine ⟨?_,trivial⟩; intro i h
    have both : i ∈ x.val.1 ∪ x.val.2 := by rw [full]; exact mem_univ _
    exact (mem_union.mp both).resolve_right (mem_compl.mp h)⟩
  invFun x := ⟨(x.val.1,x.val.2ᶜ),by
    have ⟨hl,hr⟩ := mem_sigma.mp x.property; obtain ⟨sub,sz⟩ := mem_powersetCard.mp hr
    refine ⟨(mem_powersetCard.mp hl).2,by rw [card_compl,Fintype.card_fin,sz]; omega,?_⟩
    ext i; simp only [mem_union,mem_compl,mem_univ,iff_true]; by_cases h : i ∈ x.val.2
    · exact Or.inl (sub h)
    · exact Or.inr h⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by
    obtain ⟨⟨a,b⟩,h⟩ := x; refine Subtype.ext ?_
    change (⟨a,bᶜᶜ⟩ : Sigma (fun _ : Finset (Fin t) => Finset (Fin t))) = ⟨a,b⟩; rw [compl_compl]

/-- **The exact schedule count is a product of binomial coefficients in the feasible range.**
There is a schedule exactly when both streams fit the clock and their combined lengths
cover it. In that range choose the left tick set and its left-only subset. Every schedule
has exactly $m+n-t$ simultaneous ticks. The empty itineraries admit one zero-tick clock.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads and multiple tapes, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
independent tape heads. Proved here. -/
theorem clocks (t m n : Nat) :
    Nat.card (Clocks t m n)=(if n≤t then t.choose m*m.choose (t-n) else 0) ∧
    (Nonempty (Clocks t m n) ↔ m≤t ∧ n≤t ∧ t≤m+n) ∧
    ∀ c : Clocks t m n,(c.val.1 ∩ c.val.2).card=m+n-t := by
  classical
  have count : Nat.card (Clocks t m n)=(if n≤t then t.choose m*m.choose (t-n) else 0) := by
    split_ifs with fits
    · rw [Nat.card_congr (code t m n fits),Nat.card_eq_fintype_card,Fintype.card_coe,
        Finset.card_sigma]; simp only [card_powersetCard]
      have val (i) (h : i ∈ (univ : Finset (Fin t)).powersetCard m) : i.card=m :=
        (mem_powersetCard.mp h).2
      simp [Finset.sum_congr rfl (fun i hi => congrArg (fun z => z.choose (t-n)) (val i hi)),
        card_powersetCard]
    · have : IsEmpty (Clocks t m n) := ⟨fun x => by
        have cap := x.val.2.card_le_univ; rw [Fintype.card_fin,x.property.2.1] at cap; omega⟩
      exact Nat.card_of_isEmpty
  refine ⟨count,?_,?_⟩
  · constructor
    · rintro ⟨c⟩; have a := c.val.1.card_le_univ; have b := c.val.2.card_le_univ
      have e := card_union_le c.val.1 c.val.2; obtain ⟨lm,rn,full⟩ := c.property; simp_all
    · rintro ⟨mfit,nfit,cap⟩
      have le : t-n≤m := by omega
      have pos : 0<Nat.card (Clocks t m n) := by
        rw [count,ite_eq_left nfit]; exact Nat.mul_pos (Nat.choose_pos mfit) (Nat.choose_pos le)
      exact (Nat.card_pos_iff.mp pos).1
  · intro c; obtain ⟨lm,rn,full⟩ := c.property
    have := card_union_add_card_inter c.val.1 c.val.2
    rw [full,lm,rn,card_univ,Fintype.card_fin] at this; omega

end HeadClock
