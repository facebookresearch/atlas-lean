/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Constant-symbol interval overwrite observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan models substitution distance between aligned
words. The channel here overwrites one whole interval with a constant and counts reports, not edit
scripts or arbitrary substitutions in a window.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ConstantIntervalOverwriteReports
open Finset
variable {I A : Type*} [LinearOrder I] [Fintype I] [Fintype A] [DecidableEq A]

/-- **Overwrite a closed interval with one symbol.** Outside the interval keep the
original word. A reversed pair of endpoints gives the empty edit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines discrepancies at aligned positions. This
edit writes a constant symbol on an entire consecutive interval. -/
def paint (x : I → A) (c : A) (a b i : I) := if a ≤ i ∧ i ≤ b then c else x i

/-- **Trim unchanged endpoints to get a unique explanation.** Fix a word on a finite linearly
ordered coordinate set over a finite alphabet. Its reports are the original word together with
all single-interval overwrites `paint x c a b`; the original word is a report even on an empty
coordinate set. Call a triple `(c, a, b)` canonical when `a ≤ b` and the word differs from `c`
at both `a` and `b`. Then the reports are the original word together with the overwrites by
canonical triples, distinct canonical triples give distinct overwrites, and the number of
reports is one plus the number of canonical triples. Reversed pairs are not counted, and a
single changed position `a = b` is counted once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan discusses received-word sets. The interval
restriction and the distinction between edit scripts and different reports are derived here. -/
theorem volume (x : I → A) :
    let params := (univ : Finset (A × I × I)).filter (fun e ↦
      e.2.1 ≤ e.2.2 ∧ x e.2.1 ≠ e.1 ∧ x e.2.2 ≠ e.1)
    let make := fun e : A × I × I ↦ paint x e.1 e.2.1 e.2.2
    let outputs := insert x (univ.image make)
    outputs=insert x (params.image make) ∧ Set.InjOn make (↑params) ∧
      outputs.card=1+params.card := by
  classical
  intro params make outputs
  have endpoint (e : A × I × I) (he : e ∈ params) :
      make e e.2.1=e.1 ∧ make e e.2.2=e.1 := by
    have h := (mem_filter.mp he).2.1; simp [make,paint,h]
  have driven e (he : e ∈ params) i (d : make e i ≠ x i) : e.2.1 ≤ i ∧ i ≤ e.2.2 := by
    by_contra h; exact d (ite_eq_right h)
  have unique : Set.InjOn make (↑params) := by
    intro e he f hf eq
    have contained (e f : A × I × I) (he : e ∈ params) (hf : f ∈ params) (eq : make e=make f) :
        f.2.1 ≤ e.2.1 ∧ e.2.2 ≤ f.2.2 := by
      have h := (mem_filter.mp he).2; have a := endpoint e he
      have le := driven f hf e.2.1 (by rw [← eq,a.1]; exact Ne.symm h.2.1)
      have ge := driven f hf e.2.2 (by rw [← eq,a.2]; exact Ne.symm h.2.2)
      exact ⟨le.1,ge.2⟩
    have p := contained e f he hf eq; have q := contained f e hf he eq.symm
    have l := le_antisymm q.1 p.1; have r := le_antisymm p.2 q.2
    have c : e.1=f.1 := by rw [← (endpoint e he).1,eq,l,(endpoint f hf).1]
    exact Prod.ext c (Prod.ext l r)
  have out : outputs=insert x (params.image make) := by
    ext w; simp only [outputs,mem_insert,mem_image,mem_univ,true_and]; constructor
    · rintro (rfl|⟨e,rfl⟩); · exact Or.inl rfl
      by_cases same : make e=x; · exact Or.inl same
      let D := univ.filter (fun i ↦ make e i ≠ x i)
      have ne : D.Nonempty := by
        by_contra! empty; apply same; funext i; by_contra d
        have m : i ∈ D := mem_filter.mpr ⟨mem_univ _,d⟩; simp [empty] at m
      let a := D.min' ne; let b := D.max' ne
      have ha := (mem_filter.mp (D.min'_mem ne)).2; have hb := (mem_filter.mp (D.max'_mem ne)).2
      have hit i (d : make e i ≠ x i) : e.2.1 ≤ i ∧ i ≤ e.2.2 := by
        by_contra no; exact d (ite_eq_right no)
      have sa := hit _ ha; have sb := hit _ hb; have ab : a ≤ b := min'_le _ _ (D.max'_mem ne)
      refine Or.inr ⟨(e.1,a,b),mem_filter.mpr ⟨mem_univ _,ab,?_,?_⟩,?_⟩
      · exact fun h ↦ ha ((ite_eq_left sa).trans h.symm)
      · exact fun h ↦ hb ((ite_eq_left sb).trans h.symm)
      · funext i; by_cases m : a ≤ i ∧ i ≤ b
        · have old := And.intro (sa.1.trans m.1) (m.2.trans sb.2); simp [make,paint,m,old]
        · have ok : make e i=x i := by
            by_contra d; have hi : i ∈ D := mem_filter.mpr ⟨mem_univ _,d⟩
            exact m ⟨min'_le _ _ hi,le_max' _ _ hi⟩
          exact (ite_eq_right m).trans ok.symm
    · rintro (rfl|⟨e,_,rfl⟩); · exact Or.inl rfl
      exact Or.inr ⟨e,rfl⟩
  have absent : x ∉ params.image make := by
    rintro h; obtain ⟨e,he,equal⟩ := mem_image.mp h
    exact (mem_filter.mp he).2.2.1 ((congrFun equal e.2.1).symm.trans (endpoint e he).1)
  exact ⟨out,unique,by
    rw [out,card_insert_of_notMem absent,card_image_of_injOn unique,Nat.add_comm]⟩

end MathlibExt.InformationTheory.ConstantIntervalOverwriteReports
