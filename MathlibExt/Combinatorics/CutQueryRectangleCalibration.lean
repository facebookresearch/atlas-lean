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
# Sharp error transfer from cuts to rectangles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §4.1.3, Lemma 4.15, pp. 89–90. Vadhan defines cuts and gives a
spectral mixing estimate. The comparison of two graph tables from cut-query errors, including its
sharp constant, is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CutQueryRectangleCalibration
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Rectangle traffic.** Add the weights of ordered entries with first endpoint in one
finite set and second endpoint in the other. On disjoint sets of a symmetric weight table
this counts each joining undirected edge once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §4.1.3, Lemma 4.15, pp. 89–90. The book measures incidences
between sets. This finite real-valued notation also allows signed discrepancies. -/
noncomputable def rect (w : V → V → ℝ) (S T : Finset V) := ∑ i ∈ S, ∑ j ∈ T, w i j

/-- **Cut query.** Return the total weight from the specified vertex set to its complement.
Self-loops never cross a cut. A signed table can be the difference between two nonnegative
weighted graphs, so the query may represent an additive approximation error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §4.1.3, Lemma 4.15, pp. 89–90. Definition 2.37 gives the
unweighted objective. The signed query is used to compare graph weights here. -/
noncomputable def cut (w : V → V → ℝ) (S : Finset V) := rect w S Sᶜ

/-- **Recover a disjoint rectangle from three cuts.** For any finite symmetric table and
disjoint vertex sets, twice the connecting weight is the sum of their individual cut queries
minus the query on their union. No degree or positivity constraint is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §4.1.3, Lemma 4.15, pp. 89–90. Lemma 4.15 gives a spectral
bound for incidences. This exact polarization for disjoint sets is a separate derivation. -/
theorem recover (w : V → V → ℝ) (sym : ∀ i j, w i j = w j i) (A B : Finset V) (ab : Disjoint A B) :
    2*rect w A B = cut w A + cut w B - cut w (A ∪ B) := by
  let C := (A ∪ B)ᶜ
  have ac : Disjoint A C := disjoint_left.mpr fun x a c ↦ (mem_compl.mp c) (mem_union_left _ a)
  have bc : Disjoint B C := disjoint_left.mpr fun x b c ↦ (mem_compl.mp c) (mem_union_right _ b)
  have a : Aᶜ = B ∪ C := by
    ext x; simp [C]; have no : x ∈ A → x ∉ B := fun h ↦ disjoint_left.mp ab h; tauto
  have b : Bᶜ = A ∪ C := by
    ext x; simp [C]; have no : x ∈ A → x ∉ B := fun h ↦ disjoint_left.mp ab h; tauto
  have right (U S T : Finset V) (d : Disjoint S T) :
      rect w U (S ∪ T) = rect w U S + rect w U T := by
    unfold rect; simp_rw [sum_union d,sum_add_distrib]
  have left (S T U : Finset V) (d : Disjoint S T) : rect w (S ∪ T) U = rect w S U + rect w T U :=
    sum_union d
  have rev : rect w A B = rect w B A := by unfold rect; rw [sum_comm]; simp_rw [sym]
  unfold cut; change 2*rect w A B = rect w A Aᶜ + rect w B Bᶜ - rect w (A ∪ B) C
  rw [a,b,right _ _ _ bc,right _ _ _ ac,left _ _ _ ab,← rev]; ring

/-- **Sharp cut-to-rectangle transfer and equality.** If all cut-query discrepancies of a
finite symmetric table have absolute value at most $d≥0$, the absolute error on every
disjoint rectangle is at most $3d/2$. Equality occurs exactly when both individual queries
are at the same extreme and the union query is at the opposite extreme, including $d=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §4.1.3, Lemma 4.15, pp. 89–90. The book bounds a rectangle
using spectral expansion. This three-query error certificate instead assumes uniform additive cut
control. -/
theorem transfer (w : V → V → ℝ) (sym : ∀ i j, w i j = w j i) (d : ℝ)
    (bounds : ∀ S, |cut w S| ≤ d) (A B : Finset V) (ab : Disjoint A B) :
    |rect w A B| ≤ 3*d/2 ∧ (|rect w A B| = 3*d/2 ↔
      (cut w A=d ∧ cut w B=d ∧ cut w (A ∪ B)= -d) ∨
      (cut w A= -d ∧ cut w B= -d ∧ cut w (A ∪ B)=d)) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (bounds ∅)
  have e := recover w sym A B ab
  have a := abs_le.mp (bounds A); have b := abs_le.mp (bounds B)
  have u := abs_le.mp (bounds (A ∪ B))
  constructor
  · rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2,u.1,u.2]
  · rcases le_total 0 (rect w A B) with pos|neg
    · rw [abs_of_nonneg pos]; constructor
      · intro h; left; refine ⟨?_,?_,?_⟩ <;> linarith [a.1,a.2,b.1,b.2,u.1,u.2]
      · rintro (⟨x,y,z⟩|⟨x,y,z⟩) <;> linarith
    · rw [abs_of_nonpos neg]; constructor
      · intro h; right; refine ⟨?_,?_,?_⟩ <;> linarith [a.1,a.2,b.1,b.2,u.1,u.2]
      · rintro (⟨x,y,z⟩|⟨x,y,z⟩) <;> linarith

end MathlibExt.Combinatorics.CutQueryRectangleCalibration
