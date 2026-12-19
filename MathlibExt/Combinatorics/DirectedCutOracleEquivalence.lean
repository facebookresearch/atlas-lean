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
# Identifiability of directed cut tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31; §2.4.2, directed multigraphs, p. 35. Vadhan describes cuts and
directed multigraphs. The inverse outgoing-cut problem for weighted directed tables is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DirectedCutOracleEquivalence
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Outgoing terminal-set cut.** Sum the directed weights whose source lies in
the selected subset and whose target lies outside. Loops are unobservable and the two
weights of an opposite pair need not agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31; §2.4.2, directed multigraphs, p. 35. Vadhan defines cuts and
considers directed multigraphs. This observable uses one direction across a weighted cut. -/
noncomputable def cut (w : I → I → ℝ) (S : Finset I) := ∑ i ∈ S,∑ j ∈ Sᶜ,w i j

/-- **All information retained by directed outgoing cuts.** On a finite vertex set,
two real arc tables give identical outgoing cuts if and only if all singleton and all
two-vertex cut queries agree. Equivalently the tables have the same nonloop outgoing
weight at each vertex and the same combined weight on each unordered pair of distinct
vertices. No individual directional split or loop mass is assumed known. Signed weights
are allowed. The explicit formula reconstructs every cut from the small queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31; §2.4.2, directed multigraphs, p. 35. Vadhan describes unweighted
cuts and directed multigraphs. The weighted inverse characterization and small-query formula are
proved here. -/
theorem readout (w v : I → I → ℝ) :
    let deg := fun (a : I → I → ℝ) i ↦ ∑ j,if j=i then 0 else a i j
    let sym := fun (a : I → I → ℝ) i j ↦ a i j+a j i
    let small := ∀ i,cut w {i}=cut v {i}
    let pairs := ∀ i j,i≠j → cut w {i,j}=cut v {i,j}
    (∀ i,cut w {i}=deg w i) ∧
      (∀ i j,i≠j → sym w i j=cut w {i}+cut w {j}-cut w {i,j}) ∧
      ((∀ S,cut w S=cut v S) ↔ small ∧ pairs) ∧
      ((∀ S,cut w S=cut v S) ↔ (∀ i,deg w i=deg v i) ∧ ∀ i j,i≠j → sym w i j=sym v i j) := by
  classical
  intro deg sym small pairs
  let off := fun (a : I → I → ℝ) i j ↦ if i=j then 0 else a i j
  have row (a : I → I → ℝ) i : cut a {i}=deg a i := by
    dsimp [cut,deg]; rw [sum_singleton]; rw [show ({i}:Finset I)ᶜ=univ.erase i by ext; simp]
    rw [← sum_erase_add (f := fun j ↦ if j=i then 0 else a i j) univ (mem_univ i)]
    simp only [ite_true,add_zero]; apply sum_congr rfl; intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1]
  have eq (a : I → I → ℝ) (S : Finset I) :
      2*cut a S=2*(∑ i ∈ S,deg a i)-∑ i ∈ S,∑ j ∈ S,(off a i j+off a j i) := by
    have internal i (hi : i ∈ S) : (∑ j ∈ Sᶜ,a i j)=deg a i-∑ j ∈ S,off a i j := by
      have sp := sum_add_sum_compl S (fun j ↦ off a i j)
      have col : (∑ j ∈ Sᶜ,off a i j)=∑ j ∈ Sᶜ,a i j := sum_congr rfl fun j hj ↦
        ite_eq_right (fun (h : i=j) ↦ mem_compl.mp hj (h ▸ hi))
      rw [col] at sp; have all : (∑ j,off a i j)=deg a i := by
        dsimp [off,deg]; apply sum_congr rfl; intro j _; by_cases e : i=j
        · subst j; simp
        · simp [e,Ne.symm e]
      rw [all] at sp; linarith
    have e : cut a S=(∑ i ∈ S,deg a i)-∑ i ∈ S,∑ j ∈ S,off a i j := by
      dsimp [cut]; rw [sum_congr rfl internal,sum_sub_distrib]
    simp_rw [sum_add_distrib]; rw [sum_comm (f := fun i j ↦ off a j i)]; linarith
  have two (a : I → I → ℝ) i j (ne : i≠j) : sym a i j=cut a {i}+cut a {j}-cut a {i,j} := by
    have id := eq a {i,j}; simp [ne,ne.symm,off] at id; rw [row,row]; dsimp [sym]; linarith
  have criterion : ((∀ S,cut w S=cut v S) ↔
      (∀ i,deg w i=deg v i) ∧ ∀ i j,i≠j → sym w i j=sym v i j) := by
    constructor
    · intro h; exact ⟨fun i ↦ (row w i).symm.trans ((h _).trans (row v i)),fun i j ne ↦ by
        rw [two w i j ne,two v i j ne,h,h,h]⟩
    · rintro ⟨d,s⟩ S; have a := eq w S; have b := eq v S
      have pt i j : off w i j+off w j i=off v i j+off v j i := by
        by_cases e : i=j; · subst j; simp [off]
        simpa [off,e,Ne.symm e,sym] using s i j e
      simp_rw [pt,d] at a; linarith
  refine ⟨row w,two w,⟨?_,?_⟩,criterion⟩
  · intro z; exact ⟨fun i ↦ z _,fun i j _ ↦ z _⟩
  · rintro ⟨s,p⟩; apply criterion.mpr; exact ⟨fun i ↦ by rw [← row,← row,s],fun i j ne ↦ by
      rw [two w i j ne,two v i j ne,s,s,p i j ne]⟩

/-- **A directed cycle and its reverse have identical outgoing cuts.** On three
vertices the two cyclic orientations give distinct nonnegative arc tables, yet no
outgoing cut query distinguishes them, even when every subset is available.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31; §2.4.2, directed multigraphs, p. 35. Vadhan discusses directed
multigraph walks. The nonidentifiability witness for the directed cut observable is proved here.
-/
theorem cyclicWitness :
    ∃ w v : Fin 3 → Fin 3 → ℝ,w≠v ∧ (∀ i j,0≤w i j ∧ 0≤v i j) ∧ ∀ S,cut w S=cut v S := by
  let w := fun i j : Fin 3 ↦ if j=i+1 then (1:ℝ) else 0; let v := fun i j ↦ w j i
  refine ⟨w,v,?_,?_,(readout w v).2.2.2.mpr ⟨?_,?_⟩⟩
  · intro h; have e := congrFun (congrFun h 0) 1; norm_num [w,v] at e
  · intro i j; dsimp [v,w]; split_ifs <;> norm_num
  · intro i; fin_cases i <;> norm_num [w,v,Fin.sum_univ_succ]; decide
  · intro i j _; dsimp [v]; ring

end MathlibExt.Combinatorics.DirectedCutOracleEquivalence
