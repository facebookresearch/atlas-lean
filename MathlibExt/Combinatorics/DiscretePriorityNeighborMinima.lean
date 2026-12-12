/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Joint strict minima of neighboring priority tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122. Vadhan asks for a spectral upper bound on independence number. The
random-priority construction, including ties and overlapping neighborhoods, and its pair counts
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DiscretePriorityNeighborMinima
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Strictly first vertex in its neighborhood.** Give each vertex a priority in
an ordered finite alphabet. A vertex is selected only if its priority is strictly smaller
than every neighbor's. A tie with even one neighbor prevents selection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122. Vadhan describes an independent set as a vertex subset without an
internal edge. These priority comparisons define a particular vertex-selection rule. -/
@[reducible] def chosen {q : ℕ} (N : V → Finset V) (p : V → Fin q) (x : V) := ∀ j ∈ N x,p x < p j

/-- **Joint strict minima with shared neighbors and finite priority ties.** In a
finite loopless undirected graph choose independent uniform priorities in $\{0,\ldots,q-1\}$.
No adjacent vertices can both be selected. For two distinct nonadjacent marked vertices,
fix their priorities $a,b$. Each exclusive neighbor must exceed its own mark's priority;
each common neighbor must exceed both. The exact number of full assignments in this joint
event is the product of the allowed counts displayed below. Unconstrained vertices have
all $q$ choices. Summing over the two priorities counts the joint event without prescribing
them. For positive $q$, dividing by $q^{|V|}$ gives its probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122. Vadhan asks for an independence-number bound from spectral
expansion. The finite priority selection and pair counts here are proved here. -/
theorem joint (q : ℕ) (N : V → Finset V) (loop : ∀ i, i ∉ N i) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (x y : V) (ne : x ≠ y) :
    (∀ p : V → Fin q,y ∈ N x → ¬(chosen N p x ∧ chosen N p y)) ∧
      (y ∉ N x → let C := fun (a b : Fin q) i ↦
        if i=x ∨ i=y then 1
        else if i ∈ N x then (if i ∈ N y then q-(max a.val b.val+1) else q-(a.val+1))
        else if i ∈ N y then q-(b.val+1) else q
      let event := fun (p : V → Fin q) ↦ chosen N p x ∧ chosen N p y
      (∀ a b : Fin q,#{p : V → Fin q | p x=a ∧ p y=b ∧ event p}=∏ i,C a b i) ∧
        #{p : V → Fin q | event p}=∑ a : Fin q,∑ b : Fin q,∏ i,C a b i) := by
  classical
  refine ⟨fun p adj ⟨h,k⟩ ↦ (lt_asymm (h y adj) (k x ((sym x y).mp adj))),?_⟩
  intro sep C event
  have sep' : x ∉ N y := fun h ↦ sep ((sym x y).mpr h)
  have tail (m : Fin q) : #{v : Fin q | m < v}=q-(m.val+1) := by
    have eq : univ.filter (fun v : Fin q ↦ m < v)=Ioi m := by ext; simp
    rw [eq,Fin.card_Ioi]; omega
  have partition (a b : Fin q) : #{p : V → Fin q | p x=a ∧ p y=b ∧ event p}=∏ i,C a b i := by
    let row := fun i (v : Fin q) ↦ (i=x → v=a) ∧ (i=y → v=b) ∧ (i ∈ N x → a < v) ∧ (i ∈ N y → b < v)
    have equival (p : V → Fin q) : (p x=a ∧ p y=b ∧ event p) ↔ ∀ i,row i (p i) := by
      dsimp only [row,event,chosen]; constructor
      · rintro ⟨rfl,rfl,lo,hi⟩ i; exact ⟨fun h ↦ congrArg p h,fun h ↦ congrArg p h,lo i,hi i⟩
      · intro h; have e := (h x).1 rfl; have f := (h y).2.1 rfl
        exact ⟨e,f,fun j hj ↦ e ▸ (h j).2.2.1 hj,fun j hj ↦ f ▸ (h j).2.2.2 hj⟩
    have count i : (∑ v : Fin q,if row i v then 1 else 0)=C a b i := by
      by_cases ex : i=x
      · subst i; simp [row,C,ne,loop,sep']
      · by_cases ey : i=y
        · subst i; simp [row,C,ne.symm,loop,sep]
        · by_cases nx : i ∈ N x <;> by_cases ny : i ∈ N y <;>
            simp [row,C,ex,ey,nx,ny,← max_lt_iff,tail,Fin.val_max]
    have mul (p : V → Fin q) : (if ∀ i,row i (p i) then 1 else 0)=
        ∏ i,if row i (p i) then 1 else 0 := by
      split_ifs with ok
      · symm; apply prod_eq_one; intro i _; simp [ok i]
      · push Not at ok; obtain ⟨i,hi⟩ := ok; symm; exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
    rw [card_filter]; simp_rw [equival,mul]
    rw [← Fintype.prod_sum (fun i (v : Fin q) ↦ if row i v then (1:ℕ) else 0)]
    simp_rw [count]
  refine ⟨partition,?_⟩; simp_rw [← partition,card_filter]
  let f := fun (a b : Fin q) (p : V → Fin q) ↦ if p x=a ∧ p y=b ∧ event p then 1 else 0
  change _=∑ a,∑ b,∑ p,f a b p
  have inner a : (∑ b,∑ p,f a b p)=∑ p,∑ b,f a b p := sum_comm
  simp_rw [inner]; rw [sum_comm (f := fun a p ↦ ∑ b,f a b p)]; apply sum_congr rfl; intro p _
  by_cases hp : event p
  · have term a b : f a b p=if p x=a then (if p y=b then 1 else 0) else 0 := by
      dsimp [f]; split_ifs <;> simp_all
    simp_rw [term]; simp [hp,Finset.sum_ite_irrel]
  · simp [f,hp]

end MathlibExt.Combinatorics.DiscretePriorityNeighborMinima
