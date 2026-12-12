/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Joint owners under a shared random witness order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and its first-clause assignment, pp. 29–30. Vadhan singles out the first
satisfied clause in counting a DNF. Randomizing the common order and computing both labeled owners
is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.JointFirstWitnessOwners
open Finset Equiv
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Ownership under a clause order.** The seed permutation assigns distinct ranks
to clauses. A candidate owns a point when it belongs to its witness set and no witness
has smaller rank. An empty witness set has no owner.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and its first-clause assignment, pp. 29–30. Vadhan uses the first satisfied
clause as the owner of a satisfying assignment. Here the common priority ordering is sampled
uniformly. -/
abbrev wins (σ : Perm I) (S : Finset I) (a : I) := a ∈ S ∧ ∀ b ∈ S,σ a ≤ σ b

private noncomputable def pick (σ : Perm I) (S : Finset I) (hs : S.Nonempty) :=
  Classical.choose (exists_min_image S σ hs)

omit [Fintype I] in
private theorem spec (σ : Perm I) (S : Finset I) (hs : S.Nonempty) a :
    pick σ S hs=a ↔ wins σ S a := by
  have h := Classical.choose_spec (exists_min_image S σ hs)
  change pick σ S hs ∈ S ∧ (∀ b ∈ S,σ (pick σ S hs)≤σ b) at h
  constructor
  · rintro rfl; exact h
  · intro v; exact σ.injective (le_antisymm (h.2 _ v.1) (v.2 _ h.1))

omit [Fintype I] in
private theorem stable (S : Finset I) {a b : I} (ha : a ∈ S) (hb : b ∈ S) {j : I} (hj : j ∈ S) :
    swap a b j ∈ S := by
  by_cases ja : j=a <;> by_cases jb : j=b <;> simp [swap_apply_def,ja,jb,ha,hb,hj]

private theorem slice (S : Finset I) (a : I) (ha : a ∈ S) (E : Finset (Perm I))
    (perm : ∀ u ∈ S, ∀ v ∈ S, ∀ σ : Perm I, σ * swap u v ∈ E ↔ σ ∈ E) :
    (#(E.filter (fun σ ↦ wins σ S a)):ℝ)=(E.card:ℝ)/S.card := by
  classical
  let N := fun b : I ↦ #(E.filter (fun σ ↦ wins σ S b))
  have eq b (hb : b ∈ S) : N a=N b := by
    apply card_equiv (Equiv.mulRight (swap a b)); intro σ
    simp only [mem_filter,Equiv.coe_mulRight,perm a ha b hb,wins,Perm.mul_apply,
      Equiv.swap_apply_right,ha,hb,true_and]; constructor
    · rintro ⟨mem,h⟩; exact ⟨mem,fun j hj ↦ h _ (stable S ha hb hj)⟩
    · rintro ⟨mem,h⟩; exact ⟨mem,fun j hj ↦ by simpa using h (swap a b j) (stable S ha hb hj)⟩
  have mass : (∑ b ∈ S,N b)=E.card := by
    dsimp [N]; simp_rw [card_filter]; rw [sum_comm]; have h (σ : Perm I) :
        (∑ b ∈ S,if wins σ S b then 1 else 0)=1 := by
      let hs : S.Nonempty := ⟨a,ha⟩; simp_rw [← spec σ S hs]; simp [((spec σ S hs _).mp rfl).1]
    simp_rw [h,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl (fun b hb ↦ (eq b hb).symm),sum_const,smul_eq_mul] at mass
  have pos : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
  apply (eq_div_iff pos.ne').mpr; rw [mul_comm]; exact_mod_cast mass

/-- **Full two-point first-witness law.** For finite nonempty witness sets $A,B$
under one uniformly random ordering, fix putative owners $a\in A$ and $b\in B$. Equal
owners occur with probability $1/|A\cup B|$. For distinct owners the probability is
$1/|A\cup B|$ times the sum of $1/|B|$ if $a\notin B$ and $1/|A|$ if $b\notin A$.
In particular two distinct shared witnesses cannot be the respective owners. The
formula below gives counts by multiplying these probabilities by the number of orders.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and its first-clause assignment, pp. 29–30. Vadhan chooses the first
satisfied clause in a fixed order. The complete labeled two-owner distribution under a common
random order is proved here. -/
theorem joint (A B : Finset I) (a b : I) (ha : a ∈ A) (hb : b ∈ B) :
    let U := A ∪ B; let c := (Fintype.card (Perm I):ℝ)/U.card
    (#{σ : Perm I | wins σ A a ∧ wins σ B b}:ℝ)=if a=b then c else
      (if a ∈ B then 0 else c/B.card)+(if b ∈ A then 0 else c/A.card) := by
  classical
  intro U c
  have root q (hq : q ∈ U) : (#{σ : Perm I | wins σ U q}:ℝ)=c := by
    simpa [c] using slice U q hq univ (by simp)
  have below (T : Finset I) (sub : T ⊆ U) (v q : I) (hv : v ∈ T) (hq : q ∈ U) (out : q ∉ T) :
      (#{σ : Perm I | wins σ U q ∧ wins σ T v}:ℝ)=c/T.card := by
    let E := univ.filter fun σ : Perm I ↦ wins σ U q
    have inv i (hi : i ∈ T) j (hj : j ∈ T) (σ : Perm I) : σ*swap i j ∈ E ↔ σ ∈ E := by
      have qi : q≠i := fun eq ↦ out (eq ▸ hi); have qj : q≠j := fun eq ↦ out (eq ▸ hj)
      simp only [E,mem_filter,mem_univ,true_and,wins,hq,Perm.mul_apply,swap_apply_of_ne_of_ne qi qj]
      exact ⟨fun h u hu ↦ by simpa using h (swap i j u) (stable U (sub hi) (sub hj) hu),
        fun h u hu ↦ h _ (stable U (sub hi) (sub hj) hu)⟩
    have res := slice T v hv E inv; dsimp [E] at res; rw [filter_filter,root q hq] at res; exact res
  by_cases eq : a=b
  · subst b; rw [ite_eq_left rfl,← root a (mem_union_left _ ha)]; congr 2; ext σ
    simp only [mem_filter,mem_univ,true_and,wins,U,mem_union]; constructor <;> grind
  · rw [ite_eq_right eq]; let f := fun (σ : Perm I) ↦ a ∉ B ∧ wins σ U a ∧ wins σ B b
    let g := fun (σ : Perm I) ↦ b ∉ A ∧ wins σ U b ∧ wins σ A a
    have pt σ : (wins σ A a ∧ wins σ B b) ↔ f σ ∨ g σ := by
      have ne : σ a≠σ b := fun e ↦ eq (σ.injective e)
      dsimp [f,g,wins,U]; simp only [mem_union]
      rcases lt_or_gt_of_ne ne with h|h <;> constructor <;> grind
    have dj : Disjoint (univ.filter f) (univ.filter g) := by
      apply disjoint_left.mpr; intro σ sf sg
      have x := (mem_filter.mp sf).2.2.1; have y := (mem_filter.mp sg).2.2.1
      exact eq (σ.injective (le_antisymm (x.2 b y.1) (y.2 a x.1)))
    have union : univ.filter (fun σ ↦ wins σ A a ∧ wins σ B b)=univ.filter f ∪ univ.filter g := by
      ext σ; simp [pt]
    rw [union,card_union_of_disjoint dj,Nat.cast_add]; congr 1
    · by_cases h : a ∈ B
      · simp [f,h]
      · simpa [f,h] using below B subset_union_right b a hb (mem_union_left _ ha) h
    · by_cases h : b ∈ A
      · simp [g,h]
      · simpa [g,h] using below A subset_union_left a b ha (mem_union_right _ hb) h

end MathlibExt.Combinatorics.JointFirstWitnessOwners
