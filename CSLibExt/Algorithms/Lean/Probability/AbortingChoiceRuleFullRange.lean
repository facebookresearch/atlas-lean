/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-! # Complete range of an aborting independent-nomination register -/

@[expose] public section
namespace ReturnRange
open Finset

/-- **Independent nominations are exposed one label at a time, without losing the active set.**
From a given set of already active names, consult every site in a finite row
in the stated order. At each site use its individual probability in the closed
unit interval to insert it, independently of all other bits. The final payoff
may be any real function of the resulting set; the empty row pays it directly.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies independent
random choices. The active-set register is local. Defined here. -/
noncomputable def draw {I : Type*} [DecidableEq I] (p : I → unitInterval) :
    List I → (Finset I → ℝ) → Finset I → ℝ
  | [],f,S => f S
  | i::l,f,S => (1-p i)*draw p l f S+p i*draw p l f (insert i S)

private theorem startGate {I : Type*} [DecidableEq I] (i : I) (f : Finset I → ℝ)
    (regular : ∀ S T, i ∈ S → S ⊆ T → f T ≤ f S) (p : I → unitInterval)
    (l : List I) (S T : Finset I) (m : i ∈ S) (sub : S ⊆ T) : draw p l f T ≤ draw p l f S := by
  induction l generalizing S T with
  | nil => exact regular S T m sub
  | cons k l ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih S T m sub) (sub_nonneg.mpr (p k).2.2))
      (mul_le_mul_of_nonneg_left (ih _ _ (mem_insert_of_mem m) (insert_subset_insert k sub))
        (p k).2.1)

private theorem monotoneGate {I : Type*} [DecidableEq I] (i : I) (f : Finset I → ℝ)
    (regular : ∀ S T, i ∈ S → S ⊆ T → f T ≤ f S) (p q : I → unitInterval) (le : p ≤ q)
    (l : List I) (S T : Finset I) (m : i ∈ S) (sub : S ⊆ T) : draw q l f T≤draw p l f S := by
  induction l generalizing S T with
  | nil => exact regular S T m sub
  | cons j l ih =>
    have a:=ih S T m sub
    have b:=ih (insert j S) (insert j T) (mem_insert_of_mem m) (insert_subset_insert _ sub)
    have less:=startGate i f regular p l S (insert j S) m (subset_insert ..)
    have lq : (p j:ℝ)≤q j := le j
    dsimp only [draw]; apply (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (q j).2.2))
      (mul_le_mul_of_nonneg_left b (q j).2.1)).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr lq) (sub_nonneg.mpr less)]

private theorem nonneg {I : Type*} [DecidableEq I] (p : I → unitInterval) (l : List I)
    (f : Finset I → ℝ) (h : ∀ S, 0 ≤ f S) (S : Finset I) : 0≤draw p l f S := by
  induction l generalizing S with
  | nil => exact h S
  | cons i l ih => exact add_nonneg (mul_nonneg (sub_nonneg.mpr (p i).2.2) (ih S))
                       (mul_nonneg (p i).2.1 (ih _))

private theorem normalize {I : Type*} [Fintype I] [DecidableEq I] (p : I → unitInterval)
    (f : I → Finset I → ℝ) (empty : ∀ i, f i ∅ = 0)
    (sum : ∀ S : Finset I, S.Nonempty → ∑ i,f i S=1) (l : List I) (S : Finset I) :
    (∑ i,draw p l (f i) S)=1-(if S=∅ then (l.map (fun j => 1-(p j:ℝ))).prod else 0) := by
  induction l generalizing S with
  | nil =>
    by_cases m : S=∅
    · subst S; simp [draw,empty]
    · simpa [draw,m] using sum S (nonempty_iff_ne_empty.mpr m)
  | cons i l ih =>
    simp only [draw,sum_add_distrib,←mul_sum,ih,List.map_cons,List.prod_cons]
    simp only [Finset.insert_ne_empty,ite_false,sub_zero]; split_ifs <;> ring

private theorem conditional {I : Type*} [DecidableEq I] (p : I → unitInterval) (i : I)
    (f : Finset I → ℝ) (zero : ∀ S, i ∉ S → f S = 0) (l : List I) (nd : l.Nodup)
    (mem : i ∈ l) (S : Finset I) (off : i ∉ S) :
    draw p l f S=p i*draw p l f (insert i S) := by
  have none l (m : i ∉ l) (S : Finset I) (o : i ∉ S) : draw p l f S=0 := by
    induction l generalizing S with
    | nil => exact zero S o
    | cons j l ih =>
      have ne : i≠j := fun eq => m (by simp [eq])
      have rest : i ∉ l := fun e => m (List.mem_cons_of_mem _ e)
      simp [draw,ih rest S o,ih rest (insert j S) (by simp [ne,o])]
  induction l generalizing S with
  | nil => simp at mem
  | cons j l ih =>
    by_cases eq : i=j
    · subst j; rw [draw,draw,none l (List.nodup_cons.mp nd).1 S off,Finset.insert_idem]; ring
    · have after:=(List.mem_cons.mp mem).resolve_left eq
      have a:=ih (List.nodup_cons.mp nd).2 after S off
      have b:=ih (List.nodup_cons.mp nd).2 after (insert j S) (by simp [eq,off])
      rw [draw,draw,a,b,Finset.insert_comm i j]; ring

private noncomputable def adjust (s a : ℝ) (sp : 0 < s) : unitInterval :=
  if h : s≤a then ⟨s/a,(div_pos sp (sp.trans_le h)).le,(div_le_one (sp.trans_le h)).mpr h⟩
  else 1

private theorem adj_le (s : ℝ) (pos : 0 < s) (a b : ℝ) (le : b ≤ a) :
    adjust s a pos ≤ adjust s b pos := by
  by_cases m : s≤b
  · have n:=m.trans le; simp only [adjust,m,n,↓reduceDIte]
    exact div_le_div_of_nonneg_left pos.le (pos.trans_le m) le
  · have r : adjust s b pos=1 := by simp [adjust,m]
    rw [r]; exact (adjust s a pos).2.2

private theorem fixed {I : Type*} [Fintype I] (a : I → (I → unitInterval) → ℝ)
    (nn : ∀ i p, 0 ≤ a i p) (ant : ∀ i, Antitone (a i))
    (mass : ∀ p : I → unitInterval,(∑ i,(p i:ℝ)*a i p)=1-∏ i,(1-(p i:ℝ)))
    (s : I → ℝ) (sp : ∀ i,0<s i) (under : (∑ i,s i)<1) :
    ∃ p : I → unitInterval, (∀ i,0<(p i:ℝ) ∧ (p i:ℝ)<1 ∧ (p i:ℝ)*a i p=s i) ∧
      ∀ q : I → unitInterval, (∀ i,s i≤(q i:ℝ)*a i q) →
        p≤q ∧ (∀ i,s i<(q i:ℝ)*a i q → p i<q i) ∧ ((∀ i,(q i:ℝ)*a i q=s i) → q=p) := by
  classical
  let T : (I → unitInterval) →o (I → unitInterval) :=
    ⟨fun p i => adjust (s i) (a i p) (sp i),fun p q le i => adj_le _ _ _ _ (ant i le)⟩
  let p:=T.lfp
  have update i : adjust (s i) (a i p) (sp i)=p i := congrFun T.map_lfp i
  have cap i : (p i:ℝ)*a i p≤s i := by
    by_cases h : s i≤a i p
    · have nz:=(sp i).trans_le h; rw [←update]; simp [adjust,h,ne_of_gt nz]
    · rw [←update]; simp [adjust,h,le_of_not_ge h]
  have inside i : (p i:ℝ)<1 := by
    by_contra! hi; have eq : (p i:ℝ)=1 := le_antisymm (p i).2.2 hi
    have zero : (∏ i, (1-(p i:ℝ)))=0 := prod_eq_zero (mem_univ i) (by rw [eq]; ring)
    have m:=mass p; rw [zero,sub_zero] at m
    have l:=sum_le_sum (s:=univ) (fun i _ => cap i); linarith
  have fit i : 0<(p i:ℝ) ∧ (p i:ℝ)*a i p=s i := by
    have h : s i≤a i p := by by_contra bad; have e:=update i; simp [adjust,bad] at e
                             have u : (p i:ℝ)=1 := congrArg Subtype.val e.symm; linarith [inside i]
    have ap:=(sp i).trans_le h; have e:=congrArg Subtype.val (update i).symm
    simp only [adjust,h,↓reduceDIte] at e; rw [e]
    exact ⟨div_pos (sp i) ap,div_mul_cancel₀ _ ap.ne'⟩
  refine ⟨p,fun i => ⟨(fit i).1,inside i,(fit i).2⟩,?_⟩
  intro q major; have le : p≤q := by
    apply T.lfp_le; intro i; have m:=major i; have ai:=nn i q
    have top:=mul_le_mul_of_nonneg_right (q i).2.2 ai; rw [one_mul] at top
    have h:=m.trans top; change adjust (s i) (a i q) (sp i)≤q i
    change ((adjust (s i) (a i q) (sp i):unitInterval):ℝ) ≤ q i
    simpa [adjust,h] using (div_le_iff₀ ((sp i).trans_le h)).mpr m
  refine ⟨le,?_,?_⟩
  · intro i strict; apply lt_of_le_of_ne (le i); intro eq
    have l:=mul_le_mul_of_nonneg_left (ant i le) (p i).2.1; rw [←eq] at strict
    linarith [(fit i).2]
  · intro equal; funext i; apply le_antisymm _ (le i); by_contra! lt
    have prodlt : (∏ j,(1-(q j:ℝ))) < ∏ j,(1-(p j:ℝ)) := by
      by_cases endpoint : ∃ j,(q j:ℝ)=1
      · obtain ⟨j,h⟩:=endpoint; rw [prod_eq_zero (mem_univ j) (by rw [h]; ring)]
        exact prod_pos (fun i _ => sub_pos.mpr (inside i))
      · apply Finset.prod_lt_prod₀
        · intro j _; exact sub_pos.mpr (lt_of_le_of_ne (q j).2.2 (fun h => endpoint ⟨j,h⟩))
        · intro j _; exact sub_le_sub_left (show (p j:ℝ)≤q j from le j) 1
        · exact ⟨i,mem_univ i,sub_lt_sub_left (show (p i:ℝ)<q i from lt) 1⟩
    have qsum:=mass q; simp_rw [equal] at qsum
    have psum:=mass p; simp_rw [fun i => (fit i).2] at psum
    linarith

/-- **Every positive subprobability vector is realized by one interior nomination profile.**
The finite roster contains every label exactly once. Each name independently
activates at its own probability. A known rule gives nonnegative shares to
active labels summing to one on every nonempty set, never selects an inactive
label, and cannot raise a surviving label's share by adding competitors. Empty
sets produce silence. Prescribe positive real winning masses whose sum is less
than one. Exactly one profile produces those masses, and it has all nomination
probabilities strictly between zero and one. Any other profile with weakly
larger winning masses has weakly larger probabilities in every coordinate,
strictly so at every strictly increased mass. Thus any fixed strictly positive
conditional histogram can have *every* overall return probability in (0,1),
with each nomination probability increasing strictly with the return scale.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent
randomized decisions. The range and scale comparison are local. Proved here. -/
theorem fullRange {I : Type*} [Fintype I] [DecidableEq I] (l : List I) (nd : l.Nodup)
    (roster : ∀ i, i ∈ l) (rule : I → Finset I → ℝ) (nn : ∀ i S, 0 ≤ rule i S)
    (off : ∀ i S, i ∉ S → rule i S = 0) (one : ∀ S : Finset I, S.Nonempty → (∑ i, rule i S) = 1)
    (regular : ∀ i S T, i ∈ S → S ⊆ T → rule i T ≤ rule i S)
    (s : I → ℝ) (sp : ∀ i, 0 < s i) (less : (∑ i,s i)<1) :
    let win:=fun p i => draw p l (rule i) ∅
    ∃ p : I → unitInterval, (∀ i, 0 < (p i:ℝ) ∧ (p i:ℝ)<1 ∧ win p i=s i) ∧
      ∀ q : I → unitInterval,(∀ i, s i≤win q i) →
        p≤q ∧ (∀ i, s i<win q i → p i<q i) ∧ ((∀ i,win q i=s i) → q=p) := by
  intro win
  let a:=fun i (p : I → unitInterval) => draw p l (rule i) {i}
  have factor (p : I → unitInterval) i : win p i=(p i:ℝ)*a i p := by
    simpa [win,a] using conditional p i (rule i) (off i) l nd (roster i) ∅ (by simp)
  have ax i : Antitone (a i) := fun p q h =>
    monotoneGate i _ (regular i) p q h l {i} {i} (by simp) Subset.rfl
  have mass (p : I → unitInterval) : (∑ i,(p i:ℝ)*a i p)=1-∏ i,(1-(p i:ℝ)) := by
    simp_rw [←factor]; have h:=normalize p rule (fun i => off i ∅ (by simp)) one l ∅
    have whole : l.toFinset=univ := by ext i; simp [roster i]
    simpa [win,←List.prod_toFinset _ nd,whole] using h
  obtain ⟨p,h,k⟩:=fixed a (fun i p => nonneg p l _ (nn i) _) ax mass s sp less
  refine ⟨p,?_,?_⟩
  · simpa only [factor] using h
  · simpa only [factor] using k

end ReturnRange
