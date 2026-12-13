/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-! # Component sizes in a design of pair XOR queries -/

@[expose] public section
namespace SliceComponents
open Finset

/-- **A two-site test reports the exclusive or of the membership bits of its endpoints.**
The hidden active set is finite. A ticket uses two named sites and reports
one bit. Reversing the endpoints does not change the reply, and a loop has
constant false reply. Cardinality information is separate from this reading.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies bit queries.
The pair-parity experiment is local. Defined here. -/
def answer {I : Type*} [DecidableEq I] (S : Finset I) (i j : I) := decide (i ∈ S) ^^ decide (j ∈ S)

private theorem change {I : Type*} [DecidableEq I] (S T : Finset I) (i j : I) :
    answer S i j=answer T i j ↔ ((i ∈ S ↔ i ∈ T) ↔ (j ∈ S ↔ j ∈ T)) := by
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> by_cases c : j ∈ S <;>
    by_cases d : j ∈ T <;> simp [answer,a,b,c,d]

private theorem balanced {I : Type*} [Fintype I] (k : ℕ) (D : Finset I) :
    (∃ S T : Finset I, S.card=k ∧ T.card=k ∧ ∀ i,i ∈ D ↔ ¬(i ∈ S ↔ i ∈ T)) ↔
      Even D.card ∧ D.card ≤ 2*min k (Fintype.card I-k) ∧ k≤Fintype.card I := by
  classical
  constructor
  · rintro ⟨S,T,sz,tz,cut⟩
    have a:=card_sdiff_add_card_inter S T; have b:=card_sdiff_add_card_inter T S
    rw [inter_comm T S,tz] at b; rw [sz] at a
    have eq : D=(S\T)∪(T\S) := by ext i; simp only [cut,mem_union,mem_sdiff]; tauto
    have dis : Disjoint (S\T) (T\S) :=
      disjoint_left.mpr (fun _ m h => (mem_sdiff.mp m).2 (mem_sdiff.mp h).1)
    rw [eq,card_union_of_disjoint dis]; have ub:=card_le_univ (S∪T)
    have union:=card_union_add_card_inter S T; rw [sz,tz] at union
    exact ⟨⟨(S\T).card,by omega⟩,by omega,by omega⟩
  · rintro ⟨⟨d,sz⟩,small,room⟩
    obtain ⟨A,sub,asize⟩:=exists_subset_card_eq (s:=D) (n:=d) (by omega)
    obtain ⟨B,bsub,bsize⟩:=exists_subset_card_eq (s:=univ\D) (n:=k-d) (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
    have off : Disjoint B D := disjoint_left.mpr (fun _ m => (mem_sdiff.mp (bsub m)).2)
    have x : Disjoint A B := (off.mono_right sub).symm
    have y : Disjoint (D\A) B := (off.mono_right sdiff_subset).symm
    refine ⟨A∪B,(D\A)∪B,?_,?_,?_⟩
    · rw [card_union_of_disjoint x,asize,bsize]; omega
    · rw [card_union_of_disjoint y,card_sdiff_of_subset sub,asize,bsize]; omega
    · intro i; simp only [mem_union,mem_sdiff]
      have dis : i ∈ B → i ∉ D := fun m => disjoint_left.mp off m
      have incl : i ∈ A → i ∈ D := fun m => sub m
      tauto

/-- **Exact-weight secrets are separated exactly when neither small even obstruction occurs.**
On finitely many named sites, the hidden active set has known size k, between
zero and the population size. The tested endpoint relation may be directed;
name its undirected connected components by a finite surjective map. Write u
for the smaller of k and its complementary weight. Every two distinct secrets
of that weight give different reply tables precisely when every component of
even size is larger than twice u, and the sizes of any two distinct odd
components sum to more than twice u. Isolated sites count as components.
When either obstruction is present, actual equal-weight secrets yield the
same replies, not merely a formal difference of the wrong weight.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies bit probes. The
fixed-slice component obstruction is local. Proved here. -/
theorem criterion {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (edge : I → I → Prop) (c : I → C) (onto : Function.Surjective c)
    (components : ∀ i j, c i = c j ↔ Relation.EqvGen edge i j) (k : ℕ) (room : k ≤ Fintype.card I) :
    let size := fun a => (univ.filter (fun i => c i=a)).card
    let B := 2*min k (Fintype.card I-k)
    (∀ S T : Finset I, S.card=k → T.card=k → (∀ i j,edge i j → answer S i j=answer T i j) → S=T) ↔
      (∀ a,Even (size a) → B<size a) ∧
      ∀ a b,a≠b → Odd (size a) → Odd (size b) → B<size a+size b := by
  classical
  intro size B
  let pre:=fun (K : Finset C) => univ.filter (fun i => c i ∈ K)
  have sz K : (pre K).card=∑ a ∈ K,size a := (sum_card_fiberwise_eq_card_filter univ K c).symm
  have test : (∀ S T : Finset I, S.card=k → T.card=k →
      (∀ i j,edge i j → answer S i j=answer T i j) → S=T) ↔
      ∀ K : Finset C, K.Nonempty → Even (∑ a ∈ K,size a) → B<∑ a ∈ K,size a := by
    constructor
    · intro sep K non even; by_contra! small
      obtain ⟨S,T,ss,ts,mask⟩:=(balanced k (pre K)).mpr ⟨(sz K) ▸ even,(sz K) ▸ small,room⟩
      have member i : c i ∈ K ↔ ¬(i ∈ S ↔ i ∈ T) := by simpa [pre] using mask i
      have eq:=sep S T ss ts (fun i j ed => (change S T i j).mpr (by
        have same:=(components i j).mpr (Relation.EqvGen.rel _ _ ed)
        have a:=member i; have b:=member j; rw [same] at a; tauto))
      obtain ⟨a,am⟩:=non; obtain ⟨i,rfl⟩:=onto a; have no:=(member i).mp am; simp [eq] at no
    · intro rule S T ss ts agree
      let D:=univ.filter (fun i => ¬(i ∈ S ↔ i ∈ T)); let K:=D.image c
      have mem i : i ∈ D ↔ ¬(i ∈ S ↔ i ∈ T) := by simp [D]
      have mask : pre K=D := by
        ext i; simp only [pre,mem_filter,mem_univ,true_and,K,mem_image]; constructor
        · rintro ⟨j,jm,eq⟩; have path:=(components j i).mp eq
          have same : (j ∈ S ↔ j ∈ T) ↔ (i ∈ S ↔ i ∈ T) := by
            clear jm eq
            induction path with
            | rel a b h => exact (change S T a b).mp (agree a b h)
            | refl => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih jk => exact ih.trans jk
          exact (mem i).2 (fun h => (mem j).1 jm (same.mpr h))
        · intro m; exact ⟨i,m,rfl⟩
      obtain ⟨even,small,_⟩:=(balanced k D).mp ⟨S,T,ss,ts,mem⟩
      by_contra ne; obtain ⟨i,im⟩ : ∃ i,i ∈ D := by
        by_contra! no; apply ne; ext j; have a:=mem j; grind
      have some : K.Nonempty := ⟨c i,mem_image_of_mem c im⟩
      rw [←mask,sz] at even small; exact (rule K some even).not_ge small
  rw [test]; constructor
  · intro rule; constructor
    · intro a even; simpa using rule {a} (singleton_nonempty _) (by simpa using even)
    · intro a b ne ao bo; simpa [sum_pair ne] using rule {a,b} (by simp) (by
        rw [sum_pair ne]; exact ao.add_odd bo)
  · rintro ⟨single,pairs⟩ K non even
    by_cases has : ∃ a ∈ K,Even (size a)
    · obtain ⟨a,m,e⟩:=has; exact (single a e).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) m)
    · obtain ⟨a,am⟩:=non
      have odd i (m : i ∈ K) : Odd (size i) := Nat.not_even_iff_odd.mp (fun ev => has ⟨i,m,ev⟩)
      obtain ⟨b,bm,ne⟩ : ∃ b ∈ K,b≠a := by
        by_contra! none; have eq : K={a} := by
          ext x; rw [mem_singleton]; exact ⟨fun m => none x m,fun e => e ▸ am⟩
        rw [eq,sum_singleton] at even; exact has ⟨a,am,even⟩
      have sub : ({a,b}:Finset C)⊆K := by
        intro x hx; rcases mem_insert.mp hx with rfl|m; · exact am
        exact (mem_singleton.mp m) ▸ bm
      have ub:=sum_le_sum_of_subset_of_nonneg (f:=size) sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair ne.symm] at ub; exact (pairs a b ne.symm (odd a am) (odd b bm)).trans_le ub

private theorem halfLower (n u : ℕ) (x : Fin (n + 2) → ℕ)
    (pair : ∀ i j, i ≠ j → u ≤ x i + x j) : u/2+(n+1)*((u+1)/2)≤∑ i,x i := by
  classical
  let h:=u/2; let m:=(u+1)/2; change h+(n+1)*m≤_
  have halves : u=h+m := by dsimp [h,m]; omega
  by_cases all : ∀ i,m≤x i
  · have low:=sum_le_sum (s:=(univ:Finset (Fin (n+2)))) (fun i _ => all i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
    have l : h≤m := by dsimp [h,m]; omega
    change (n+2)*m≤_ at low
    rw [show (n+2)*m=(n+1)*m+m by ring] at low; omega
  push Not at all; obtain ⟨i,im⟩:=all; have ih : x i≤h := by dsimp [h,m] at *; omega
  have rest j (jm : j ∈ univ.erase i) : m+(h-x i)≤x j := by
    have p:=pair i j (mem_erase.mp jm).1.symm; omega
  have low:=sum_le_sum rest
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    show n+2-1=n+1 by omega,nsmul_eq_mul,Nat.mul_add] at low
  change (n+1)*m+(n+1)*(h-x i)≤_ at low
  rw [show (n+1)*(h-x i)=n*(h-x i)+(h-x i) by ring] at low
  have end':=sum_erase_add univ x (mem_univ i); omega

/-- **Parity fixes the sharp population cost for a given number of odd and even query components.**
Let u be the smaller layer weight, and prescribe n plus two odd components
and b even components. Positive even components must each use at least two u
plus two sites. For odd components, write each size as one plus twice its
half-size rounded down. To separate the known-weight layer, the half-sizes of two distinct odd
components must sum to at least u. The least total population is attained by
one odd half-size floor of u over two and n plus one half-sizes ceiling of u
over two, with all even components at their lower bound. Every larger total
of the same parity is attained; no other total is. Any such allocation can
be implemented by a star within each component, costing its size minus one
queries. With zero or one odd component there are no pairwise odd constraints.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint draft supplies bit probes.
The finite population frontier is local. Proved here. -/
theorem capacity (n b u N : ℕ) :
    let floor := 2*(u/2+(n+1)*((u+1)/2))+(n+2)+2*b*(u+1)
    (∃ x : Fin (n+2) → ℕ, ∃ y : Fin b → ℕ,
      (∀ i j,i≠j → u≤x i+x j) ∧ (∀ i,u+1≤y i) ∧
      N=(∑ i,(2*x i+1))+∑ i,2*y i) ↔ ∃ d : ℕ,N=floor+2*d := by
  classical
  intro floor; let h:=u/2; let m:=(u+1)/2
  have halves : u=h+m := by dsimp [h,m]; omega
  have le : h≤m := by dsimp [h,m]; omega
  have expand (x : Fin (n+2) → ℕ) (y : Fin b → ℕ) :
      (∑ i,(2*x i+1))+(∑ i,2*y i)=2*(∑ i,x i)+(n+2)+2*∑ i,y i := by
    simp [sum_add_distrib,←mul_sum]
  constructor
  · rintro ⟨x,y,ox,ey,sz⟩
    have lower:=halfLower n u x ox; have ev:=sum_le_sum (s:=(univ:Finset (Fin b))) (fun i _ => ey i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ev
    refine ⟨((∑ i,x i)-(h+(n+1)*m))+((∑ i,y i)-b*(u+1)),?_⟩
    change h+(n+1)*m≤_ at lower; change b*(u+1)≤_ at ev
    rw [expand] at sz; change N=2*(h+(n+1)*m)+(n+2)+2*b*(u+1)+_
    rw [Nat.mul_assoc 2 b (u+1)]; omega
  · rintro ⟨d,eq⟩; let x:=fun i : Fin (n+2) => if i=0 then h+d else m
    refine ⟨x,fun _ => u+1,?_,fun _ => le_rfl,?_⟩
    · intro i j ne; by_cases a : i=0 <;> by_cases b : j=0 <;> simp_all [x]; omega
    · rw [expand,Fin.sum_univ_succ]; simp [x,eq,floor,h,m]; ring

/-- **Zero or one odd component costs only its own minimum, with the same parity restriction.**
For any positive number b of even components, each must use at least two u
plus two sites, and extra sites can be assigned in pairs. One odd component
alongside any number of even ones needs only a single site of its own, as
there is no second odd block to challenge it. Its size can absorb all pairs
of surplus sites. The case of no components realizes only an empty roster.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input queries. The
boundary capacities are local. Proved here. -/
theorem boundary (b u N : ℕ) :
    ((∃ y : Fin (b+1) → ℕ, (∀ i,u+1≤y i) ∧ N=∑ i,2*y i) ↔
      ∃ d : ℕ,N=2*((b+1)*(u+1))+2*d) ∧
    ((∃ x : ℕ, ∃ y : Fin b → ℕ,(∀ i,u+1≤y i) ∧ N=2*x+1+∑ i,2*y i) ↔
      ∃ d : ℕ,N=1+2*(b*(u+1))+2*d) := by
  classical
  have total {n : ℕ} (y : Fin n → ℕ) (h : ∀ i,u+1≤y i) : n*(u+1)≤∑ i,y i := by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _ => h i)
  constructor <;> constructor
  · rintro ⟨y,h,eq⟩; have lo:=total y h
    refine ⟨(∑ i,y i)-(b+1)*(u+1),?_⟩; rw [←mul_sum] at eq; omega
  · rintro ⟨d,eq⟩; refine ⟨fun i => if i=0 then u+1+d else u+1,
      fun i => by dsimp only; split_ifs <;> omega,?_⟩
    rw [Fin.sum_univ_succ]; simp [eq]; ring
  · rintro ⟨x,y,h,eq⟩; have lo:=total y h
    refine ⟨x+((∑ i,y i)-b*(u+1)),?_⟩; rw [←mul_sum] at eq; omega
  · rintro ⟨d,eq⟩; refine ⟨d,fun _ => u+1,fun _ => le_rfl,?_⟩; simp [eq]; ring

/-- **A fixed component inventory needs exactly one fewer pair ticket per component than sites.**
On finite named sites, give a finite book of named pair tickets and a
surjective component map with one chosen representative per component.
The generated undirected connection relation must be precisely equality of
component names. The number of sites is at most the number of tickets plus
the number of components, even with duplicate, reversed or loop tickets.
Conversely probe each nonrepresentative against its representative. This
star book has exactly the number of sites minus the number of components
in tickets and induces exactly those same components. Thus on a fixed weight
layer the cheapest design maximizes the component count among the feasible
size inventories; if none is feasible the layer cannot be separated.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies paired bit
probes. The attaining component price is local. Proved here. -/
theorem tickets {I C J : Type*} [Fintype I] [Fintype C] [Fintype J] [DecidableEq I]
    (a b : J → I) (c : I → C) (r : C → I) (section' : ∀ k, c (r k) = k)
    (parts : ∀ i j, c i = c j ↔ Relation.EqvGen (fun x y => ∃ t, a t = x ∧ b t = y) i j) :
    Fintype.card I ≤ Fintype.card J+Fintype.card C ∧
    let kept:=(univ : Finset I).filter (fun i => i≠r (c i))
    kept.card+Fintype.card C=Fintype.card I ∧ ∀ i j,c i=c j ↔
      Relation.EqvGen (fun x y => ∃ t ∈ kept,r (c t)=x ∧ t=y) i j := by
  classical
  let enc:=fun (s : I → Bool) => ((fun t => s (a t) ^^ s (b t)),fun k => s (r k))
  have inject : Function.Injective enc := by
    intro s t eq; have probes:=congrArg Prod.fst eq; have reps:=congrArg Prod.snd eq
    have link i j (edge : ∃ k,a k=i ∧ b k=j) : (s i=t i) ↔ (s j=t j) := by
      obtain ⟨k,rfl,rfl⟩:=edge; have hit:=congrFun probes k
      change (s (a k) ^^ s (b k))=(t (a k) ^^ t (b k)) at hit
      revert hit; cases s (a k) <;> cases s (b k) <;> cases t (a k) <;> cases t (b k) <;> decide
    have trail i j (path : Relation.EqvGen (fun x y => ∃ k,a k=x ∧ b k=y) i j) :
        (s i=t i) ↔ (s j=t j) := by
      induction path with
      | rel i j h => exact link i j h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jk => exact ih.trans jk
    funext i; exact (trail (r (c i)) i ((parts ..).mp (section' _))).mp (congrFun reps _)
  have n:=Fintype.card_le_of_injective enc inject
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,←pow_add] at n
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp n,?_⟩
  intro kept
  have sr : Function.Injective r := fun x y eq => by rw [←section' x,←section' y,eq]
  have comp : kept=univ\univ.image r := by
    ext i; simp only [kept,mem_filter,mem_sdiff,mem_univ,true_and,mem_image]
    constructor
    · intro ne ⟨k,eq⟩; subst i; rw [section'] at ne; exact ne rfl
    · intro no eq; exact no ⟨c i,eq.symm⟩
  have cnt:=card_sdiff_add_card_eq_card (s:=univ.image r) (t:=univ) (subset_univ _)
  refine ⟨?_,?_⟩
  · rw [comp,←card_univ (α:=C),←card_image_of_injective _ sr]; exact cnt
  · intro i j; let E:=fun x y => ∃ t ∈ kept,r (c t)=x ∧ t=y
    have spoke x : Relation.EqvGen E (r (c x)) x := by
      by_cases eq : x=r (c x); · rw [←eq]; exact Relation.EqvGen.refl _
      exact Relation.EqvGen.rel _ _ ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl,rfl⟩
    constructor
    · intro eq; have l:=spoke i; have rr:=spoke j; rw [eq] at l
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ l) rr
    · intro path; induction path with
      | rel x y h => obtain ⟨z,_,rfl,rfl⟩:=h; exact section' _
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jk => exact ih.trans jk

end SliceComponents
