/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Finite many-one verdict remapping with bounded target loads -/

@[expose] public section
namespace MapLoad
open Finset

/-- **A capacity-$k$ remapping uses at most $k$ distinct source inputs at any target.**
No computational time bound is imposed. Empty source and target types are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.2, polynomial-time Karp reductions, pp. 43–44,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines the output map in a
many-one reduction. Defined here. -/
def Cap {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) (k : Nat) :=
  ∀ y,(univ.filter (fun x => f x=y)).card≤k

/-- **Mistakes are source inputs whose verdict differs from that of the selected target.**
A map with zero mistakes preserves both yes and no answers, not merely one direction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.2, polynomial-time Karp reductions, pp. 43–44,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states the yes/no condition
for a reduction. Defined here. -/
def mistakes {X Y : Type*} [Fintype X] (a : X → Bool) (b : Y → Bool) (f : X → Y) :=
  (univ.filter (fun x => a x≠b (f x))).card

/-- **With enough total capacity the optimum error is the deficit after matching like verdicts.**
Each verdict class can match at most its source size or its target capacity, whichever
is smaller. Both bounds are simultaneously attainable. In particular exact preservation
requires and suffices that neither verdict class exceed its respective capacity. Each
target's load is bounded individually; this is not a complexity-theoretic hardness claim.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.2, polynomial-time Karp reductions, pp. 43–44,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text specifies many-one verdict
preservation. Proved here. -/
theorem optimum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (a : X → Bool) (b : Y → Bool) (k : Nat) (room : Fintype.card X ≤ Fintype.card Y * k) :
    let s := fun h : Bool => (univ.filter fun x => a x=h).card
    let t := fun h : Bool => (univ.filter fun y => b y=h).card*k
    IsLeast {e | ∃ f : X → Y,Cap f k ∧ mistakes a b f=e}
      (Fintype.card X-(min (s true) (t true)+min (s false) (t false))) ∧
    ((∃ f : X → Y,Cap f k ∧ ∀ x,a x=b (f x)) ↔ ∀ h,s h≤t h) := by
  classical
  intro s t; let Z := Y × Fin k; let B (z : Z) := b z.1
  let P (h : Bool) := univ.filter fun x => a x=h
  let Q (h : Bool) := univ.filter fun z => B z=h
  have cq (h) : (Q h).card=t h := by
    have e : Q h=(univ.filter (fun y => b y=h)) ×ˢ (univ : Finset (Fin k)) := by
      ext ⟨y,i⟩; constructor
      · intro m; exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,mem_univ _⟩
      · intro m; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp m).1).2⟩
    rw [e,card_product,card_univ,Fintype.card_fin]
  have tagged (f : X → Y) : Cap f k ↔ ∃ g : X ↪ Z,∀ x,(g x).1=f x := by
    constructor
    · intro H; let F (y : Y) := univ.filter fun x => f x=y
      have e (y : Y) : Nonempty (F y ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_coe,Fintype.card_fin]; exact H y)
      refine ⟨⟨fun x => (f x,(e (f x)).some ⟨x,by simp [F]⟩),?_⟩,fun _ => rfl⟩
      intro x y eq; obtain ⟨h,j⟩ := Prod.mk.inj eq
      have transfer (u v : Y) (hv : u=v) (x : F u) (y : F v)
          (tag : (e u).some x=(e v).some y) : x.val=y.val := by
        subst v; exact congrArg Subtype.val ((e u).some.injective tag)
      exact transfer _ _ h ⟨x,by simp [F]⟩ ⟨y,by simp [F]⟩ j
    · rintro ⟨g,H⟩ y; let F := univ.filter fun x => f x=y
      have inj : Function.Injective (fun x : F => (g x.val).2) := by
        intro x z eq; apply Subtype.ext; apply g.injective; apply Prod.ext _ eq
        rw [H,H,(mem_filter.mp x.property).2,(mem_filter.mp z.property).2]
      simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  let hits (g : X ↪ Z) := univ.filter (fun x => a x=B (g x))
  let K := min (s true) (t true)+min (s false) (t false)
  have upper (g : X ↪ Z) : (hits g).card≤K := by
    have part := card_eq_sum_card_fiberwise (s:=hits g) (t:=(univ : Finset Bool))
      (f:=a) (fun _ _ => mem_univ _)
    have le (h : Bool) : ((hits g).filter (fun x => a x=h)).card≤min (s h) (t h) := by
      apply le_min
      · apply card_le_card; intro x m; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
      · rw [←cq]; apply card_le_card_of_injOn g _ g.injective.injOn
        intro x m; obtain ⟨good,e⟩ := mem_filter.mp m; simp [Q,←e,(mem_filter.mp good).2]
    rw [part,Fintype.sum_bool]; exact Nat.add_le_add (le _) (le _)
  have reach : ∃ g : X ↪ Z,(hits g).card=K := by
    let c (h : Bool) := min (s h) (t h)
    choose U uP uSize using fun h => exists_subset_card_eq (show c h≤(P h).card from min_le_left ..)
    choose V vQ vSize using fun h => exists_subset_card_eq
      (show c h≤(Q h).card by rw [cq]; exact min_le_right ..)
    let e (h : Bool) := Finset.equivOfCardEq ((uSize h).trans (vSize h).symm)
    let good := U true ∪ U false
    have um (x : good) : x.val ∈ U (a x.val) := by
      rcases mem_union.mp x.property with m|m <;> have h := (mem_filter.mp (uP _ m)).2 <;>
        simpa [h] using m
    let f (x : good) := (e (a x.val) ⟨x.val,um x⟩).val
    have same (x : good) : B (f x)=a x.val :=
      (mem_filter.mp (vQ _ (e (a x.val) ⟨x.val,um x⟩).property)).2
    have finj : Function.Injective f := by
      intro x y eq; have h := congrArg B eq; rw [same,same] at h
      have transfer (p q : Bool) (h : p=q) (x : U p) (y : U q)
          (valEq : (e p x).val=(e q y).val) : x.val=y.val := by
        subst q; exact congrArg Subtype.val ((e p).injective (Subtype.ext valEq))
      exact Subtype.ext (transfer _ _ h ⟨_,um x⟩ ⟨_,um y⟩ eq)
    let used := univ.image f
    have usedCard : used.card=good.card := by simp [used,card_image_of_injective _ finj]
    let leftovers := goodᶜ; let vacant := usedᶜ
    have spaces : Nonempty (leftovers ↪ vacant) := Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe,leftovers,vacant,card_compl,usedCard]
      have cap : Fintype.card X≤Fintype.card Z := by simpa [Z] using room
      omega)
    let g (x : X) : Z := if h : x ∈ good then f ⟨x,h⟩ else (spaces.some ⟨x,mem_compl.mpr h⟩).val
    have ginj : Function.Injective g := by
      intro x y eq; by_cases hx : x ∈ good <;> by_cases hy : y ∈ good <;>
        simp only [g,hx,hy,↓reduceDIte] at eq
      · exact congrArg Subtype.val (finj eq)
      · have u : f ⟨x,hx⟩ ∈ used := mem_image_of_mem _ (mem_univ _)
        rw [eq] at u; exact False.elim ((mem_compl.mp (spaces.some _).property) u)
      · have u : f ⟨y,hy⟩ ∈ used := mem_image_of_mem _ (mem_univ _)
        rw [←eq] at u; exact False.elim ((mem_compl.mp (spaces.some _).property) u)
      · exact congrArg Subtype.val (spaces.some.injective (Subtype.ext eq))
    let E : X ↪ Z := ⟨g,ginj⟩; refine ⟨E,Nat.le_antisymm (upper E) ?_⟩
    have dis : Disjoint (U true) (U false) := disjoint_left.mpr (fun x hx hy => by
      have := (mem_filter.mp (uP _ hx)).2; have := (mem_filter.mp (uP _ hy)).2; grind)
    have sub : good ⊆ hits E := by
      intro x h; exact mem_filter.mpr ⟨mem_univ _,by simpa [E,g,h] using (same ⟨x,h⟩).symm⟩
    simpa only [good,card_union_of_disjoint dis,uSize] using card_le_card sub
  have balance (g : X ↪ Z) : (hits g).card+mistakes a b (fun x => (g x).1)=Fintype.card X := by
    simpa [hits,mistakes,B] using card_filter_add_card_filter_not (s:=univ) (fun x => a x=B (g x))
  obtain ⟨g,hg⟩ := reach; let F := fun x => (g x).1
  have ok : Cap F k := (tagged _).2 ⟨g,fun _ => rfl⟩
  have err : mistakes a b F=Fintype.card X-K := by have := balance g; dsimp [F]; omega
  have best : IsLeast {e | ∃ f : X → Y,Cap f k ∧ mistakes a b f=e} (Fintype.card X-K) := by
    refine ⟨⟨F,ok,err⟩,?_⟩; rintro _ ⟨f,h,rfl⟩; obtain ⟨G,e⟩ := (tagged _).1 h
    have sameF : (fun x => (G x).1)=f := funext e; have l := balance G; rw [sameF] at l
    have := upper G; omega
  refine ⟨best,?_⟩; have split : s true+s false=Fintype.card X := by
    simpa [s] using card_filter_add_card_filter_not (s:=univ) (fun x => a x=true)
  constructor
  · rintro ⟨f,h,exactf⟩; have z : mistakes a b f=0 := by simp [mistakes,exactf]
    have le := best.2 ⟨f,h,z⟩; dsimp [K] at le; intro b; cases b <;> omega
  · intro caps; refine ⟨F,ok,?_⟩; have z : mistakes a b F=0 := by
      rw [err]; dsimp [K]; rw [min_eq_left (caps _),min_eq_left (caps _),split]; omega
    simpa [mistakes] using z

/-- **Exact preservation is feasible precisely when both verdict-specific capacities suffice.**
No total-room assumption is needed here: separate feasibility of both classes entails
sufficient total capacity. An empty target class cannot host even one matching input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.2, polynomial-time Karp reductions, pp. 43–44,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes yes/no preservation.
Proved here. -/
theorem exactMap {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (a : X → Bool) (b : Y → Bool) (k : Nat) :
    (∃ f : X → Y,Cap f k ∧ ∀ x,a x=b (f x)) ↔
      ∀ h : Bool,(univ.filter (fun x => a x=h)).card≤(univ.filter (fun y => b y=h)).card*k := by
  classical
  by_cases room : Fintype.card X≤Fintype.card Y*k
  · exact (optimum a b k room).2
  · constructor
    · rintro ⟨f,ok,_⟩; exfalso; apply room
      have eq := card_eq_sum_card_fiberwise (s:=(univ : Finset X)) (t:=(univ : Finset Y))
        (f:=f) (fun _ _ => mem_univ _)
      rw [←Finset.card_univ,eq]; simpa using Finset.sum_le_sum (fun y (_ : y ∈ univ) => ok y)
    · intro h; exfalso; apply room
      have hx : (univ.filter (fun x => a x=true)).card+(univ.filter (fun x => a x=false)).card=
          Fintype.card X := by
        simpa using card_filter_add_card_filter_not (s:=univ) (fun x => a x=true)
      have hy : (univ.filter (fun y => b y=true)).card+(univ.filter (fun y => b y=false)).card=
          Fintype.card Y := by
        simpa using card_filter_add_card_filter_not (s:=univ) (fun y => b y=true)
      rw [←hx,←hy,Nat.add_mul]; exact Nat.add_le_add (h true) (h false)

end MapLoad
