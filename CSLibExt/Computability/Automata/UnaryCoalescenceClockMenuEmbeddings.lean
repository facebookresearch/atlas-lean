/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # First common clocks constrain a unary update one layer at a time -/

@[expose] public section
namespace MergeClock
open Finset

/-- **A pair-clock table records the first simultaneous meeting of two deterministic runs.**
A natural reading d at a pair means that the two runs agree after k steps
exactly for k at least d. Both runs begin at the named states and use the
same update at each tick. No finiteness or distinguished root is assumed;
the reading requires eventual agreement for every pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic successor iteration. The paired instrument is local. Defined here. -/
def measures {I : Type*} (d : I → I → Nat) (f : I → I) :=
  ∀ i j k, f^[k] i=f^[k] j ↔ d i j≤k

private theorem step {I : Type*} (d : I → I → Nat) (f : I → I) :
    measures d f ↔ (∀ i j,d i j = 0 ↔ i = j) ∧ ∀ i j,d (f i) (f j)=d i j-1 := by
  constructor
  · intro h; constructor
    · intro i j; simpa [Nat.le_zero] using (h i j 0).symm
    · intro i j; have eq k : d (f i) (f j)≤k ↔ d i j≤k+1 := by
        rw [←h,←h]; simp only [Function.iterate_succ_apply]
      exact le_antisymm ((eq _).2 (by omega)) (by have p:=(eq _).1 (le_refl _); omega)
  · rintro ⟨zero,eq⟩ i j k; induction k generalizing i j with
    | zero => simpa using (zero i j).symm
    | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,eq]; omega

/-- **Collapse pairs meeting within one tick, then place each resulting class into a named state.**
Supply arbitrary state names and a surjection onto class names. The natural
clock is zero precisely on identical states. Its value minus one factors
through the two classes as a second natural table, zero precisely on equal
classes. Each state has a finite menu of allowed successors. A competing
update meets every menu and reproduces every simultaneous first clock exactly
if and only if it comes from a unique placement of classes: the placed state
must belong to every menu in its class, and clock distances between its placed
states must equal the second table. Thus that placement is injective, even
though the update on original states need not be.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
unary transitions. The quotient placement characterization is local. Proved here. -/
theorem placement {I A : Type*} (d : I → I → Nat) (zero : ∀ i j, d i j = 0 ↔ i = j)
    (c : I → A) (onto : Function.Surjective c) (h : A → A → Nat)
    (sep : ∀ a b, h a b = 0 ↔ a = b) (shift : ∀ i j, h (c i) (c j) = d i j - 1)
    (menu : I → Finset I) (f : I → I) :
    (measures d f ∧ ∀ i,f i ∈ menu i) ↔
      ∃! g : A → I, Function.Injective g ∧ (∀ i, f i=g (c i) ∧ g (c i) ∈ menu i) ∧
        ∀ a b, d (g a) (g b)=h a b := by
  classical
  constructor
  · rintro ⟨read,ok⟩; have eq:=((step d f).mp read).2
    let r:=Function.surjInv onto; have sec : ∀ a,c (r a)=a := Function.rightInverse_surjInv onto
    let g:=f ∘ r
    have dist a b : d (g a) (g b)=h a b := by
      dsimp [g]; rw [eq,←shift,sec,sec]
    have fixed i : f i=g (c i) := by
      apply (zero ..).1; dsimp [g]; rw [eq,←shift,sec]; exact (sep ..).2 rfl
    refine ⟨g,⟨?_,fun i => ⟨fixed i,(fixed i) ▸ ok i⟩,dist⟩,?_⟩
    · intro a b hit; apply (sep ..).1; rw [←dist,hit]; exact (zero ..).2 rfl
    · intro u ok; funext a; simpa [sec,g] using (ok.2.1 (r a)).1.symm
  · rintro ⟨g,⟨_,rows,dist⟩,_⟩; constructor
    · apply (step d f).2; refine ⟨zero,?_⟩; intro i j; rw [(rows i).1,(rows j).1,dist,shift]
    · intro i; rw [(rows i).1]; exact (rows i).2

private theorem putCount {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {U : A → Type*} {V : B → Type*} [∀ a, Fintype (U a)]
    [∀ a, Nonempty (U a)] (allow : (a : A) → (b : B) → Finset (U a → V b)) :
    open Classical in
    let localMaps:=fun (q : A → B) => Fintype.piFinset (fun a => allow a (q a))
    let assignments:=univ.filter (fun q : A → B => Function.Injective q)
    let all:=assignments.biUnion (fun q => (localMaps q).image (fun v (x : Sigma U) =>
      (⟨q x.1,v x.1 x.2⟩ : Sigma V)))
    all.card=∑ q ∈ assignments, ∏ a,(allow a (q a)).card := by
  classical
  intro maps assigns all; dsimp only [all]
  rw [card_biUnion (by
    intro a am b bm ne; apply disjoint_left.mpr; intro t ta tb
    obtain ⟨g,_,rfl⟩:=mem_image.mp ta; obtain ⟨v,_,eq⟩:=mem_image.mp tb; apply ne; funext i
    exact (congrArg (fun (t : Sigma U → Sigma V) =>
      (t ⟨i,Classical.choice inferInstance⟩).1) eq).symm)]
  apply sum_congr rfl; intro q _
  rw [card_image_of_injective _ (by
    intro g v e; funext a u; have s:=congrFun e (⟨a,u⟩:Sigma U)
    exact eq_of_heq (Sigma.mk.inj s).2)]
  exact Fintype.card_piFinset _

/-- **Count placements by matching the children of a clock cluster to distinct target children.**
Both source and target are finite families of finite state clusters. Each
source child is nonempty. Distances within any child are strictly smaller
than a common threshold; distances between different children are exactly
that threshold on both sides. Each source state also has a finite menu of
target states. To count maps preserving every distance and obeying all menus,
sum over injections of source children into target children. For each such
assignment multiply the independent counts of distance-preserving menu fits
inside the chosen children. This local recursion can be applied again at any
lower separating level, with empty target menus contributing no maps. Unlike
an unlabeled tree-isomorphism count, the target need not be filled.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
named state runs. The menu-sensitive cluster census is local. Proved here. -/
theorem splitCount {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {U : A → Type*} {V : B → Type*} [∀ a, Fintype (U a)] [∀ b, Fintype (V b)]
    [∀ a, Nonempty (U a)] (d : Sigma U → Sigma U → ℕ) (e : Sigma V → Sigma V → ℕ) (R : ℕ)
    (inside : ∀ x y, x.1 = y.1 → d x y < R) (outside : ∀ x y, x.1 ≠ y.1 → d x y = R)
    (within' : ∀ x y, x.1 = y.1 → e x y < R) (apart : ∀ x y, x.1 ≠ y.1 → e x y = R)
    (menu : Sigma U → Finset (Sigma V)) :
    open scoped Classical in
    let good := fun (g : Sigma U → Sigma V) => (∀ x, g x ∈ menu x) ∧ ∀ x y, e (g x) (g y)=d x y
    let sub (a : A) (b : B) : Finset (U a → V b) := by
      classical exact univ.filter (fun v : U a → V b =>
      (∀ u, (⟨b,v u⟩ : Sigma V) ∈ menu ⟨a,u⟩) ∧
      ∀ u w, e ⟨b,v u⟩ ⟨b,v w⟩=d ⟨a,u⟩ ⟨a,w⟩)
    (by classical exact (univ.filter good).card) =
      ∑ q : A → B with Function.Injective q, ∏ a,(sub a (q a)).card := by
  classical
  intro good sub
  let assn:=univ.filter (fun q : A → B => Function.Injective q)
  let lift (q : A → B) (v : (a : A) → U a → V (q a)) := fun x : Sigma U =>
    (⟨q x.1,v x.1 x.2⟩ : Sigma V)
  have eq : univ.filter good=assn.biUnion (fun q => (Fintype.piFinset (fun a => sub a (q a))).image
      (lift q)) := by
    ext g; constructor
    · intro gm; obtain ⟨mem,pres⟩:=(mem_filter.mp gm).2
      have same x y : (g x).1=(g y).1 ↔ x.1=y.1 := by
        constructor
        · intro h; by_contra ne; have t:=within' _ _ h; rw [pres,outside _ _ ne] at t; omega
        · intro h; by_contra ne; have t:=inside _ _ h; rw [←pres,apart _ _ ne] at t; omega
      let w (a : A) : U a:=Classical.choice inferInstance
      let q:=fun a => (g ⟨a,w a⟩).1
      have qi : Function.Injective q := fun a b eq => (same ⟨a,w a⟩ ⟨b,w b⟩).mp eq
      have key (a : A) (u : U a) : (g ⟨a,u⟩).1=q a := (same _ _).mpr rfl
      let v (a : A) (u : U a) : V (q a) := (key a u) ▸ (g ⟨a,u⟩).2
      have iden (a : A) (u : U a) : (⟨q a,v a u⟩ : Sigma V)=g ⟨a,u⟩ := by
        apply Sigma.ext_iff.mpr; refine ⟨(key a u).symm,?_⟩
        dsimp [v]; exact eqRec_heq (key a u) _
      apply mem_biUnion.mpr; refine ⟨q,mem_filter.mpr ⟨mem_univ _,qi⟩,?_⟩
      apply mem_image.mpr; refine ⟨v,Fintype.mem_piFinset.mpr (fun a => ?_),?_⟩
      · apply mem_filter.mpr; refine ⟨mem_univ _,?_,?_⟩
        · intro u; rw [iden]; exact mem _
        · intro u w; rw [iden,iden,pres]
      · funext x; exact iden x.1 x.2
    · intro h; obtain ⟨q,qm,h⟩:=mem_biUnion.mp h; obtain ⟨v,vm,rfl⟩:=mem_image.mp h
      have fits a:=(mem_filter.mp (Fintype.mem_piFinset.mp vm a)).2
      refine mem_filter.mpr ⟨mem_univ _,fun x => (fits _).1 x.2,?_⟩
      rintro ⟨a,u⟩ ⟨b,w⟩; by_cases eq : a=b
      · subst b; exact (fits a).2 u w
      · have ne : q a≠q b := fun h => eq ((mem_filter.mp qm).2 h)
        exact (apart _ _ ne).trans (outside _ _ eq).symm
  rw [eq]; exact putCount sub

/-- **The quotient placement count is the number of distinct named successor tables.**
Take finite state and class sets with a surjective class map. The clock is zero
precisely for equal states, and reducing it by one gives a table on classes
that is zero precisely for equal classes. Give each state its own finite
successor menu. Count the clock-preserving class placements whose value is in
every member's menu. This counts compatible unary updates without multiplying
by the sizes of the collapsed classes, even when a class has no common menu
entry. Placements need not fill the target state set.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named state runs. The table-to-placement census is local. Proved here. -/
theorem tables {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (d : I → I → ℕ) (zero : ∀ i j, d i j = 0 ↔ i = j) (c : I → A) (onto : Function.Surjective c)
    (h : A → A → ℕ) (sep : ∀ a b, h a b = 0 ↔ a = b) (shift : ∀ i j, h (c i) (c j) = d i j - 1)
    (menu : I → Finset I) :
    open Classical in
    (univ.filter (fun f : I → I => measures d f ∧ ∀ i,f i ∈ menu i)).card=
      (univ.filter (fun g : A → I => (∀ i,g (c i) ∈ menu i) ∧ ∀ a b,d (g a) (g b)=h a b)).card := by
  classical
  let Q:=univ.filter (fun g : A → I => (∀ i,g (c i) ∈ menu i) ∧ ∀ a b,d (g a) (g b)=h a b)
  let project:=fun (g : A → I) i => g (c i)
  have eq : univ.filter (fun f : I → I => measures d f ∧ ∀ i,f i ∈ menu i)=Q.image project := by
    ext f; constructor
    · intro m; obtain ⟨g,⟨_,row,dist⟩,_⟩:=(placement d zero c onto h sep shift menu f).mp
          (mem_filter.mp m).2
      exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,fun i => (row i).2,dist⟩,
        funext (fun i => (row i).1.symm)⟩
    · intro m; obtain ⟨g,gm,rfl⟩:=mem_image.mp m; obtain ⟨men,dist⟩:=(mem_filter.mp gm).2
      refine mem_filter.mpr ⟨mem_univ _,(step ..).mpr ⟨zero,?_⟩,men⟩
      intro i j; exact (dist (c i) (c j)).trans (shift i j)
  rw [eq]; apply card_image_of_injective; intro a b same; funext i; obtain ⟨x,rfl⟩:=onto i
  exact congrFun same x

end MergeClock
