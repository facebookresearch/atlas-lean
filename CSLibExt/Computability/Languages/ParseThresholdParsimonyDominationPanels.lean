/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Placing an entire weighted parse graph inside one branching hierarchy -/

@[expose] public section
namespace ParsePanels
open Finset
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype J]

/-- **A binary extension has exactly the prescribed terminal names on its selected side.**
The location map identifies each named terminal with a source vertex. A binary terminal mask
is extended by choosing a vertex set; membership at every named location must agree with the
mask. Unnamed source vertices may lie on either side.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named terminal leaves. The binary extension test is local. Defined here. -/
def extendsMask (e : I → V) (S : Finset I) (X : Finset V) := ∀ i, e i ∈ X ↔ i ∈ S

/-- **A boundary load sums the weights of the source edges crossing a vertex shore.**
The edge roster is finite. Two endpoints are supplied for each edge, and the rational weight
is charged once when exactly one endpoint is selected. Repeated edges retain their individual
weights; an edge returning to its own vertex is never charged.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies branch endpoints. The source boundary load is local. Defined here. -/
def load (u v : J → V) (w : J → ℚ) (X : Finset V) :=
  ∑ j, if u j ∈ X ↔ v j ∈ X then 0 else w j

/-- **Placement in a clade hierarchy assigns one available clade to every source vertex.**
Every named terminal is sent to its singleton leaf. The labels available to other source
vertices include the supplied branching clades, not just the singleton leaves. A placement
uses no randomization or separate choices for different branches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse hierarchies. The clade-valued placement is local. Defined here. -/
def placed (F : Finset (Finset I)) (e : I → V) (p : V → Finset I) :=
  (∀ x, p x ∈ F) ∧ ∀ i, p (e i) = {i}

/-- **The load of a destination branch uses the source vertices placed below that branch.**
For a supplied clade, select each source vertex whose assigned clade is contained in it.
Sum the weights of the crossing edges of the finite source graph. A vertex placed at the
branch's own clade counts on its descendant side.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies branches and subtrees. The induced branch load is local. Defined here. -/
def branch (u v : J → V) (w : J → ℚ) (p : V → Finset I) (S : Finset I) :=
  load u v w (univ.filter (fun x => p x ⊆ S))

omit [Fintype V] in
private theorem crossing (u v : J → V) (w : J → ℚ) (pos : ∀ j, 0 ≤ w j) (X Y : Finset V) :
    load u v w (X ∩ Y) + load u v w (X ∪ Y) ≤ load u v w X + load u v w Y := by
  unfold load; rw [←sum_add_distrib,←sum_add_distrib]; apply sum_le_sum; intro j _
  by_cases a : u j ∈ X <;> by_cases b : v j ∈ X <;> by_cases c : u j ∈ Y <;>
    by_cases d : v j ∈ Y <;> simp [a,b,c,d,pos]

private abbrev best (u v : J → V) (w : J → ℚ) (e : I → V) (S : Finset I) (X : Finset V) :=
  extendsMask e S X ∧ ∀ Y, extendsMask e S Y → load u v w X ≤ load u v w Y

omit [Fintype I] [DecidableEq I] [Fintype V] in
private theorem least [Finite V] (u v : J → V) (w : J → ℚ) (e : I → V) (inj : Function.Injective e)
    (S : Finset I) : ∃ X, best u v w e S X ∧ ∀ Y, best u v w e S Y → X.card ≤ Y.card := by
  classical
  let _:=Fintype.ofFinite V
  let legal:=univ.filter (extendsMask e S)
  have mem Y : Y ∈ legal ↔ extendsMask e S Y := by simp [legal]
  have seed : S.image e ∈ legal := (mem _).mpr (fun i => by simp [inj.eq_iff])
  obtain ⟨A,a,minimal⟩:=exists_min_image legal (load u v w) ⟨_,seed⟩
  have ba : best u v w e S A := ⟨(mem _).mp a,fun Y y => minimal _ ((mem Y).mpr y)⟩
  let opts:=univ.filter (best u v w e S)
  have inside Y : Y ∈ opts ↔ best u v w e S Y := by simp [opts]
  obtain ⟨X,x,size⟩:=exists_min_image opts card ⟨_,(inside _).mpr ba⟩
  exact ⟨X,(inside _).mp x,fun Y y => size _ ((inside _).mpr y)⟩

omit [Fintype I] [DecidableEq I] [Fintype V] in
private theorem contained (u v : J → V) (w : J → ℚ) (pos : ∀ j, 0 ≤ w j) (e : I → V)
    {S T : Finset I} {X Y : Finset V} (fine : best u v w e S X)
    (small : ∀ Z, best u v w e S Z → X.card ≤ Z.card) (wide : best u v w e T Y) (sub : S ⊆ T) :
    X ⊆ Y := by
  classical
  have meet : extendsMask e S (X ∩ Y) := by
    classical
    intro i; rw [mem_inter,fine.1 i,wide.1 i]; exact ⟨And.left,fun h => ⟨h,sub h⟩⟩
  have join : extendsMask e T (X ∪ Y) := by
    intro i; rw [mem_union,fine.1 i,wide.1 i]; exact ⟨fun h => h.elim (fun hi => sub hi) id,Or.inr⟩
  have cross:=crossing u v w pos X Y; have l:=fine.2 _ meet; have r:=wide.2 _ join
  have eq : load u v w (X ∩ Y) = load u v w X := by linarith
  have tie:=small (X ∩ Y) ⟨meet,fun Z z => eq ▸ fine.2 Z z⟩
  have all:=eq_of_subset_of_card_le (inter_subset_left (s₁:=X) (s₂:=Y)) tie
  exact fun i hi => (mem_inter.mp (all ▸ hi)).2

private theorem opposite (u v : J → V) (w : J → ℚ) (e : I → V) {S X}
    (h : best u v w e S X) : best u v w e Sᶜ Xᶜ := by
  have rev (A : Finset V) : load u v w Aᶜ = load u v w A := by
    unfold load; apply sum_congr rfl; intro i _
    by_cases a : u i ∈ A <;> by_cases b : v i ∈ A <;> simp [a,b]
  refine ⟨fun i => by simp [h.1 i],?_⟩
  intro Y hy; rw [rev,←rev Y]; apply h.2; intro i; simpa using not_congr (hy i)

/-- **One clade-valued placement simultaneously minimizes every destination branch load.**
The finite source graph has nonnegative rational edge weights and distinct locations for a
finite roster of terminal names. The destination clades are nonempty, contain the full roster
and every singleton, and any two are nested or disjoint. Then all separate binary minima
for these clades are attained by one actual terminal-preserving placement. For every branch,
its induced load is no greater than that of any binary extension of its terminal subset.
Incomparable sibling clades need not be given any artificial linear order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies branching hierarchies. The simultaneous branch placement is local. Proved here. -/
theorem simultaneous (u v : J → V) (w : J → ℚ) (pos : ∀ j, 0 ≤ w j) (e : I → V)
    (inj : Function.Injective e) (F : Finset (Finset I)) (root : univ ∈ F) (leaf : ∀ i, {i} ∈ F)
    (non : ∀ S ∈ F, S.Nonempty)
    (lam : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) :
    ∃ p, placed F e p ∧ ∀ S ∈ F, ∀ X, extendsMask e S X → branch u v w p S ≤ load u v w X := by
  classical
  choose raw br sz using least u v w e inj
  let C:=fun S => if S = univ then (univ : Finset V) else raw S
  have bound (S : Finset I) : best u v w e S (C S) := by
    by_cases all : S = univ
    · subst S; simp only [C,ite_true]; refine ⟨by intro i; simp,?_⟩; intro Y _
      simp only [load,mem_univ,iff_self,ite_true,sum_const_zero]
      exact sum_nonneg (fun j _ => by split_ifs <;> first | rfl | exact pos j)
    · simpa [C,all] using br S
  have mono {S T : Finset I} (st : S ⊆ T) : C S ⊆ C T := by
    by_cases all : T = univ; · simp [C,all]
    have ne : S ≠ univ := fun eq => all (eq_univ_of_forall (fun i => st (eq ▸ mem_univ i)))
    simpa [C,all,ne] using contained u v w pos e (br S) (sz S) (br T) st
  have sep {S T : Finset I} (s : S ∈ F) (t : T ∈ F) (dis : Disjoint S T) :
      Disjoint (C S) (C T) := by
    have sa : S ≠ univ := by
      rintro rfl; obtain ⟨i,h⟩:=non T t; exact disjoint_left.mp dis (mem_univ i) h
    have sb : T ≠ univ := by
      rintro rfl; obtain ⟨i,h⟩:=non S s; exact disjoint_left.mp dis h (mem_univ i)
    have sub : S ⊆ Tᶜ := fun i hi => mem_compl.mpr (disjoint_left.mp dis hi)
    have cap:=contained u v w pos e (br S) (sz S) (opposite u v w e (br T)) sub
    simpa [C,sa,sb] using disjoint_left.mpr (fun x hx hy => mem_compl.mp (cap hx) hy)
  let pool:=fun x : V => F.filter (fun S => x ∈ C S)
  have has x : (pool x).Nonempty := ⟨univ,mem_filter.mpr ⟨root,by simp [C]⟩⟩
  choose p active minimum using fun x => exists_min_image (pool x) card (has x)
  have live x := mem_filter.mp (active x)
  have key x S (s : S ∈ F) : p x ⊆ S ↔ x ∈ C S := by
    constructor
    · intro sub; exact mono sub (live x).2
    · intro hit; rcases lam (p x) (live x).1 S s with h|h|h
      · exact h
      · have le:=minimum x S (mem_filter.mpr ⟨s,hit⟩)
        exact (eq_of_subset_of_card_le h le).symm.subset
      · exact (disjoint_left.mp (sep (live x).1 s h) (live x).2 hit).elim
  refine ⟨p,⟨fun x => (live x).1,?_⟩,?_⟩
  · intro i; have sub := (key (e i) {i} (leaf i)).mpr ((bound {i}).1 i |>.mpr (by simp))
    obtain ⟨z,mem⟩:=non _ (live (e i)).1; have eq : z = i := mem_singleton.mp (sub mem)
    exact subset_antisymm sub (singleton_subset_iff.mpr (eq ▸ mem))
  · intro S s X ext; unfold branch
    have eq : (univ.filter (fun x => p x ⊆ S)) = C S := by ext x; simpa using key x S s
    rw [eq]; exact (bound S).2 _ ext

/-- **Separate binary panel budgets decide whether one routing meets every branch capacity.**
A finite nonnegative weighted source graph and an injective roster of terminal locations are
fixed. The finite destination hierarchy contains its nonempty root and every terminal singleton;
all clades are nonempty and pairwise nested or disjoint. Give each clade a rational capacity.
A single terminal-preserving placement fits all capacities exactly when each clade separately
has some binary extension costing at most its capacity. Negative capacities are allowed as
impossible requests; zero weights and ties do not require perturbations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse trees. The simultaneous panel capacity criterion is local. Proved here. -/
theorem capacities (u v : J → V) (w : J → ℚ) (pos : ∀ j, 0 ≤ w j) (e : I → V)
    (inj : Function.Injective e) (F : Finset (Finset I)) (root : univ ∈ F) (leaf : ∀ i, {i} ∈ F)
    (non : ∀ S ∈ F, S.Nonempty) (lam : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (cap : Finset I → ℚ) :
    (∃ p, placed F e p ∧ ∀ S ∈ F, branch u v w p S ≤ cap S) ↔
    ∀ S ∈ F, ∃ X, extendsMask e S X ∧ load u v w X ≤ cap S := by
  classical
  constructor
  · rintro ⟨p,h,feasible⟩ S s; refine ⟨univ.filter (fun x => p x ⊆ S),?_,feasible S s⟩
    intro i; simp [h.2 i]
  · intro each; obtain ⟨p,h,all⟩:=simultaneous u v w pos e inj F root leaf non lam
    refine ⟨p,h,?_⟩; intro S s; obtain ⟨X,mask,price⟩:=each S s; exact (all S s X mask).trans price


/-- **Removing the branching center can increase a required singleton load without bound.**
There are at least three named leaves. The source connects one unnamed vertex to every leaf
by an edge of weight one. On the destination star, placing that vertex at the full root and
each leaf at itself gives load one on every singleton. If only leaf placements are available,
placing the unnamed vertex at any leaf gives load equal to the number of other leaves on that
leaf's branch. This is a simultaneous-placement obstruction, not a positive-length assumption.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies leaf and branch structure. The missing-center obstruction is local. Proved here. -/
theorem center (large : 3 ≤ Fintype.card I) :
    let cut:=fun (p : Option I → Finset I) (i : I) =>
      branch (fun _ : I => (none : Option I)) some (fun _ => 1) p {i}
    (∃ p : Option I → Finset I, p none = univ ∧ (∀ i, p (some i)={i}) ∧ ∀ i, cut p i = 1) ∧
    ∀ p : Option I → Finset I, (∀ i, p (some i)={i}) → ∀ i, p none={i} →
      cut p i = ((Fintype.card I - 1 : ℕ) : ℚ) := by
  classical
  intro cut
  have amount (p : Option I → Finset I) (fixed : ∀ i, p (some i)={i}) (i : I) :
      cut p i = if p none ⊆ {i} then ((Fintype.card I - 1 : ℕ) : ℚ) else 1 := by
    dsimp only [cut,branch,load]
    simp only [mem_filter,mem_univ,true_and,fixed,singleton_subset_iff,
      mem_singleton]
    by_cases b : p none ⊆ {i}
    · simp only [b,true_iff,↓reduceIte]
      have term (j : I) : (if j = i then (0:ℚ) else 1) = if j ≠ i then 1 else 0 := by
        by_cases same : j = i <;> simp [same]
      simp_rw [term]; rw [sum_boole]; congr 1
      have eq : univ.filter (fun j => j ≠ i) = univ.erase i := by ext; simp
      rw [eq,card_erase_of_mem (mem_univ _),card_univ]
    · simp [b]
  constructor
  · let p : Option I → Finset I | none => univ | some i => {i}
    refine ⟨p,rfl,fun _ => rfl,?_⟩; intro i; rw [amount p (fun _ => rfl)]
    have missing : ¬(univ : Finset I) ⊆ {i} := by
      intro h; have one:=card_le_card h; simp only [card_univ,card_singleton] at one; omega
    exact ite_eq_right missing
  · intro p leaf i atLeaf; rw [amount p leaf,atLeaf,ite_eq_left (Subset.rfl)]

end ParsePanels
