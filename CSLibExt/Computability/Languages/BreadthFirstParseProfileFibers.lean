/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Breadth-first fork profiles of ordered binary forests -/

@[expose] public section
namespace LevelParse

/-- **A level description records the fork slots among the current ordered roots.**
Slots are numbered from zero, from left to right. Each chosen slot appends its two ordered
children to the next level; all unchosen slots terminate. The empty level description
leaves all remaining slots terminal. The depth is prescribed, so trailing empty levels
are not independent choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes full binary parse trees. Defined here. -/
def Level (r k : Nat) := (Finset.univ : Finset (Fin r)).powersetCard k

/-- **A breadth-first forest with a prescribed profile chooses one legal mask at each level.**
The first parameter is the number of roots, not necessarily one. Children of consecutive
forks occupy consecutive pairs of slots. Only shape is counted; leaves carry no labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered binary child pairs. Defined here. -/
def Forest : Nat → List Nat → Type
  | _,[] => Unit
  | r,k::p => (Level r k) × Forest (2*k) p

/-- **Ordinary ordered binary shapes have one terminal or two ordered children.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parses. Defined here. -/
inductive Tree where
  | leaf | fork (l r : Tree)
  deriving DecidableEq

/-- **Expand a breadth-first forest into its ordinary ordered root trees.**
For a fork at slot $i$, the number of earlier fork slots determines the indices of its
left and right children in the next level. The root list is returned as a function on
its finite index type.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the ordered parse model. Defined here. -/
noncomputable def expand : (r : Nat) → (p : List Nat) → Forest r p → (Fin r → Tree)
  | _,[],_ => fun _ => .leaf
  | r,k::p,v => fun i => if h : i ∈ v.1.val then
      let e := v.1.val.orderIsoOfFin (Finset.mem_powersetCard.mp v.1.property).2
      let j := (e.symm ⟨i,h⟩).val
      have lt : j<k := (e.symm ⟨i,h⟩).isLt
      .fork (expand (2*k) p v.2 ⟨2*j,by omega⟩) (expand (2*k) p v.2 ⟨2*j+1,by omega⟩)
    else .leaf

/-- **The exact population count is a product of level choices.**
At each stage $k$ of the current $r$ roots become forks, giving the factor $\binom r k$
and a next population of $2k$. Impossible profiles contribute zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary branching. Defined here. -/
def ways : Nat → List Nat → Nat
  | _,[] => 1 | r,k::p => r.choose k*ways (2*k) p

/-- **Distinct breadth-first codes expand to distinct forests; their population count is exact.**
For the prescribed level profile, the image consists of the concrete ordered forests
obtained by expanding exactly the selected slots at each level, with no forks below the
profile. A zero population cannot be followed by a positive one. The empty profile has
one forest of terminal roots, even with zero roots.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the full binary shape model. Proved here. -/
theorem census (r : Nat) (p : List Nat) : Function.Injective (expand r p) ∧
    Nat.card (Set.range (expand r p))=ways r p ∧
    (Nonempty (Forest r p) ↔ ((r::p.map (2*·)).zipWith (fun x y => decide (y≤x)) p).all id) := by
  classical
  have inject (q : Nat) (s : List Nat) : Function.Injective (expand q s) := by
    induction s generalizing q with
    | nil => intro a b _; exact Subsingleton.elim (α:=Unit) a b
    | cons k s ih =>
      rintro ⟨m,a⟩ ⟨n,b⟩ eq
      have slots : m=n := by
        apply Subtype.ext; ext i; have e := congrFun eq i
        by_cases hm : i ∈ m.val <;> by_cases hn : i ∈ n.val <;> simp_all [expand]
      subst n; congr 1; apply ih; funext j
      let z : Fin k := ⟨j.val/2,by have := j.isLt; omega⟩
      let e := m.val.orderIsoOfFin (Finset.mem_powersetCard.mp m.property).2
      have both := congrFun eq (e z).val
      simp only [expand,dite_eq_left (e z).property] at both
      obtain ⟨l,r⟩ := Tree.fork.inj both
      change expand (2*k) s a ⟨2*(e.symm (e z)).val,_⟩=
        expand (2*k) s b ⟨2*(e.symm (e z)).val,_⟩ at l
      change expand (2*k) s a ⟨2*(e.symm (e z)).val+1,_⟩=
        expand (2*k) s b ⟨2*(e.symm (e z)).val+1,_⟩ at r
      simp only [OrderIso.symm_apply_apply] at l r
      by_cases par : j.val%2=0
      · convert l using 2 <;> apply Fin.ext <;> dsimp [z] at * <;> omega
      · convert r using 2 <;> apply Fin.ext <;> dsimp [z] at * <;> omega
  have card (q : Nat) (s : List Nat) : Nat.card (Forest q s)=ways q s := by
    induction s generalizing q with
    | nil => simp [Forest,ways]
    | cons k s ih => simp [Forest,ways,Nat.card_prod,ih,Level]
  have feasible (q : Nat) (s : List Nat) : Nonempty (Forest q s) ↔
      ((q::s.map (2*·)).zipWith (fun x y => decide (y≤x)) s).all id := by
    induction s generalizing q with
    | nil => exact ⟨fun _ => rfl,fun _ => ⟨()⟩⟩
    | cons k s ih =>
      have h : Nonempty (↥(Level q k)) ↔ k≤q := by
        rw [nonempty_subtype]; change (∃ x,x ∈ (Finset.univ : Finset (Fin q)).powersetCard k) ↔ _
        constructor
        · rintro ⟨x,m⟩; have eq := (Finset.mem_powersetCard.mp m).2; have cap := x.card_le_univ
          simpa only [eq,Fintype.card_fin] using cap
        · intro cap
          obtain ⟨x,sub,sz⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin q)))
            (by simpa using cap : k≤(Finset.univ : Finset (Fin q)).card)
          exact ⟨x,Finset.mem_powersetCard.mpr ⟨sub,sz⟩⟩
      simpa only [Forest,nonempty_prod,List.map_cons,List.zipWith_cons_cons,List.all_cons,
        Bool.and_eq_true,id_eq,decide_eq_true_eq,h] using and_congr h (ih (2*k))
  refine ⟨inject r p,?_,feasible r p⟩
  rw [Nat.card_congr (Equiv.ofInjective _ (inject r p)).symm,card]

/-- **A concrete root forest realizes a profile if its fork slots and children fit each level.**
At every level the actual nonleaf positions must have the prescribed cardinality. Their
left and right children are taken in root order; after the profile ends, all roots must
be leaves. No breadth-first code is part of the input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes ordered binary parses. Defined here. -/
def Realizes : (p : List Nat) → {r : Nat} → (Fin r → Tree) → Prop
  | [],_,t => ∀ i,t i=.leaf
  | k::p,_,t =>
    let F := Finset.univ.filter (fun i => t i≠.leaf)
    ∃ h : F.card=k, ∃ children : Fin (2*k) → Tree,Realizes p children ∧
      ∀ j : Fin k,t ((F.orderIsoOfFin h) j).val=
        .fork (children ⟨2*j.val,by omega⟩) (children ⟨2*j.val+1,by omega⟩)

/-- **Exactly the ordinary forests having the requested populations belong to the counted image.**
Reading the root constructors of a concrete forest determines the first fork set, and
the ordered children have the remaining profile. Every such forest has a unique code.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the ordered tree setting. Proved here. -/
theorem profileFiber (r : Nat) (p : List Nat) (t : Fin r → Tree) :
    Realizes p t ↔ ∃! v : Forest r p,expand r p v=t := by
  classical
  have image (q : Nat) (s : List Nat) (T : Fin q → Tree) :
      Realizes s T ↔ ∃ v : Forest q s,expand q s v=T := by
    induction s generalizing q with
    | nil =>
      exact ⟨fun h => ⟨(),funext (fun i => (h i).symm)⟩,fun ⟨_,h⟩ i => (congrFun h i).symm⟩
    | cons k s ih =>
      let F := Finset.univ.filter (fun i => T i≠.leaf)
      constructor
      · rintro ⟨h,sub,ok,roots⟩; obtain ⟨v,ev⟩ := (ih (2*k) sub).1 ok
        let m : Level q k := ⟨F,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩⟩
        refine ⟨(m,v),?_⟩; funext i; by_cases hi : i ∈ F
        · let e := F.orderIsoOfFin h; let j := e.symm ⟨i,hi⟩
          have z := roots j; change T (e j).val=_ at z
          have idx : (e j).val=i := congrArg Subtype.val (e.apply_symm_apply _)
          rw [idx] at z
          simp only [expand,dite_eq_left (show i ∈ m.val from hi),ev]; exact z.symm
        · have leaf : T i=.leaf := by simpa [F] using hi
          simp [expand,show i ∉ m.val from hi,leaf]
      · rintro ⟨⟨m,v⟩,eq⟩; subst T
        let T := expand q (k::s) (m,v)
        have fs : (Finset.univ.filter (fun i => T i≠.leaf))=m.val := by
          ext i; by_cases h : i ∈ m.val <;> simp [T,expand,h]
        change ∃ h : (Finset.univ.filter (fun i => T i≠.leaf)).card=k, _
        have size := (Finset.mem_powersetCard.mp m.property).2
        refine ⟨fs ▸ size,expand (2*k) s v,(ih _ _).2 ⟨v,rfl⟩,?_⟩; intro j
        have ev (K : Finset (Fin q)) (e : K=m.val) (sizeK : K.card=k) :
            T ((K.orderIsoOfFin sizeK) j).val=.fork
              (expand (2*k) s v ⟨2*j.val,by omega⟩) (expand (2*k) s v ⟨2*j.val+1,by omega⟩) := by
          subst K; let a := m.val.orderIsoOfFin size
          change expand q (k::s) (m,v) (a j).val=_
          simp only [expand,dite_eq_left (a j).property]
          change Tree.fork (expand (2*k) s v ⟨2*(a.symm (a j)).val,_⟩)
            (expand (2*k) s v ⟨2*(a.symm (a j)).val+1,_⟩)=_
          simp only [OrderIso.symm_apply_apply]
        exact ev _ fs _
  rw [image]; constructor
  · rintro ⟨v,eq⟩; exact ⟨v,eq,fun u h => (census r p).1 (h.trans eq.symm)⟩
  · exact ExistsUnique.exists

end LevelParse
