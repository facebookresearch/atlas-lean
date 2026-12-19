/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Scattered pair counts when each pass is a permutation -/

@[expose] public section
namespace DoublePhase
open Finset Relation

/-- **A pass records which name comes first at each ordered pair.**
A name never precedes itself. On distinct names precisely one direction is true, and precedence
is transitive. On a finite roster such a comparison table describes a permutation pass, without
choosing numerical ranks or a name for each occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered string positions. The comparison table is local. Defined here. -/
def pass {I : Type*} (r : I → I → Bool) := (∀ i, r i i = false) ∧
  (∀ i j, i ≠ j → r j i = !(r i j)) ∧ ∀ i j k, r i j = true → r j k = true → r i k = true

/-- **The two-pass reading counts ordered scattered copies, not just their existence.**
For distinct names there is always one cross-pass copy. Each of the two passes contributes
one further copy exactly when its comparison is forward. The same formula gives one for a
repeated name in a valid two-pass word, from its first occurrence to its second.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies subsequences. The two-pass counting observation is local. Defined here. -/
def reading {I : Type*} (r s : I → I → Bool) (i j : I) := 1 + (r i j).toNat + (s i j).toNat

private theorem perms {I : Type*} [Finite I] (r : I → I → Bool) (hr : pass r) :
    ∃ l : List I, l.Nodup ∧ (∀ i, i ∈ l) ∧ l.Pairwise (fun i j => r i j = true) := by
  classical
  let _:=Fintype.ofFinite I
  let le:=fun i j => i = j ∨ r i j = true
  let _ : IsTrans I le := ⟨by
    rintro i j k (rfl|a) h; · exact h
    rcases h with rfl|b; · exact Or.inr a
    exact Or.inr (hr.2.2 _ _ _ a b)⟩
  let _ : Std.Antisymm le := ⟨by
    intro i j a b; by_contra neq
    have f:=a.resolve_left neq; have g:=b.resolve_left (Ne.symm neq)
    have h:=hr.2.1 i j neq; simp_all⟩
  let _ : Std.Total le := ⟨by
    intro i j; by_cases e : i = j; · exact Or.inl (Or.inl e)
    have h:=hr.2.1 i j e; cases z:r i j <;> simp_all [le]⟩
  let l := (univ : Finset I).sort le
  have nd : l.Nodup := sort_nodup ..
  refine ⟨l,nd,fun i => (mem_sort le).mpr (mem_univ i),?_⟩
  apply List.pairwise_iff_getElem.mpr; intro i j hi hj ij
  have p:=List.pairwise_iff_getElem.mp (pairwise_sort (univ : Finset I) le) i j hi hj ij
  exact p.resolve_left (List.pairwise_iff_getElem.mp nd i j hi hj ij)

private def mix {I : Type*} (r s : I → I → Bool) (f : I → Bool) (i j : I) :=
  if f i then s i j else r i j

private theorem assemble {I : Type*} (r s : I → I → Bool) (hr : pass r) (hs : pass s)
    (f : I → Bool) (same : ∀ i j, r i j ≠ s i j → f i = f j) : pass (mix r s f) := by
  classical
  have atBit i j c (agree : r i j ≠ s i j → f i = c) :
      mix r s f i j = if c then s i j else r i j := by
    by_cases e : r i j = s i j
    · simp [mix,e]
    · simp [mix,agree e]
  refine ⟨fun i => by cases z:f i <;> simp [mix,z,hr.1,hs.1],?_,?_⟩
  · intro i j ne
    rw [atBit j i (f i) (same j i),hr.2.1 i j ne,hs.2.1 i j ne]
    cases z:f i <;> simp [mix,z]
  · intro i j k a b
    let c:=if r i k ≠ s i k then f i else f j
    have ab:=atBit i j c (fun h => by dsimp [c]; split_ifs <;> first | rfl | exact same i j h)
    have bc:=atBit j k c (fun h => by
      dsimp only [c]; split_ifs with e
      · exact (same j k h).trans (same i k e).symm
      · rfl)
    have ac:=atBit i k c (fun h => by simp [c,h]); rw [ab] at a; rw [bc] at b; rw [ac]
    cases value:c <;> simp only [value,Bool.false_eq_true,↓reduceIte] at a b ⊢ <;>
      first | exact hr.2.2 _ _ _ a b | exact hs.2.2 _ _ _ a b

private theorem discrete {a b c d : Bool} (h : 1 + a.toNat + b.toNat = 1 + c.toNat + d.toNat) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem compare {I : Type*} (r s p q : I → I → Bool) (hr : pass r) (hs : pass s)
    (hp : pass p) (hq : pass q) (eq : ∀ i j, reading r s i j = reading p q i j)
    (free : ∀ i j k, r i j ≠ s i j → r j k ≠ s j k → r i k = s i k) :
    ∃ f : I → Bool, (∀ i j, r i j ≠ s i j → f i = f j) ∧ p = mix r s f ∧ q = mix s r f := by
  classical
  have pair i j := discrete (eq i j)
  have fix (i j) (u : r i j = s i j) : p i j = r i j ∧ q i j = r i j := by
    rcases pair i j with h|h <;> grind
  have reflected (u v : I → I → Bool) (hu : pass u) (hv : pass v) {i j k}
      (a : u i j ≠ v i j) (b : u j k ≠ v j k) (c : u i k = v i k) : u i j ≠ u j k := by
    intro equal; have ij : i ≠ j := by rintro rfl; simp [hu.1,hv.1] at a
    have jk : j ≠ k := by rintro rfl; simp [hu.1,hv.1] at b
    have mono (w : I → I → Bool) (hw : pass w) (eq : w i j = w j k) : w i k = w i j := by
      cases t:w i j
      · have ij' := hw.2.1 i j ij; have jk' := hw.2.1 j k jk
        have ki : w k i = true := hw.2.2 _ _ _ (by rw [jk',←eq,t]; rfl) (by rw [ij',t]; rfl)
        by_cases ik : i = k
        · subst k; exact hw.1 _
        · rw [hw.2.1 i k ik] at ki; simpa using ki
      · exact hw.2.2 _ _ _ t (eq ▸ t)
    have x:=Bool.eq_not_of_ne (Ne.symm a); have y:=Bool.eq_not_of_ne (Ne.symm b)
    have m:=mono u hu equal; have n:=mono v hv (by rw [x,y,equal])
    have fail := m.symm.trans (c.trans (n.trans x)); cases e:u i j <;> simp [e] at fail
  have incident {i j k} (a : r i j ≠ s i j) (b : r j k ≠ s j k) :
      (p i j ≠ r i j) ↔ (p j k ≠ r j k) := by
    have edge {x y} (w : r x y ≠ s x y) : p x y ≠ q x y := by rcases pair x y with h|h <;> grind
    have c:=free i j k a b; have same:=fix i k c
    have h:=Bool.eq_not_of_ne (reflected r s hr hs a b c)
    have z:=Bool.eq_not_of_ne (reflected p q hp hq (edge a) (edge b) (same.1.trans same.2.symm))
    simp [h,z]
  let f:=fun i => decide (∃ j, r i j ≠ s i j ∧ p i j ≠ r i j)
  have rev (u v : I → I → Bool) (hu : pass u) (hv : pass v) {i j} (ij : i ≠ j) :
      (u i j ≠ v i j) ↔ u j i ≠ v j i := by rw [hu.2.1 i j ij,hv.2.1 i j ij]; simp
  have bits (i j) (a : r i j ≠ s i j) : f i = true ↔ p i j ≠ r i j := by
    have ij : i ≠ j := by rintro rfl; simp [hr.1,hs.1] at a
    simp only [f,decide_eq_true_eq]; constructor
    · rintro ⟨k,b,h⟩; exact (rev p r hp hr ij).mpr ((incident ((rev r s hr hs ij).mp a) b).mpr h)
    · exact fun h => ⟨j,a,h⟩
  have seam i j (a : r i j ≠ s i j) : f i = f j := by
    have ij : i ≠ j := by rintro rfl; simp [hr.1,hs.1] at a
    have z:=((bits i j a).trans (rev p r hp hr ij)).trans (bits j i ((rev r s hr hs ij).mp a)).symm
    cases h:f i <;> cases l:f j <;> simp_all
  have choose : ∀ a b c d g : Bool, (a = c ∧ b = d ∨ a = d ∧ b = c) →
      (a ≠ b → (g = true ↔ c ≠ a)) →
      c = (if g then b else a) ∧ d = (if g then a else b) := by decide
  have sel i j:=choose _ _ _ _ _ (pair i j) (bits i j)
  exact ⟨f,seam,funext (fun i => funext (fun j => (sel i j).1)),
    funext (fun i => funext (fun j => (sel i j).2))⟩

/-- **Pair counts leave one pass switch per triangle-free disagreement component.**
On a finite alphabet two permutation passes form one word. A third pair of passes is proposed.
No three names have disagreements on all three comparisons between the reference passes. Then
the proposed passes give exactly the same scattered pair counts if and only if they arise by
choosing one switch value per disagreement component. At names switched on, exchange the two
passes' comparisons; at other names keep both. Isolated names have no observable switch. Every
component selection actually gives two permutation lists, even if different components are
switched independently. No externally supplied position anchor is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies scattered occurrences. The phase-component classification is local. Proved here. -/
theorem phases {I : Type*} [Finite I] (r s p q : I → I → Bool) (hr : pass r) (hs : pass s)
    (free : ∀ i j k, r i j ≠ s i j → r j k ≠ s j k → r i k = s i k) :
    (pass p ∧ pass q ∧ ∀ i j, reading r s i j = reading p q i j) ↔
    ∃ f : I → Bool, (∀ i j, r i j ≠ s i j → f i = f j) ∧
      (∀ i j, p i j = if f i then s i j else r i j) ∧
      (∀ i j, q i j = if f i then r i j else s i j) ∧
      ∃ l v : List I, l.Nodup ∧ v.Nodup ∧ (∀ i, i ∈ l ∧ i ∈ v) ∧
        l.Pairwise (fun i j => p i j = true) ∧ v.Pairwise (fun i j => q i j = true) := by
  constructor
  · rintro ⟨hp,hq,eq⟩; obtain ⟨f,seam,rfl,rfl⟩:=compare r s p q hr hs hp hq eq free
    obtain ⟨l,d,u,a⟩:=perms _ hp; obtain ⟨v,e,t,b⟩:=perms _ hq
    exact ⟨f,seam,fun _ _ => rfl,fun _ _ => rfl,l,v,d,e,fun i => ⟨u i,t i⟩,a,b⟩
  · rintro ⟨f,seam,a,b,_⟩; have ep : p = mix r s f := funext (fun i => funext (a i))
    have eq : q = mix s r f := funext (fun i => funext (b i)); subst p; subst q
    refine ⟨assemble r s hr hs f seam,assemble s r hs hr f (fun i j h => seam i j h.symm),?_⟩
    intro i j; cases z:f i <;> simp [mix,reading,z]; omega


/-- **Every assignment of pass switches constant on the disputed edges gives two actual lists.**
Two reference comparisons are strict permutation passes on the same finite alphabet. At each
name choose a bit, equal at the endpoints of every pair where the passes disagree. Mixing
the two passes in opposite directions with these bits yields strict passes, actual permutation
lists, and the unchanged pair-count table. This construction does not need triangle-freeness.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered words. The simultaneous two-pass realization is local. Proved here. -/
theorem realize {I : Type*} [Finite I] (r s : I → I → Bool) (hr : pass r) (hs : pass s)
    (f : I → Bool) (seam : ∀ i j, r i j ≠ s i j → f i = f j) :
    let p := fun i j => if f i then s i j else r i j
    let q := fun i j => if f i then r i j else s i j
    pass p ∧ pass q ∧ (∀ i j, reading p q i j = reading r s i j) ∧
      ∃ l v : List I, l.Nodup ∧ v.Nodup ∧ (∀ i,i ∈ l ∧ i ∈ v) ∧
        l.Pairwise (fun i j => p i j = true) ∧ v.Pairwise (fun i j => q i j = true) := by
  have a:=assemble r s hr hs f seam; have b:=assemble s r hs hr f (fun i j h => seam i j h.symm)
  obtain ⟨l,d,u,x⟩:=perms _ a; obtain ⟨v,e,t,y⟩:=perms _ b
  refine ⟨a,b,?_,l,v,d,e,fun i => ⟨u i,t i⟩,x,y⟩
  intro i j; cases bit:f i <;> simp [reading,bit]; omega

/-- **Extra comparisons must hit every nontrivial disagreement component.**
Two strict passes on a finite alphabet have triangle-free disagreements. In addition to every
scattered pair count, the first-pass orientation is revealed on a prescribed menu of ordered
pairs. These data identify both passes exactly if and only if, from every disputed pair's
first endpoint, some measured disputed pair's first endpoint is reachable by disputed edges.
A probe on an undisputed pair cannot replace a probe in an untouched component.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies comparisons between positions. The component isolation test is local. Proved here. -/
theorem extra {I : Type*} [Finite I] (r s : I → I → Bool) (hr : pass r) (hs : pass s)
    (free : ∀ i j k, r i j ≠ s i j → r j k ≠ s j k → r i k = s i k) (M : I → I → Prop) :
    let edge := fun i j => r i j ≠ s i j
    (∀ p q, pass p → pass q → (∀ i j, reading r s i j = reading p q i j) →
      (∀ i j, M i j → p i j = r i j) → p = r ∧ q = s) ↔
      ∀ i j, edge i j → ∃ a b, ReflTransGen edge i a ∧ M a b ∧ edge a b := by
  classical
  intro edge
  have sym {a b} (h : edge a b) : edge b a := by
    have ne : a ≠ b := by rintro rfl; exact h ((hr.1 _).trans (hs.1 _).symm)
    dsimp only [edge] at *; rw [hr.2.1 a b ne,hs.2.1 a b ne]; simpa using h
  constructor
  · intro unique i j diff; by_contra absent
    let f:=fun a => decide (ReflTransGen edge i a)
    have locked a b (e : edge a b) : f a = f b := by
      apply decide_eq_decide.mpr; exact ⟨fun p => p.tail e,fun p => p.tail (sym e)⟩
    have made:=realize r s hr hs f locked
    have kept a b (m : M a b) : mix r s f a b = r a b := by
      by_cases here : ReflTransGen edge i a
      · have equal : r a b = s a b := by by_contra bad; exact absent ⟨a,b,here,m,bad⟩
        simp [mix,f,here,equal]
      · simp [mix,f,here]
    have yes:=unique _ _ made.1 made.2.1 (fun a b => (made.2.2.1 a b).symm) kept
    have eq:=congrFun (congrFun yes.1 i) j
    change mix r s f i j = r i j at eq
    exact diff (by simpa [mix,f,ReflTransGen.refl] using eq.symm)
  · intro hits p q hp hq obs read; obtain ⟨f,locked,rfl,rfl⟩:=compare r s p q hr hs hp hq obs free
    have propagate {i a} (path : ReflTransGen edge i a) : f i = f a := by
      induction path with | refl => rfl | tail _ e ih => exact ih.trans (locked _ _ e)
    have off {i j} (e : edge i j) : f i = false := by
      obtain ⟨a,b,path,measured,diff⟩:=hits i j e; rw [propagate path]
      have keep:=read a b measured; cases bit:f a; · rfl
      exact (diff (by simpa only [mix,bit,↓reduceIte] using keep.symm)).elim
    constructor <;> funext i j <;> by_cases same : r i j = s i j
    · simp [mix,same]
    · simp [mix,off same]
    · simp [mix,same]
    · simp [mix,off same]

end DoublePhase
