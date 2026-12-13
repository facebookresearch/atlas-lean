/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Order independence of two constrained shuffles -/

@[expose] public section
namespace BlockPass

/-- **A shuffle permutes occurrences only among equal block names.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The block restriction is local. Defined here. -/
def within {I K : Type*} (p : I → K) (e : Equiv.Perm I) := ∀ i,p (e i)=p i

/-- **Every word can undergo two block shuffles in either order exactly for noncrossing classes.**
Two classes cross when they meet and both have an occurrence outside the other.
When this is avoided, any prescribed pair of shuffles can be refactored in the
opposite order as an identical permutation of all occurrences. Otherwise even
a binary input word distinguishes the two orders. Equality of the two-pass
one-particle reachability relation does not suffice for a whole word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite words. The whole-word two-pass classification is local. Proved here. -/
theorem commute {I A B : Type*} [Finite I] (p : I → A) (q : I → B) :
    let refactor := ∀ e f : Equiv.Perm I,within p e → within q f →
      ∃ u v : Equiv.Perm I,within q u ∧ within p v ∧ ∀ i,e (f i)=u (v i)
    let binary := ∀ w : I → Bool,∀ e f : Equiv.Perm I,within p e → within q f →
      ∃ u v : Equiv.Perm I,within q u ∧ within p v ∧ ∀ i,w (e (f i))=w (u (v i))
    let nested := ∀ i j k,p j=p i → q k=q i → q j=q i ∨ p k=p i
    (refactor ↔ nested) ∧ (binary ↔ nested) := by
  classical
  let := Fintype.ofFinite I
  intro refactor binary nested
  have factor (h : nested) : refactor := by
    let small := fun i => ∀ j,p j=p i → q j=q i
    have pc i j (eq : p i=p j) : small i ↔ small j := by dsimp [small]; grind
    have qc i j (eq : q i=q j) : small i ↔ small j := by dsimp [small]; grind
    have big i (n : ¬small i) j (eq : q j=q i) : p j=p i := by
      dsimp [small] at n; push Not at n; grind
    intro e f ep fq; let g:=f.trans e
    let fixed (k : Equiv.Perm I) (side : I → Prop)
        [DecidablePred side] (constant : ∀ i,side (k i) ↔ side i) : Equiv.Perm I :=
      { toFun := fun i => if side i then k i else i
        invFun := fun i => if side i then k.symm i else i
        left_inv := fun i => by by_cases h : side i <;> simp [h,constant]
        right_inv := fun i => by
          have hh:=constant (k.symm i); simp only [Equiv.apply_symm_apply] at hh
          by_cases h : side i <;> simp_all }
    have preserve i : small (g i) ↔ small i := (pc _ _ (ep _)).trans (qc _ _ (fq _))
    let u := fixed g small preserve
    let v := fixed g (fun i => ¬small i) (fun i => not_congr (preserve i))
    refine ⟨u,v,?_,?_,?_⟩
    · intro i; dsimp [u,fixed]; split_ifs with si
      · exact ((qc _ _ (fq i)).2 si _ (ep (f i))).trans (fq i)
      · rfl
    · intro i; by_cases si : small i
      · simp [v,fixed,si]
      · simpa [v,fixed,si,g] using (ep _).trans (big i si _ (fq i))
    · intro i; change g i=_; by_cases si : small i <;> simp [u,v,fixed,si,preserve]
  have test (h : refactor) : binary := by
    intro w e f ep fq; obtain ⟨u,v,a,b,eq⟩:=h e f ep fq; exact ⟨u,v,a,b,fun i => congrArg w (eq i)⟩
  have necessary (h : binary) : nested := by
    intro i j k pj qk; by_contra! no
    have ij : i≠j := fun e => no.1 (e ▸ rfl); have ik : i≠k := fun e => no.2 (e ▸ rfl)
    have jk : j≠k := fun e => no.1 (e ▸ qk)
    let w := fun z => decide (q z=q i)
    let e:=Equiv.swap i j; let f:=Equiv.swap i k
    obtain ⟨u,v,uq,vp,fit⟩:=h w e f (by intro x; simp [e,Equiv.swap_apply_def]; grind)
      (by intro x; simp [f,Equiv.swap_apply_def]; grind)
    have output z : w (u (v z))=w (v z) := by dsimp [w]; rw [uq]
    let T := fun z => if p z=p i ∧ q z=q i then (1:ℤ) else 0
    have census := Equiv.sum_comp v T
    have matchAt z : T (v z)= (if p z=p i ∧ w (e (f z))=true then 1 else 0) := by
      rw [fit,output]; simp [T,w,vp z]
    rw [Finset.sum_congr rfl (fun z _ => matchAt z)] at census
    have change z : (if p z=p i ∧ w (e (f z))=true then (1:ℤ) else 0)=
        T z+(if z=j then 1 else 0) := by
      dsimp [e,f,T,w]; by_cases a : z=i <;> by_cases b : z=j <;> by_cases c : z=k <;>
        simp_all [Equiv.swap_apply_def]; grind
    simp only [change,Finset.sum_add_distrib] at census; simp at census
  exact ⟨⟨fun h => necessary (test h),factor⟩,⟨necessary,fun h => test (factor h)⟩⟩

private theorem extend {I K J : Type*} (h : I → K) (a b : J → I) (ai : Function.Injective a)
      (bi : Function.Injective b) (withinBlock : ∀ j, h (a j) = h (b j)) (S : Finset J) :
      ∃ e : Equiv.Perm I,within h e ∧ ∀ j ∈ S,e (a j)=b j := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _,fun _ => rfl,by simp⟩
    | @insert k S out ih =>
      obtain ⟨e,ep,ready⟩:=ih
      let x:=e (a k); let y:=b k; have colors : h x=h y := (ep _).trans (withinBlock _)
      refine ⟨e.trans (Equiv.swap x y),?_,?_⟩
      · intro i; change h ((Equiv.swap x y) (e i))=h i
        have start:=ep i
        by_cases ex : e i=x <;> by_cases ey : e i=y <;> simp [Equiv.swap_apply_def,ex,ey] <;> grind
      · intro j jm; rcases Finset.mem_insert.mp jm with rfl|old
        · exact Equiv.swap_apply_left ..
        · have ne : j≠k := fun z => out (z ▸ old)
          have ny : e (a j)≠y := by rw [ready j old]; exact bi.ne ne
          exact (Equiv.swap_apply_of_ne_of_ne (e.injective.ne (ai.ne ne)) ny).trans (ready j old)

/-- **Partial routing needs one distinct intermediate occurrence for each tagged request.**
In a finite word, tag any subset of distinct occurrences and prescribe distinct destinations. For
an ordered pair of shuffle passes, the request counts in all intersections of
source blocks of the first pass with destination blocks of the second are a
complete feasibility test. These local capacities suffice jointly even though
each pass must be one permutation of *every* position, including untagged ones.
Reversing the two block systems instead tests the opposite intersections.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed occurrences. The two-pass tagged capacity test is local. Proved here. -/
theorem route {I A B J : Type*} [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B]
    (p : I → A) (q : I → B) (s t : J → I) (si : Function.Injective s) (ti : Function.Injective t) :
    let need := fun a b => Finset.univ.filter (fun j => p (s j)=a ∧ q (t j)=b)
    let cell := fun a b => Finset.univ.filter (fun i => p i=a ∧ q i=b)
    (∃ e f : Equiv.Perm I,within p e ∧ within q f ∧ ∀ j,f (e (s j))=t j) ↔
      ∀ a b,(need a b).card≤(cell a b).card := by
  classical
  intro need cell
  constructor
  · rintro ⟨e,f,ep,fq,endp⟩ a b
    apply Finset.card_le_card_of_injOn (fun j => e (s j)) _ ((e.injective.comp si).injOn)
    intro j m; obtain ⟨pa,qb⟩:=(Finset.mem_filter.mp m).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ep _).trans pa,
      (fq _).symm.trans ((congrArg q (endp j)).trans qb)⟩
  · intro cap
    have emb a b : Nonempty ((need a b) ↪ (cell a b)) := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_coe] using cap a b)
    let E := fun a b => (emb a b).some
    have inN j : j ∈ need (p (s j)) (q (t j)) := by simp [need]
    let mid := fun j => ((E _ _ ⟨j,inN j⟩).val : I)
    have inside j : mid j ∈ cell (p (s j)) (q (t j)) := (E _ _ ⟨j,inN j⟩).property
    have hp j := (Finset.mem_filter.mp (inside j)).2.1
    have hq j := (Finset.mem_filter.mp (inside j)).2.2
    have faithful {a c : A} {b d : B} {i j : J} (mi : i ∈ need a b) (mj : j ∈ need c d)
        (pc : a=c) (qc : b=d) (eq : (E a b ⟨i,mi⟩).val=(E c d ⟨j,mj⟩).val) : i=j := by
      subst c; subst d; exact congrArg Subtype.val ((E a b).injective (Subtype.ext eq))
    have inj : Function.Injective mid := by
      intro i j eq
      exact faithful (inN i) (inN j) ((hp i).symm.trans ((congrArg p eq).trans (hp j)))
        ((hq i).symm.trans ((congrArg q eq).trans (hq j))) eq
    obtain ⟨e,ep,go⟩:=extend p s mid si inj (fun j => (hp j).symm) Finset.univ
    obtain ⟨f,fq,arr⟩:=extend q mid t inj ti hq Finset.univ
    exact ⟨e,f,ep,fq,fun j => by rw [go j (Finset.mem_univ _),arr j (Finset.mem_univ _)]⟩

end BlockPass
