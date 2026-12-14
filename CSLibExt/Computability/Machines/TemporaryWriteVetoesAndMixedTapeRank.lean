/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Choosing an overwrite order as temporary cell vetoes arrive -/

@[expose] public section
namespace VetoWrites
open Finset Submodule Module
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The observable row space contains exactly the linear combinations visible at a mixed cut.**
Give the old and desired new linear read row at each named cell. The set of already written
cells selects the new row at those cells and the old row at every other one. Taking their
linear span does not give the observer access to either unexposed version of an overwritten
cell. Its codimension in the full row space is the number of missing linear directions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed cells. The mixed observation space is local. Defined here. -/
noncomputable def seen (K : Type*) [Field K] {V I : Type*} [AddCommGroup V] [Module K V]
    (old new : I → V) (S : Finset I) : Submodule K V := by
  classical exact span K (Set.range (fun i => if i∈S then new i else old i))

private theorem put [DecidableEq I] [FiniteDimensional K V] (old new : I → V) (S : Finset I)
    (i : I) (h : i ∉ S) :
    let K₀:=seen K old new S
    let K₁:=seen K old new (insert i S)
    finrank K K₀ ≤ finrank K K₁+1 ∧ (new i∉K₀ → finrank K K₀≤finrank K K₁) := by
  classical
  intro A B
  let f:=fun j => if j∈S then new j else old j
  let R:=span K (f '' {j | j≠i})
  have before : A=R ⊔ span K {old i} := by
    dsimp only [A,seen,R]; rw [←span_union]; congr 1; ext x; constructor
    · rintro ⟨j,rfl⟩; by_cases eq:j=i
      · right; subst j; simp [h]
      · left; exact ⟨j,eq,by simp [f]⟩
    · rintro (⟨j,_,rfl⟩|e)
      · exact ⟨j,by simp [f]⟩
      · exact ⟨i,by simpa [h] using e.symm⟩
  have after : B=R ⊔ span K {new i} := by
    dsimp only [B,seen,R]; rw [←span_union]; congr 1; ext x; constructor
    · rintro ⟨j,rfl⟩; by_cases eq:j=i
      · subst j; right; simp
      · left; exact ⟨j,eq,by simp [f,eq]⟩
    · rintro (⟨j,ne,rfl⟩|e)
      · exact ⟨j,by simp [f,show j≠i from ne]⟩
      · exact ⟨i,by simpa using e.symm⟩
  have cap : finrank K (span K {old i})≤1 := by
    simpa using finrank_span_le_card (R:=K) ({old i}:Set V)
  have first:=Submodule.finrank_add_le_finrank_add_finrank R (span K {old i})
  have rb : R≤B := after ▸ le_sup_left; have ra : R≤A := before ▸ le_sup_left
  have ab : finrank K A≤finrank K R+1 := by rw [before]; omega
  have le:=Submodule.finrank_mono rb; refine ⟨by omega,?_⟩; intro free
  have x : new i∈B := by
    rw [after]
    exact (show span K {new i} ≤ R ⊔ span K {new i} from le_sup_right) (subset_span
        (Set.mem_singleton _))
  have ne : R≠B := fun eq => free (ra (eq ▸ x))
  have more:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne rb ne); omega

/-- **Temporary vetoes of at most $q$ cells cost at most $q+1$ missing linear directions.**
The old and new read rows each span the finite-dimensional row space over a
field. Starting with the old tape, a scheduler can choose one untouched nonvetoed write in
response to each current veto set, without using future vetoes. At most $q$ cells may be
vetoed at a time and some untouched cell is legal before completion. The initial tape has
full rank; after each legal choice the codimension is bounded by $q+1$. Each choice strictly
increases the written set, giving termination on a finite roster.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies individual writes. The online rank guarantee is local. Proved here. -/
theorem schedule [DecidableEq I] [FiniteDimensional K V] (old new : I → V)
    (source : span K (Set.range old) = ⊤) (target : span K (Set.range new) = ⊤) (q : ℕ) :
    seen K old new ∅=⊤ ∧ ∀ S B : Finset I, B.card≤q →
      finrank K V≤finrank K (seen K old new S)+(q+1) →
      (∃ i,i∉S ∧ i∉B) → ∃ i,i∉S ∧ i∉B ∧
        finrank K V≤finrank K (seen K old new (insert i S))+(q+1) := by
  classical
  refine ⟨by simpa [seen] using source,?_⟩; intro S B few ok legal
  let A:=seen K old new S
  by_cases safe : finrank K V≤finrank K A+q
  · obtain ⟨i,si,bi⟩:=legal; refine ⟨i,si,bi,?_⟩; have step:=(put (K:=K) old new S i si).1
    change finrank K A≤_ at step; omega
  · have avail : ∃ i,i∉B ∧ new i∉A := by
      by_contra! none; let P:=span K ((↑(B.image new)) : Set V)
      have le : span K (Set.range new)≤A⊔P := span_le.mpr (by
        rintro v ⟨i,rfl⟩; by_cases b : i∈B
        · exact (show P ≤ A ⊔ P from le_sup_right) (subset_span (mem_image_of_mem _ b))
        · exact (show A ≤ A ⊔ P from le_sup_left) (none i b))
      rw [target] at le; have dim:=Submodule.finrank_mono le; rw [finrank_top] at dim
      have split:=Submodule.finrank_add_le_finrank_add_finrank A P
      have cap : finrank K P≤(B.image new).card := by
        simpa [P] using finrank_span_le_card (R:=K) (↑(B.image new):Set V)
      have im:=card_image_le (s:=B) (f:=new); omega
    obtain ⟨i,bi,out⟩:=avail; have si : i∉S := by
      intro hit; apply out; apply subset_span; exact ⟨i,by simp [hit]⟩
    refine ⟨i,si,bi,?_⟩; have progress:=(put (K:=K) old new S i si).2 out; omega

private def mate {m : ℕ} (i : Fin m × Bool) := (i.1,!i.2)
private theorem twice {m : ℕ} (i : Fin m × Bool) : mate (mate i)=i := by simp [mate]

/-- **A tape of disjoint swaps forces all $q+1$ losses even against adaptive ordering.**
For $m=q+1$ binary cell pairs the target interchanges the two cells of each pair, so both
the old and new read rows form bases. Until $m$ writes have happened an adversary vetoes the
partners of cells already written. The veto is within budget and leaves a legal new cell.
Whatever legal indices the scheduler chooses, no pair can be touched twice in these first
$m$ writes. At the resulting cut at most $m$ independent rows out of $2m$ are visible. The
argument concerns the currently permitted orders, not a particular unfavorable fixed order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape cells. The unavoidable temporary-veto loss is local. Proved here. -/
theorem force (q : ℕ) : let I:=Fin (q+1) × Bool; let old:=Pi.basisFun (ZMod 2) I
    ∃ flip : I → I, Function.Involutive flip ∧ span (ZMod 2) (Set.range (fun i => old (flip i)))=⊤ ∧
      (∀ S : Finset I, S.card<q+1 → (S.image flip).card≤q ∧ ∃ i,i∉S ∧ i∉S.image flip) ∧
      (∀ (S : Finset I) i, Disjoint S (S.image flip) → i∉S → i∉S.image flip →
        Disjoint (insert i S) ((insert i S).image flip)) ∧
      (∀ S : Finset I, S.card=q+1 → Disjoint S (S.image flip) →
        finrank (ZMod 2) (seen (ZMod 2) old (fun i => old (flip i)) S)≤q+1) := by
  classical
  intro I old; let f : I → I:=mate; have inv : Function.Involutive f:=twice
  have size : Fintype.card I=2*(q+1) := by simp [I,mul_comm]
  have fixed (i : I) : f i≠i := by
    rcases i with ⟨i,b⟩; intro e; have h:=congrArg Prod.snd e; cases b <;> contradiction
  refine ⟨f,inv,?_,?_,?_,?_⟩
  · have ran : Set.range (fun i => old (f i))=Set.range old := by
      ext x; constructor
      · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
      · rintro ⟨i,rfl⟩; exact ⟨f i,congrArg old (inv i)⟩
    rw [ran,old.span_eq]
  · intro S small; have a:=card_image_le (s:=S) (f:=f); refine ⟨by omega,?_⟩
    have c:=card_union_le S (S.image f); obtain ⟨i,_,out⟩:=exists_mem_notMem_of_card_lt_card
      (s:=S ∪ S.image f) (t:=univ) (by rw [card_univ,size]; omega)
    exact ⟨i,fun h => out (mem_union_left _ h),fun h => out (mem_union_right _ h)⟩
  · intro S i d off free; rw [image_insert]; apply disjoint_left.mpr; intro x hx h
    rcases mem_insert.mp hx with rfl|s <;> rcases mem_insert.mp h with eq|v
    · exact fixed _ eq.symm
    · exact free v
    · exact free (mem_image.mpr ⟨x,s,by rw [eq,inv]⟩)
    · exact disjoint_left.mp d s v
  · intro S n dis
    have contained : seen (ZMod 2) old (fun i => old (f i)) S ≤ span (ZMod 2)
        (↑(Sᶜ.image old):Set _) := by
      apply span_le.mpr; rintro _ ⟨i,rfl⟩; apply subset_span; by_cases hit : i∈S
      · have off : f i∉S := fun h => disjoint_left.mp dis h (mem_image_of_mem _ hit)
        simp only [ite_eq_left hit]; exact mem_image_of_mem _ (mem_compl.mpr off)
      · simp only [ite_eq_right hit]; exact mem_image_of_mem _ (mem_compl.mpr hit)
    have d:=Submodule.finrank_mono contained
    have p : finrank (ZMod 2) (span (ZMod 2) (↑(Sᶜ.image old):Set (I → ZMod 2))) ≤
        (Sᶜ.image old).card := by
      simpa using finrank_span_le_card (R:=ZMod 2) (↑(Sᶜ.image old):Set (I → ZMod 2))
    have c:=card_image_le (s:=Sᶜ) (f:=old); rw [card_compl,size,n] at c; omega


/-- **A finite legal play completes even if each veto depends on the earlier write order.**
On a finite cell roster take two spanning lists of rows in a finite-dimensional space over
a field. For each reversed history of different writes the next veto names at most the given
budget of cells. Before completion at least one unwritten cell is not vetoed. There is a
complete ordering that respects those vetoes and stays within one more than the budget in
missing row dimensions at every prefix, including the initial and final tapes.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies individual writes. The complete play against history-dependent vetoes is local.
Proved here. -/
theorem finish [Fintype I] [DecidableEq I] [FiniteDimensional K V] (old new : I → V)
    (source : span K (Set.range old) = ⊤) (target : span K (Set.range new) = ⊤) (q : ℕ)
    (veto : List I → Finset I) (few : ∀ l, (veto l).card ≤ q)
    (legal : ∀ l : List I,l.Nodup → l.toFinset≠univ → ∃ i,i∉l ∧ i∉veto l) :
    ∃ l : List I,l.Nodup ∧ l.toFinset=univ ∧ ∀ k≤l.length,
      let before := (l.take k).reverse
      finrank K V≤finrank K (seen K old new before.toFinset)+(q+1) ∧
      ∀ hk : k<l.length,l[k]∉veto before := by
  classical
  let good := fun l : List I => ∀ k≤l.length,
    finrank K V≤finrank K (seen K old new (l.take k).toFinset)+(q+1) ∧
    ∀ hk : k<l.length,l[k]∉veto (l.take k).reverse
  have game:=schedule old new source target q
  have fullOld : seen K old new ∅=⊤ := game.1
  let rank := fun S : Finset I => finrank K (seen K old new S)
  have rinit : rank ∅=finrank K V := (congrArg
      (fun P : Submodule K V => finrank K P) fullOld).trans (finrank_top K V)
  have init : good [] := by
    intro k h; obtain rfl:=Nat.le_zero.mp (by simpa using h : k≤0)
    change finrank K V≤rank ∅+(q+1) ∧ _
    rw [rinit]; simp
  have extend (l : List I) (nd : l.Nodup) (ok : good l) :
      ∃ m : List I,m.Nodup ∧ m.toFinset=univ ∧ good m := by
    generalize e : Fintype.card I-l.length=n
    induction n using Nat.strong_induction_on generalizing l with
    | ind n ih =>
      by_cases full : l.toFinset=univ; · exact ⟨l,nd,full,ok⟩
      have allowed:=legal l.reverse (List.nodup_reverse.mpr nd) (by
        simpa only [List.toFinset_reverse] using full)
      have last := (ok l.length le_rfl).1
      change finrank K V≤rank (l.take l.length).toFinset+(q+1) at last
      rw [List.take_length] at last
      obtain ⟨i,unused,free,width⟩:=game.2 l.toFinset (veto l.reverse) (few _)
        last (by simpa only [List.mem_toFinset,List.mem_reverse] using allowed)
      have lt : l.length<Fintype.card I := by
        have bound:=card_lt_card (ssubset_univ_iff.mpr full)
        simpa [List.toFinset_card_of_nodup nd] using bound
      have nd' : (l++[i]).Nodup := by
        apply List.nodup_append.mpr; refine ⟨nd,by simp,?_⟩
        intro a ha b hb eq; have e : a=i := eq.trans (List.mem_singleton.mp hb)
        exact unused (List.mem_toFinset.mpr (e ▸ ha))
      apply ih (m:=Fintype.card I-(l++[i]).length) (by simp; omega) (l++[i]) nd' _ rfl
      intro k h; by_cases prior : k≤l.length
      · have t : (l++[i]).take k=l.take k := List.take_append_of_le_length prior
        rw [t]; refine ⟨(ok k prior).1,?_⟩; intro hk; by_cases eq:k=l.length
        · subst k; simpa [List.take_length,List.getElem_append_right le_rfl] using free
        · simpa [List.getElem_append_left (by omega : k<l.length)] using (ok k prior).2 (by omega)
      · have eq : k=(l++[i]).length := by simp at h ⊢; omega
        subst k; refine ⟨?_,by omega⟩
        change finrank K V≤rank _+(q+1); rw [List.take_length,List.toFinset_append];
        simpa [union_comm] using (show finrank K V≤rank (insert i l.toFinset)+(q+1) from width)
  obtain ⟨l,nd,full,ok⟩:=extend [] (by simp) init
  refine ⟨l,nd,full,?_⟩; intro k h; dsimp only
  change finrank K V≤rank _+(q+1) ∧ _; rw [List.toFinset_reverse]; exact ok k h

end VetoWrites
