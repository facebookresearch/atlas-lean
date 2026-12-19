/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Max
public import Mathlib.Computability.DFA
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Composable threshold queries for signed contiguous word factors -/

@[expose] public section
namespace FactorJoin

/-- **An interface records which ends may be trimmed and which score thresholds are met.**
The two bits permit trimming on the left and right respectively. False at both ends
requires the whole segment. The states refer only to the kept contiguous portion.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 1, §1.5, factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures supply
word factors and deterministic runs. Defined here. -/
abbrev Table (Q : Type*) := Bool → Bool → Q → Q → Int → Prop

/-- **A segment summary answers all four boundary versions of a scored run query.**
The empty retained word has score zero and fixes its starting state. Rewards may be
negative; only contiguous retained positions contribute.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 1, §1.5, factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures supply
contiguous factors and acceptance runs. Defined here. -/
def summary {A Q : Type*} (M : DFA A Q) (s : List (A × Int)) : Table Q := fun l r p q k =>
  ∃ a u b,s=a++u++b ∧ (l=true ∨ a=[]) ∧ (r=true ∨ b=[]) ∧
    M.evalFrom p (u.map Prod.fst)=q ∧ k≤(u.map Prod.snd).sum

/-- **Joining two tables permits wholly internal or boundary-crossing witnesses.**
Internal witnesses may discard the other segment on the side where trimming is allowed.
At a crossing the middle state must agree and the two score thresholds add.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 1, §1.5, factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies composition of word runs. Defined here. -/
def join {Q : Type*} (L R : Table Q) : Table Q := fun l r p q k =>
  (r=true ∧ L l true p q k) ∨ (l=true ∧ R true r p q k) ∨
  ∃ m i j,L l false p m i ∧ R false r m q j ∧ k ≤ i+j

/-- **Joining summaries gives the exact summary of concatenation in either association.**
For each pair of endpoint states, both trim permissions and every signed threshold,
the composed table holds exactly when the concatenated input has a qualifying factor.
Consequently the tables of three actual segments can be combined in either order.
The alphabet and state type need not be finite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 1, §1.5, factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures supply
word runs and contiguous factors. Proved here. -/
theorem compose {A Q : Type*} (M : DFA A Q) (x y : List (A × Int)) :
    summary M (x++y)=join (summary M x) (summary M y) ∧ ∀ z : List (A × Int),
      join (join (summary M x) (summary M y)) (summary M z)=
        join (summary M x) (join (summary M y) (summary M z)) := by
  have law (x y : List (A × Int)) : summary M (x++y)=join (summary M x) (summary M y) := by
    funext l r p q k; apply propext; constructor
    · rintro ⟨a,u,b,e,al,br,ev,cs⟩; rw [List.append_assoc] at e
      rcases List.append_eq_append_iff.mp e with ⟨v,av,yv⟩|⟨v,xv,uv⟩
      · have ly : l=true ∨ v=[] := by
          rcases al with h|h; · exact Or.inl h
          rw [av,List.append_eq_nil_iff] at h; exact Or.inr h.2
        by_cases lt : l=true
        · exact Or.inr (Or.inl ⟨lt,v,u,b,by simpa [List.append_assoc] using yv,Or.inl rfl,br,ev,cs⟩)
        · obtain rfl := ly.resolve_left lt; have xn : x=[] := by simpa [av] using al.resolve_left lt
          subst x; refine Or.inr (Or.inr ⟨p,0,k,⟨[],[],[],rfl,Or.inr rfl,Or.inr rfl,rfl,by simp⟩,
            ⟨[],u,b,by simpa using yv,Or.inr rfl,br,ev,cs⟩,by omega⟩)
      · rcases List.append_eq_append_iff.mp uv with ⟨w,uw,yw⟩|⟨w,vw,bw⟩
        · by_cases rt : r=true
          · exact Or.inl ⟨rt,a,u,w,by simp [xv,uw,List.append_assoc],al,Or.inl rfl,ev,cs⟩
          · have eb := br.resolve_left rt; have both := List.append_eq_nil_iff.mp (yw.symm.trans eb)
            obtain ⟨rfl,rfl⟩ := both; refine Or.inr (Or.inr ⟨q,k,0,?_,?_,by omega⟩)
            · exact ⟨a,u,[],by simp [xv,uw],al,Or.inr rfl,ev,cs⟩
            · exact ⟨[],[],[],rfl,Or.inr rfl,Or.inr rfl,rfl,by simp⟩
        · refine Or.inr (Or.inr ⟨M.evalFrom p (v.map Prod.fst),(v.map Prod.snd).sum,
            (w.map Prod.snd).sum,?_,?_,?_⟩)
          · exact ⟨a,v,[],by simp [xv],al,Or.inr rfl,rfl,le_rfl⟩
          · refine ⟨[],w,b,by simpa using bw,Or.inr rfl,br,?_,le_rfl⟩
            simpa [vw,List.map_append,DFA.evalFrom_of_append] using ev
          · simpa [vw] using cs
    · rintro (⟨rfl,a,u,b,e,al,_,ev,cs⟩|⟨rfl,a,u,b,e,_,br,ev,cs⟩|⟨m,i,j,L,R,bill⟩)
      · exact ⟨a,u,b++y,by simp [e,List.append_assoc],al,Or.inl rfl,ev,cs⟩
      · exact ⟨x++a,u,b,by simp [e,List.append_assoc],Or.inl rfl,br,ev,cs⟩
      · obtain ⟨a,u,b,hx,al,bt,ev,cs⟩ := L; obtain ⟨c,v,d,hy,ct,dr,ev',cs'⟩ := R
        simp only [Bool.false_eq_true,false_or] at bt ct; subst b; subst c
        refine ⟨a,u++v,d,by simp [hx,hy,List.append_assoc],al,dr,?_,?_⟩
        · simpa [DFA.evalFrom_of_append,ev] using ev'
        · simp; omega
  exact ⟨law x y,fun z => by simp only [←law,List.append_assoc]⟩

/-- **Each boundary-and-state entry needs only one optional signed score.**
Failure is distinct from every integer, including zero and negative scores. For any
fixed pair of trim permissions and endpoint states, the single stored maximum answers
all threshold queries exactly. The score is an attained value, not merely a bound.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 1, §1.5, factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures supply
word runs and factors. Proved here. -/
theorem maximumEntry {A Q : Type*} (M : DFA A Q) (s : List (A × Int)) (l r : Bool) (p q : Q) :
    ∃! o : Option Int,∀ k,summary M s l r p q k ↔ ∃ z,o=some z ∧ k≤z := by
  classical
  let C := s.sublists.toFinset.filter (fun u => (∃ a b,s=a++u++b ∧ (l=true ∨ a=[]) ∧
    (r=true ∨ b=[])) ∧ M.evalFrom p (u.map Prod.fst)=q)
  let score (u : List (A × Int)) := (u.map Prod.snd).sum
  have query (k) : summary M s l r p q k ↔ ∃ u ∈ C,k≤score u := by
    constructor
    · rintro ⟨a,u,b,e,al,br,hit,cap⟩; refine ⟨u,Finset.mem_filter.mpr ⟨?_,⟨a,b,e,al,br⟩,hit⟩,cap⟩
      apply List.mem_toFinset.mpr; apply List.mem_sublists.mpr; rw [e]
      exact List.sublist_append_of_sublist_left (List.sublist_append_right a u)
    · rintro ⟨u,um,cap⟩; obtain ⟨⟨a,b,e,al,br⟩,hit⟩ := (Finset.mem_filter.mp um).2
      exact ⟨a,u,b,e,al,br,hit,cap⟩
  by_cases avail : C.Nonempty
  · obtain ⟨u,um,hi⟩ := Finset.exists_max_image C score avail
    have eq (k) : summary M s l r p q k ↔ k≤score u := (query k).trans
      ⟨fun ⟨w,wm,le⟩ => le.trans (hi w wm),fun le => ⟨u,um,le⟩⟩
    refine ⟨some (score u),fun k => by simp [eq],?_⟩; intro o h
    obtain ⟨z,rfl,le⟩ := (h _).1 ((eq _).2 le_rfl); congr 1
    exact le_antisymm ((eq _).1 ((h z).2 ⟨z,rfl,le_rfl⟩)) le
  · have no (k) : ¬summary M s l r p q k := fun h => by
      obtain ⟨u,um,_⟩ := (query _).1 h; exact avail ⟨u,um⟩
    refine ⟨none,fun k => by simp [no],?_⟩; intro o h; cases o with
    | none => rfl
    | some z => exact (no z ((h z).2 ⟨z,rfl,le_rfl⟩)).elim

end FactorJoin
