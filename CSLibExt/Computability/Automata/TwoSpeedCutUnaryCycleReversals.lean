/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # What one- and two-tick cut counts retain of a unary transition table -/

@[expose] public section
namespace CutReversal
open Finset

/-- **A cut survey counts named starts that leave the chosen state set.**
Give a deterministic update f on a roster and a finite set S. Count the
states in S whose next state is not in S. For a two-tick survey use the
second iterate of f in place of f. No destination or departing state name
is attached to the observed count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unary transitions. The anonymous exit register is local. Defined here. -/
def exits {I : Type*} [DecidableEq I] (f : I → I) (S : Finset I) :=
  (S.filter (fun i => f i ∉ S)).card

private def arc {I : Type*} [DecidableEq I] (f : I → I) (i j : I) : ℤ := if f i=j then 1 else 0

private theorem internal {I : Type*} [DecidableEq I] (f : I → I) (S : Finset I) :
    (exits f S : ℤ)=S.card-∑ i ∈ S,∑ j ∈ S,arc f i j := by
  classical
  dsimp only [exits]; rw [card_eq_sum_ones S]; push_cast
  rw [←sum_sub_distrib,card_filter]; push_cast
  apply sum_congr rfl; intro i _; dsimp only [arc]; rw [sum_ite_eq]
  by_cases h : f i ∈ S <;> simp [h]

private theorem one {I : Type*} [DecidableEq I] (f g : I → I) :
    (∀ S,exits f S=exits g S) ↔ (∀ i,arc f i i=arc g i i) ∧
      (∀ i j, i≠j → arc f i j+arc f j i=arc g i j+arc g j i) := by
  classical
  have inside (S : Finset I) : exits f S=exits g S ↔
      (∑ i ∈ S,∑ j ∈ S,arc f i j)=∑ i ∈ S,∑ j ∈ S,arc g i j := by
    have a:=internal f S; have b:=internal g S; omega
  constructor
  · intro all; have diag i := (inside {i}).mp (all {i}); simp only [sum_singleton] at diag
    refine ⟨diag,?_⟩; intro i j ne
    have h:=(inside {i,j}).mp (all {i,j}); simp only [sum_pair ne] at h
    linarith [diag i,diag j]
  · rintro ⟨d,h⟩ S; apply (inside S).mpr
    have eq (i j : I) : arc f i j+arc f j i=arc g i j+arc g j i := by
      by_cases e : i=j; · subst j; rw [d]
      exact h i j e
    have total:=sum_congr (s₁:=S) rfl (fun i _ => sum_congr (s₁:=S) rfl (fun j _ => eq i j))
    simp only [sum_add_distrib] at total
    have sw (x : I → I) := sum_comm (s:=S) (t:=S) (f:=fun i j => arc x i j)
    rw [←sw f,←sw g] at total; linarith

private theorem reverseEdge {I : Type*} [DecidableEq I] {f g : I → I}
    (eq : ∀ S, exits f S = exits g S)
    {i : I} (move : f i ≠ g i) : g (f i)=i ∧ f (g i)=i ∧ f (f i)≠i ∧ g (g i)≠i := by
  obtain ⟨d,p⟩:=(one f g).mp eq
  have nf : f i≠i := by intro h; have e:=d i; simp [arc,h,show g i≠i by grind] at e
  have ng : g i≠i := by intro h; have e:=d i; simp [arc,h,nf] at e
  have a:=p i (f i) nf.symm; have b:=p i (g i) ng.symm
  dsimp only [arc] at a b; simp only [ite_true,ite_eq_right move,ite_eq_right (Ne.symm move)] at a b
  split_ifs at a b <;> simp_all

private theorem reverseSum {I : Type*} [DecidableEq I] {f g : I → I} (K : I → Prop)
    (same : ∀ i, ¬K i → f i = g i) (st : ∀ i, K i → K (f i) ∧ K (g i))
    (inv : ∀ i, K i → g (f i) = i ∧ f (g i) = i) : ∀ S,exits f S=exits g S := by
  apply (one f g).mpr; constructor
  · intro i; by_cases h : K i
    · have z:=inv i h; dsimp [arc]; split_ifs <;> grind
    · simp [arc,same i h]
  · intro i j _; by_cases hi : K i <;> by_cases hj : K j
    · have a:=inv i hi; have b:=inv j hj; dsimp [arc]; split_ifs <;> grind
    · have a:=st i hi; dsimp [arc]; rw [same j hj]; split_ifs <;> grind
    · have a:=st j hj; dsimp [arc]; rw [same i hi]; split_ifs <;> grind
    · simp [arc,same i hi,same j hj]

/-- **Two cut speeds permit reversal only on components with no incoming unchanged branch.**
For two unary updates on the same named roster, compare one-step exits and
separately two-step exits on every finite subset. Both surveys agree exactly
when, at each changed state, the two updates undo one another in both orders,
and at each unchanged state its common next state is also unchanged. In
particular a rival cannot reverse a cycle with even one incoming unchanged
edge. On a finite roster the changed region consists of whole isolated cycles
with opposite orientations; loops and doubled edges cannot be changed. No
bijectivity is assumed of either full table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state updates. The two-speed cut distinction is local. Proved here. -/
theorem speeds {I : Type*} [DecidableEq I] (f g : I → I) :
    ((∀ S, exits f S = exits g S) ∧ (∀ S, exits (f ∘ f) S = exits (g ∘ g) S)) ↔
      (∀ i, f i≠g i → g (f i)=i ∧ f (g i)=i) ∧ (∀ i, f i=g i → f (f i)=g (f i)) := by
  constructor
  · rintro ⟨first,second⟩
    refine ⟨fun i h => ⟨(reverseEdge first h).1,(reverseEdge first h).2.1⟩,?_⟩
    intro i same; by_contra move; let x:=f i; have xg : x=g i :=same
    have p:=reverseEdge first move
    have n : (f ∘ f) i≠(g ∘ g) i := by simpa [Function.comp_def,←same] using move
    have back:=(reverseEdge second n).1
    change g (g (f (f i)))=i at back; rw [p.1] at back
    apply p.2.2.2; rw [back,←same]
  · rintro ⟨inv,closed⟩; let K:=fun i => f i≠g i
    have stable i (h : K i) : K (f i) ∧ K (g i) := by
      obtain ⟨a,b⟩:=inv i h; constructor
      · intro e; have k:=closed (f i) e; rw [e,a] at k; exact h k
      · intro e; have k:=closed (g i) e; rw [b] at k; exact h k
    have fixed i (h : ¬K i) : f i=g i := not_ne_iff.mp h
    refine ⟨reverseSum K fixed stable inv,reverseSum K ?_ ?_ ?_⟩
    · intro i h; have e:=fixed i h; change f (f i)=g (g i); rw [←e,closed i e]
    · intro i h; exact ⟨(stable _ (stable i h).1).1,(stable _ (stable i h).2).2⟩
    · intro i h; obtain ⟨a,b⟩:=inv i h; obtain ⟨c,_⟩:=inv _ (stable i h).1
      obtain ⟨_,d⟩:=inv _ (stable i h).2
      change g (g (f (f i)))=i ∧ f (f (g (g i)))=i; rw [c,a,d,b]; exact ⟨rfl,rfl⟩

/-- **A reversible component has unique predecessors everywhere and a genuinely directed edge.**
The naming map assigns states to components. A named class is eligible if
every state in it has exactly one predecessor in the whole roster, and at
least one of its states does not return after two ticks. When the classes
are connected components of a finite unary table these are precisely the
isolated cycles of length at least three. Unused names cannot be eligible.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unary state updates. This criterion on component names is local. Defined here. -/
def eligible {I C : Type*} (f : I → I) (label : I → C) (c : C) : Prop :=
  (∀ i,label i=c → ∃! j,f j=i) ∧ ∃ i,label i=c ∧ f (f i)≠i

private theorem propagate {I : Type*} {p : I → Prop} (f : I → I) (step : ∀ i, p i ↔ p (f i))
    {i j : I} (path : Relation.EqvGen (fun x y => f x = y) i j) : p i ↔ p j := by
  induction path with
  | rel i j e => subst j; exact step i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- **The number of fitting unary tables is two raised to the number of eligible components.**
A named roster, not necessarily finite, has a deterministic update f and
finitely many component names. Two states have the
same component name exactly when a chain of forward or backward edges of f
connects them. A component can be reversed exactly when every state in it
has a unique predecessor and some state does not return after two ticks.
The count is of actual successor tables on the named states fitting both
exit surveys on every finite subset, not of tables up to state renaming. Different
eligible components can be reversed independently; unused names contribute
nothing.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic edges. The joint two-speed table census is local. Proved here. -/
theorem census {I C : Type*} [Finite C] [DecidableEq I] (f : I → I) (label : I → C)
    (classes : ∀ i j, label i = label j ↔ Relation.EqvGen (fun x y => f x = y) i j) :
    Nat.card {g : I → I // (∀ S,exits f S=exits g S) ∧ (∀ S,exits (f ∘ f) S=exits (g ∘ g) S)}=
      2^Nat.card {c // eligible f label c} := by
  classical
  let E:=fun i => eligible f label (label i)
  have lf i : label (f i)=label i := ((classes i (f i)).mpr (.rel _ _ rfl)).symm
  let back:=fun i => if h : E i then Classical.choose ((h.1 i rfl).exists) else f i
  have right i (h : E i) : f (back i)=i := by
    dsimp only [back]; rw [dite_eq_left h]; exact Classical.choose_spec ((h.1 i rfl).exists)
  have uniq i (h : E i) j (eq : f j=i) : back i=j := (h.1 i rfl).unique (right i h) eq
  have lb i (h : E i) : label (back i)=label i := by rw [←lf (back i),right i h]
  have left i (h : E i) : back (f i)=i := uniq _ (by simpa [E,lf] using h) _ rfl
  let encode (m : {c // eligible f label c} → Bool) (i : I) :=
    if e : E i then if m ⟨label i,e⟩ then back i else f i else f i
  let pick (m : {c // eligible f label c} → Bool) (c : C) : Prop := ∃ e,m ⟨c,e⟩=true
  have form m i : encode m i=if pick m (label i) then back i else f i := by
    dsimp [encode,pick]; by_cases e : E i
    · by_cases h : m ⟨label i,e⟩=true <;> simp [e,h,E] at *
    · simp [e,E] at *
  have good m : (∀ S,exits f S=exits (encode m) S) ∧
      (∀ S,exits (f ∘ f) S=exits (encode m ∘ encode m) S) := by
    apply (speeds f _).mpr; constructor
    · intro i diff; by_cases k : pick m (label i)
      · have e:=k.choose; rw [form,lf,ite_eq_left k,form,ite_eq_left k,left i e,right i e]
        exact ⟨rfl,rfl⟩
      · exact (diff (by rw [form,ite_eq_right k])).elim
    · intro i same; by_cases k : pick m (label i)
      · have e:=k.choose; rw [form,ite_eq_left k] at same
        have t:=right i e; rw [←same] at t; rw [form,lf,ite_eq_left k,left i e,t]
      · rw [form,lf,ite_eq_right k]
  let make (m : {c // eligible f label c} → Bool) := (⟨encode m,good m⟩ :
    {g : I → I // (∀ S,exits f S=exits g S) ∧ (∀ S,exits (f ∘ f) S=exits (g ∘ g) S)})
  have inj : Function.Injective make := by
    intro m n eq; funext c; obtain ⟨i,lab,away⟩:=c.property.2
    have ei : E i := by simpa [E,lab] using c.2
    have diff : back i≠f i := by intro h; exact away (h ▸ right i ei)
    have v:=congrFun (congrArg Subtype.val eq) i; change encode m i=encode n i at v
    simp only [encode,dite_eq_left ei] at v
    have name : (⟨label i,ei⟩ : {c // eligible f label c})=c := Subtype.ext lab
    rw [name] at v; cases h : m c <;> cases k : n c <;> simp_all
  have sur : Function.Surjective make := by
    rintro ⟨g,survey⟩; obtain ⟨inv,closed⟩:=(speeds f g).mp survey
    let mv:=fun i => f i≠g i
    have step i : mv i ↔ mv (f i) := by
      constructor
      · intro h; obtain ⟨a,_⟩:=inv i h; intro eq; have k:=closed (f i) eq; rw [eq,a] at k; exact h k
      · intro h e; exact h (closed i e)
    have eligibleAt i (h : mv i) : E i := by
      constructor
      · intro x cx; have hx:=((propagate f step ((classes x i).mp cx)).mpr h)
        refine ⟨g x,(inv x hx).2,?_⟩; intro j eq
        have hj:= (step j).mpr (eq ▸ hx); rw [←eq,(inv j hj).1]
      · exact ⟨i,rfl,(reverseEdge survey.1 h).2.2.1⟩
    let m := fun c : {c // eligible f label c} => decide (∃ i,label i=c.val ∧ mv i)
    refine ⟨m,Subtype.ext (funext (fun i => ?_))⟩; change encode m i=g i
    by_cases h : mv i
    · have e:=eligibleAt i h; have bit : m ⟨label i,e⟩=true := decide_eq_true ⟨i,rfl,h⟩
      simp only [encode,dite_eq_left e,bit,ite_true]; exact uniq i e (g i) (inv i h).2
    · have eq : f i=g i := not_ne_iff.mp h; rw [form]; apply ite_eq_right_iff.mpr
        (fun k => ?_) |>.trans eq
      obtain ⟨e,bit⟩:=k; obtain ⟨j,cj,move⟩:=of_decide_eq_true bit
      exact (h ((propagate f step ((classes j i).mp cj)).mp move)).elim
  rw [←Nat.card_congr (Equiv.ofBijective make ⟨inj,sur⟩),Nat.card_fun]; simp

end CutReversal
