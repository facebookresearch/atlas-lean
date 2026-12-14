/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Local repair of ambiguous source schedules for two-stream shuffles -/

@[expose] public section
namespace ShuffleRetiming
open Finset

/-- **A matching schedule records the number of first-stream letters used at each clock.**
The output has the specified finite length and the first stream contributes the specified
total. Starting at zero, a cursor either advances by one and emits the next first-stream
letter, or stays put and emits the next second-stream letter. All letters must match the
fixed output. Values of the input functions outside these consumed prefixes are irrelevant.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word indexing. The cursor experiment is local. Defined here. -/
def legal {A : Type*} (x y z : ℕ → A) (n m : ℕ) (p : Fin (n + 1) → ℕ) :=
  p 0 = 0 ∧ p (Fin.last n) = m ∧ ∀ t : Fin n,
    (p t.succ = p t.castSucc + 1 ∧ z t = x (p t.castSucc)) ∨
      (p t.succ = p t.castSucc ∧ z t = y (t.val - p t.castSucc))

/-- **A local retiming agrees everywhere outside one allowed open window of cursor clocks.**
The two schedules have one common output length. The replacement may change the source
choices between the two boundary clocks, but it must have the same cursor at both boundaries
and outside them. The distance between those boundaries cannot exceed the specified budget.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite prefixes. The window rule is local. Defined here. -/
def window {n : ℕ} (B : ℕ) (p q : Fin (n + 1) → ℕ) := ∃ a b : ℕ,
  a ≤ b ∧ b ≤ n ∧ b - a ≤ B ∧ ∀ t : Fin (n + 1), t.val ≤ a ∨ b ≤ t.val → p t = q t

/-- **A repair chain consists only of transitions satisfying the supplied relation.**
The empty chain is allowed. Each subsequent step connects the exact intermediate schedule
to the next one. The relation will require both witnesses to be feasible and their edits to
fit the window; a monotone cover chain also requires that no feasible witness lie between.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words. The retiming path relation is local. Defined here. -/
inductive Chain {S : Type*} (R : S → S → Prop) : S → S → Prop
  | nil (x) : Chain R x x
  | cons {x y z} (edge : R x y) (rest : Chain R y z) : Chain R x z

private theorem join {S : Type*} {R : S → S → Prop} {x y z} (p : Chain R x y) (q : Chain R y z) :
    Chain R x z := by induction p with | nil => exact q | cons e _ ih => exact .cons e (ih q)
private theorem rev {S : Type*} {R : S → S → Prop} (sym : ∀ {i j}, R i j → R j i) {x y}
    (p : Chain R x y) : Chain R y x := by
  induction p with | nil => exact .nil _ | cons e _ ih => exact join ih (.cons (sym e) (.nil _))
private theorem lift {S : Type*} {R T : S → S → Prop} (sub : ∀ {x y}, R x y → T x y)
    {x y} (p : Chain R x y) : Chain T x y := by
  induction p with | nil => exact .nil _ | cons e _ ih => exact .cons (sub e) ih
private theorem flip {n B : ℕ} {p q : Fin (n + 1) → ℕ} (h : window B p q) : window B q p := by
  obtain ⟨a,b,ab,bn,d,eq⟩ := h; exact ⟨a,b,ab,bn,d,fun i v => (eq i v).symm⟩
private theorem lattice {A : Type*} (x y z : ℕ → A) {n m : ℕ} {p q : Fin (n + 1) → ℕ}
    (a : legal x y z n m p) (b : legal x y z n m q) :
    legal x y z n m (fun i => min (p i) (q i)) ∧ legal x y z n m (fun i => max (p i) (q i)) := by
  obtain ⟨p0,pn,pr⟩ := a; obtain ⟨q0,qn,qr⟩ := b
  constructor <;> refine ⟨by simp [p0,q0],by simp [pn,qn],?_⟩ <;> intro i <;>
    rcases pr i with ⟨l,e⟩|⟨l,e⟩ <;> rcases qr i with ⟨r,f⟩|⟨r,f⟩ <;>
    rcases lt_trichotomy (p i.castSucc) (q i.castSucc) with h|h|h <;> grind

private theorem witness {n B : ℕ} {F : (Fin (n + 1) → ℕ) → Prop} {p q : Fin (n + 1) → ℕ}
    (h : Chain (fun u v => F u ∧ F v ∧ window B u v) p q) (i : Fin (n + 1)) (c : ℕ)
    (lo : p i < c) (hi : c ≤ q i) : ∃ u v, F u ∧ F v ∧ window B u v ∧ u i < c ∧ c ≤ v i := by
  induction h with
  | nil => omega
  | @cons a b d e _ ih =>
    by_cases b i < c
    · exact ih (by assumption) hi
    · exact ⟨a,b,e.1,e.2.1,e.2.2,lo,by omega⟩

private theorem rise {n : ℕ} (p q : Fin (n + 1) → ℕ) (le : p ≤ q) (ne : p ≠ q) :
    (∑ i,p i) < ∑ i,q i := by
  obtain ⟨i,sep⟩ : ∃ i,p i < q i := by
    by_contra! h; exact ne (funext (fun i => le_antisymm (le i) (h i)))
  exact sum_lt_sum (fun i _ => le i) ⟨i,mem_univ i,sep⟩

private theorem climb {n : ℕ} (F : (Fin (n + 1) → ℕ) → Prop) (B : ℕ)
    (lat : ∀ {u v}, F u → F v → F (fun i => min (u i) (v i)) ∧ F (fun i => max (u i) (v i)))
    (p q : Fin (n + 1) → ℕ) (hp : F p) (hq : F q) (le : p ≤ q)
    (test : ∀ i c, p i < c → c ≤ q i → ∃ u v, F u ∧ F v ∧ window B u v ∧ u i < c ∧ c ≤ v i) :
    Chain (fun u v => (F u ∧ F v ∧ window B u v) ∧ u≤v ∧ u≠v ∧
      ∀ r,F r → u≤r → r≤v → r=u ∨ r=v) p q := by
  classical
  let area:=fun p : Fin (n+1) → ℕ => ∑ i,p i
  generalize delta : area q-area p=d
  induction d using Nat.strong_induction_on generalizing p q with
  | ind d ih =>
    by_cases eq : p=q; · subst q; exact .nil _
    by_cases interior : ∃ r,F r ∧ p≤r ∧ r≤q ∧ p≠r ∧ r≠q
    · obtain ⟨r,hr,pr,rq,ne,ne'⟩:=interior
      have a:=rise _ _ pr ne; have b:=rise _ _ rq ne'; change area p<area r at a
      change area r<area q at b
      exact join (ih (area r-area p) (by omega) p r hp hr pr
        (fun i c l h => test i c l (h.trans (rq i))) rfl)
        (ih (area q-area r) (by
          omega) r q hr hq rq (fun i c l h => test i c ((pr i).trans_lt l) h) rfl)
    · have cover r (hr : F r) (a : p≤r) (b : r≤q) : r=p ∨ r=q := by
        by_contra! bad; exact interior ⟨r,hr,a,b,Ne.symm bad.1,bad.2⟩
      obtain ⟨i,gap⟩ : ∃ i,p i<q i := by
        by_contra! h; exact eq (funext (fun i => le_antisymm (le i) (h i)))
      obtain ⟨u,v,hu,hv,w,lo,hi⟩:=test i (q i) gap le_rfl
      let clip:=fun (r : Fin (n+1) → ℕ) j => max (p j) (min (q j) (r j))
      have shape r (valid : F r) : clip r=p ∨ clip r=q := cover _ (lat hp (lat hq valid).1).2
        (fun j => le_max_left ..) (fun j => max_le (le j) (min_le_left ..))
      have l : clip u=p := (shape _ hu).resolve_right (fun e => by
        have h:=congrFun e i; dsimp [clip] at h; omega)
      have h : clip v=q := (shape _ hv).resolve_left (fun e => by
        have h:=congrFun e i; dsimp [clip] at h; omega)
      obtain ⟨s,t,st,tn,size,same⟩:=w
      have win : window B p q := ⟨s,t,st,tn,size,fun j k => by
        rw [←l,←h]; change max _ (min _ (u j))=max _ (min _ (v j)); rw [same j k]⟩
      exact .cons ⟨⟨hp,hq,win⟩,le,eq,cover⟩ (.nil _)

/-- **Local threshold crossings characterize bounded retiming.**
Fix both input streams, an output of finite length, its first-stream total, and two matching
schedules. A chain of feasible edits of the given maximum width exists exactly when every
clock and integer threshold on opposite sides of the two cursors admits some two feasible
schedules straddling it in one edit of that width. Those local witnesses may be chosen
independently for each threshold. For ordered endpoints the same criterion is attained by
an increasing chain of covers: between the endpoints of any one of its moves there is no
other feasible cursor vector. Detours outside the ordered interval cannot reduce the budget.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The bounded retiming criterion is local. Proved here. -/
theorem islands {A : Type*} (x y z : ℕ → A) (n m B : ℕ) (p q : Fin (n + 1) → ℕ)
    (hp : legal x y z n m p) (hq : legal x y z n m q) :
    let F := legal x y z n m; let E := fun u v => F u ∧ F v ∧ window B u v
    let T := ∀ i c, min (p i) (q i)<c → c≤max (p i) (q i) →
      ∃ u v, E u v ∧ u i<c ∧ c≤v i
    (Chain E p q ↔ T) ∧ (p≤q → T → Chain (fun u v => E u v ∧ u≤v ∧ u≠v ∧
      ∀ r,F r → u≤r → r≤v → r=u ∨ r=v) p q) := by
  classical
  intro F E T
  have lat {u v} (hu : F u) (hv : F v) := lattice x y z hu hv
  have sym {u v} (e : E u v) : E v u := ⟨e.2.1,e.1,flip e.2.2⟩
  have unpack {i c} (arg : ∃ u v,E u v ∧ u i<c ∧ c≤v i) :
      ∃ u v,F u ∧ F v ∧ window B u v ∧ u i<c ∧ c≤v i := by
    obtain ⟨u,v,e,l,h⟩:=arg; exact ⟨u,v,e.1,e.2.1,e.2.2,l,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro path i c lo hi
    have e : p i<c ∧ c≤q i ∨ q i<c ∧ c≤p i := by omega
    have pack (a : ∃ u v,F u ∧ F v ∧ window B u v ∧ u i<c ∧ c≤v i) :
        ∃ u v,E u v ∧ u i<c ∧ c≤v i := by
      obtain ⟨u,v,hu,hv,ed,l,h⟩:=a; exact ⟨u,v,⟨hu,hv,ed⟩,l,h⟩
    rcases e with ⟨l,h⟩|⟨l,h⟩
    · exact pack (witness path i c l h)
    · exact pack (witness (rev sym path) i c l h)
  · intro test; let lo := fun j => min (p j) (q j); have ok : F lo := (lat hp hq).1
    have toP := climb F B lat lo p ok hp (fun j => min_le_left ..)
      (fun i c l h => unpack (test i c l (h.trans (le_max_left ..))))
    have toQ := climb F B lat lo q ok hq (fun j => min_le_right ..)
      (fun i c l h => unpack (test i c l (h.trans (le_max_right ..))))
    exact join (rev sym (lift (fun e => e.1) toP)) (lift (fun e => e.1) toQ)
  · intro le test; exact climb F B lat p q hp hq le (fun i c l h =>
      unpack (test i c ((min_le_left ..).trans_lt l) (h.trans (le_max_right ..))))

end ShuffleRetiming
