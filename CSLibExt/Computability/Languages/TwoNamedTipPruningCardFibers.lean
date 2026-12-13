/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Two named one-tip pruning cards -/

@[expose] public section
namespace GraftPair

/-- **An ordered parse has named terminal leaves and binary forks.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary parses. The tagged tree type is local. Defined here. -/
inductive Tree where
  | tip (name : Nat) | fork (left right : Tree)
  deriving DecidableEq

/-- **A graft slot records a path followed by the new tip's side at that node.**
False chooses the left child; true chooses the right child.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered forks. Oriented graft slots are local. Defined here. -/
inductive Slot where
  | put (side : Bool) | down (side : Bool) (rest : Slot)
  deriving DecidableEq

/-- **A fork can place its designated child on either side.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse forks. This convention is local. Defined here. -/
def join (s : Bool) (a b : Tree) := if s then Tree.fork b a else Tree.fork a b
/-- **Select the left or right member of an ordered pair of children.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse forks. This convention is local. Defined here. -/
def kid (s : Bool) (a b : Tree) := if s then b else a

/-- **A slot is available if its descent stays within the supplied tree.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
parse subtrees. The slot convention is local. Defined here. -/
def fits : Tree → Slot → Prop
  | _,.put _ => True
  | .tip _,.down _ _ => False
  | .fork l r,.down s p => fits (kid s l r) p

/-- **Graft a new named tip above the node in an available slot.**
An unavailable descent leaves the encountered terminal in place.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary bracketings. The graft operation is local. Defined here. -/
def graft (m : Nat) (t : Tree) : Slot → Tree
  | .put s => join s (.tip m) t
  | .down s p => match t with
    | .tip k => .tip k
    | .fork l r => join s (graft m (kid s l r) p) (kid (!s) l r)

/-- **Suppress a named terminal and promote a surviving sibling.**
If there are repeated copies of the name, all are removed. The two-card result
uses two fresh names that appear only once each in the restored parse.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the binary parse model. The pruning operation is local. Defined here. -/
def prune (m : Nat) : Tree → Option Tree
  | .tip n => if m=n then none else some (.tip n)
  | .fork l r => match prune m l,prune m r with
    | some a,some b => some (.fork a b)
    | none,x | x,none => x

/-- **A name is fresh when no terminal of the core carries it.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse forks. This convention is local. Defined here. -/
def free (m : Nat) : Tree → Prop
  | .tip n => m≠n
  | .fork x y => free m x ∧ free m y

private theorem fixed m t (ok : free m t) : prune m t=some t := by
  induction t with
  | tip n => simp [prune,show m≠n from ok]
  | fork x y hx hy => simp [prune,hx ok.1,hy ok.2]

private def locate (m : Nat) : Tree → Option Slot
  | .tip _ => none
  | .fork x y => if x=.tip m then some (.put false) else if y=.tip m then some (.put true)
    else ((locate m x).map (.down false)).or ((locate m y).map (.down true))

private theorem clean m t (ok : free m t) : t≠.tip m ∧ locate m t=none := by
  induction t with
  | tip n => exact ⟨fun h => ok (Tree.tip.inj h).symm,rfl⟩
  | fork l r hl hr => obtain ⟨x,a⟩:=hl ok.1; obtain ⟨y,b⟩:=hr ok.2; simp [locate,x,y,a,b]

private theorem recoverSlot m t p (ok : free m t) (v : fits t p) :
    locate m (graft m t p)=some p ∧ graft m t p≠.tip m := by
  induction p generalizing t with
  | put d => cases d <;> simp [graft,join,locate,(clean m t ok).1]
  | down d p ih => cases t with
    | tip n => exact False.elim v
    | fork l r => cases d <;> simp only [fits,kid,Bool.false_eq_true,ite_false,ite_true] at v
                  · have h:=ih l ok.1 v; have c:=clean m r ok.2
                    simp [graft,kid,join,locate,h.1,h.2,c.1]
                  · have h:=ih r ok.2 v; have c:=clean m l ok.1
                    simp [graft,kid,join,locate,h.1,h.2,c.1,c.2]

private theorem preserve m n t p (d : m ≠ n) (ok : free m t) : free m (graft n t p) := by
  induction p generalizing t with
  | put s => cases s <;> simp [graft,join,free,d,ok]
  | down s p ih => cases t with
    | tip v => exact ok
    | fork l r => cases s <;> simp [graft,join,kid,free,ok.1,ok.2,ih]

private theorem undo m t p (ok : free m t) (v : fits t p) : prune m (graft m t p)=some t := by
  induction p generalizing t with
  | put d => cases d <;> simp [graft,join,prune,fixed m t ok]
  | down d p ih => cases t with
    | tip n => exact False.elim v
    | fork l r => cases d <;> simp_all [fits,graft,join,kid,prune,free,fixed]

private def project : Slot → Slot → Slot
  | _,.put d => .put d
  | .put s,.down d q => if s=d then .put s else q
  | .down s p,.down d q => .down d (if s=d then project p q else q)

private theorem projectCard (a b : Nat) (ne : a ≠ b) (t : Tree) (p q : Slot)
    (ok : free a t) (v : fits t p) (w : fits (graft a t p) q) :
    fits t (project p q) ∧ prune a (graft b (graft a t p) q)=some (graft b t (project p q)) := by
  induction p generalizing t q with
  | put s => cases q with
    | put d => cases s <;> cases d <;> simp [fits,graft,join,prune,project,ne,fixed a t ok]
    | down d q =>
      cases s <;> cases d <;> simp only [graft,join,kid,fits,Bool.false_eq_true,ite_false,
        ite_true] at w
      all_goals first
        | solve | simp [graft,join,kid,project,fits,prune,w,fixed a _ (preserve a b t q ne ok)]
        | cases q with
          | put u => cases u <;> simp [graft,join,kid,project,fits,prune,ne,fixed a t ok]
          | down _ _ => exact False.elim w
  | down s p ih => cases t with
    | tip v' => exact False.elim v
    | fork l r => cases q with
      | put d => have u:=undo a (.fork l r) (.down s p) ok v
                 generalize graft a (.fork l r) (.down s p)=T at u ⊢
                 cases d <;> simp [graft,join,project,fits,prune,ne,u]
      | down d q => cases s <;> cases d <;> dsimp only [fits,graft,kid,join] at v w
                    all_goals first
                      | have c:=ih l q ok.1 v w; simpa [project,kid,graft,join,fits,prune,c.2,
                          fixed a r ok.2] using c.1
                      | have c:=ih r q ok.2 v w; simpa [project,kid,graft,join,fits,prune,c.2,
                          fixed a l ok.1] using c.1
                      | simp_all [project,kid,graft,join,fits,prune,undo,preserve,fixed,ok.1,ok.2]

/-- **Enumerate second grafts lifting a prescribed pair of one-tip cards.**
The first slot belongs to the first card, the second to the second card, both
relative to the same core. The output slots live in the already enlarged first
card, not in the core.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered parses. The two-card lifting list is local. Defined here. -/
def lifts : Slot → Slot → List Slot
  | .put s,.put t => [.put t,.down (!s) (.put t)] ++
      (if s=t then [.down s (.put false),.down s (.put true)] else [])
  | .put s,b@(.down _ _) => [.down (!s) b]
  | .down _ _,.put t => [.put t]
  | .down s p,.down t q => if s=t then (lifts p q).map (.down t) else [.down t q]

/-- **The graft path ends at the node just below the inserted fork.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse forks. This convention is local. Defined here. -/
def path : Slot → List Bool
  | .put _ => []
  | .down s p => s::path p

/-- **The final side records the position of the newly attached tip.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse forks. This convention is local. Defined here. -/
def side : Slot → Bool
  | .put s => s
  | .down _ p => side p

private theorem count p q : (lifts p q).Nodup ∧ (lifts p q).length=
    (if path p=path q then if side p=side q then 4 else 2 else 1) := by
  induction p generalizing q with
  | put s => cases q with
    | put t => cases s <;> cases t <;> decide
    | down t q => simp [lifts,path]
  | down s p ih => cases q with
    | put t => simp [lifts,path]
    | down t q => by_cases e : s=t
                  · subst t; have h:=ih q
                    have inj : Function.Injective (Slot.down s) := fun _ _ e => (Slot.down.inj e).2
                    exact ⟨by simpa [lifts] using h.1.map inj,by simp [lifts,path,side,h.2]; rfl⟩
                  · simp [lifts,path,e]

private theorem liftTest t p b (v : fits t p) (w : fits t b) (m : Nat) q :
    q ∈ lifts p b ↔ fits (graft m t p) q ∧ project p q=b := by
  induction p generalizing t b q with
  | put s =>
    cases b with
    | put u => cases q with
      | put v => cases s <;> cases u <;> cases v <;> simp [fits,lifts,project]
      | down v q => cases q with
        | put d => cases s <;> cases u <;> cases v <;> cases d <;>
                     simp [fits,lifts,graft,join,project]
        | down d q => cases v <;> cases s <;> cases u <;> simp [fits,lifts,graft,join,kid,project]
    | down u b => cases q with
      | put v => cases s <;> simp [fits,lifts,project]
      | down v q => cases s <;> cases v <;> simp_all [fits,lifts,graft,join,kid,project] <;> aesop
  | down s p ih => cases t with
    | tip n => exact False.elim v
    | fork l r => cases b <;> cases q <;> cases s <;>
                  simp_all [fits,lifts,graft,join,kid,project] <;> grind

/-- **Two single-tip pruning cards have one, two, or four distinct joint lifts.**
With the fresh tips removed, both cards have the specified common core. If their
graft edges differ, the second insertion is unique. On the same edge there are
four lifts for the same handedness and two for opposite handedness. Distinct
listed slots produce distinct actual parses, and pruning both ways gives the
specified cards. The two new tips have no preassigned relative order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered full binary parses. The named pruning ambiguity is local. Proved here. -/
theorem cards (t : Tree) (a b : Nat) (ne : a ≠ b) (cleanA : free a t)
    (cleanB : free b t) (p q : Slot) (vp : fits t p) (vq : fits t q)
    :
    let first := graft a t p
    let second := graft b t q
    let L := lifts p q
    L.Nodup ∧ L.length = (if path p=path q then if side p=side q then 4 else 2 else 1) ∧
      (∀ u, u ∈ L ↔ fits first u ∧ prune a (graft b first u)=some second) ∧
      (∀ u ∈ L, prune b (graft b first u)=some first) ∧
      ∀ u ∈ L, ∀ v ∈ L, graft b first u=graft b first v → u=v := by
  intro first second L
  have okB : free b first := preserve b a t p ne.symm cleanB
  have unique (T : Tree) (u v : Slot) (fr : free b T) (uf : fits T u) (vf : fits T v)
      (eq : graft b T u=graft b T v) : u=v := by
    have h:=congrArg (locate b) eq
    rw [(recoverSlot b T u fr uf).1,(recoverSlot b T v fr vf).1] at h; exact Option.some.inj h
  have test u := liftTest t p q vp vq a u
  refine ⟨(count p q).1,(count p q).2,?_,?_,?_⟩
  · intro u; constructor
    · intro m; obtain ⟨f,e⟩:=(test u).1 m
      exact ⟨f,by simpa only [e] using (projectCard a b ne t p u cleanA vp f).2⟩
    · rintro ⟨f,e⟩; have g:=projectCard a b ne t p u cleanA vp f
      exact (test u).2 ⟨f,unique t _ q cleanB g.1 vq (Option.some.inj (g.2.symm.trans e))⟩
  · intro u m; exact undo b first u okB ((test u).1 m).1
  · intro u m v n eq; exact unique first u v okB ((test u).1 m).1 ((test v).1 n).1 eq

/-- **The multiplicity of a leaf name in a full parse.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies terminal occurrences. The named count is local. Defined here. -/
def copies (m : Nat) : Tree → Nat
  | .tip n => if m=n then 1 else 0
  | .fork l r => copies m l+copies m r

private theorem absent m t : copies m t=0 ↔ free m t := by
  induction t with
  | tip n => simp [copies,free]
  | fork l r hl hr => simp [copies,free,hl,hr]

private theorem inverseOne m Z (one : copies m Z = 1) : Z=.tip m ∨
    ∃ t p,prune m Z=some t ∧ fits t p ∧ Z=graft m t p := by
  induction Z with
  | tip n => left; dsimp [copies] at one; split_ifs at one; grind
  | fork l r hl hr =>
    dsimp only [copies] at one; right
    rcases (show copies m l=1 ∧ copies m r=0 ∨ copies m r=1 ∧ copies m l=0 by omega) with h|h
    · have fix:=fixed m r ((absent m r).1 h.2); rcases hl h.1 with e|⟨t,p,cut,ok,eq⟩
      · subst l; exact ⟨r,.put false,by simp [prune,fix],trivial,rfl⟩
      · exact ⟨.fork t r,.down false p,by simp [prune,cut,fix],ok,by simp [graft,kid,join,eq]⟩
    · have fix:=fixed m l ((absent m l).1 h.2); rcases hr h.1 with e|⟨t,p,cut,ok,eq⟩
      · subst r; exact ⟨l,.put true,by simp [prune,fix],trivial,rfl⟩
      · exact ⟨.fork l t,.down true p,by simp [prune,cut,fix],ok,by simp [graft,kid,join,eq]⟩

/-- **Every jointly prunable parent with one copy of the second tip is enumerated.**
The input here is an arbitrary parent, not a prespecified insertion script.
Deleting the second fresh name must give the first card. Among such parents,
deleting the first name gives the second card exactly for the listed grafts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse structure. The completeness statement is local. Proved here. -/
theorem parents (t Z : Tree) (a b : Nat) (ne : a ≠ b) (fa : free a t) (fb : free b t)
    (p q : Slot) (vp : fits t p) (vq : fits t q) (one : copies b Z = 1)
    (first : prune b Z = some (graft a t p)) :
    prune a Z = some (graft b t q) ↔ ∃ u ∈ lifts p q, Z = graft b (graft a t p) u := by
  have h:=(cards t a b ne fa fb p q vp vq).2.2.1
  constructor
  · intro second; rcases inverseOne b Z one with e|⟨v,u,cut,f,eq⟩
    · subst Z; simp [prune] at first
    · obtain rfl:=Option.some.inj (first.symm.trans cut)
      exact ⟨u,(h u).2 ⟨f,eq ▸ second⟩,eq⟩
  · rintro ⟨u,um,rfl⟩; exact ((h u).1 um).2

end GraftPair
