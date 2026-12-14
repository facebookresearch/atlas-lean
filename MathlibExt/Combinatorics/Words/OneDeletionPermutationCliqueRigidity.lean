/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Pairwise deletion agreement for a family of permutation words -/

@[expose] public section
namespace DeletionClique
open Finset
variable {I : Type*}

/-- **A permutation word is recorded by its strict comparison on each ordered pair of names.**
On the common finite roster no name precedes itself; on two different names exactly one
orientation holds. Comparisons are transitive. This representation does not add occurrence
tags or allow a name to repeat.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The comparison representation is local. Defined here. -/
def word (r : I → I → Bool) := (∀ i, r i i = false) ∧
  (∀ i j, i ≠ j → r j i= !(r i j)) ∧ ∀ i j k, r i j = true → r j k = true → r i k = true

/-- **Erasing a name discards precisely the comparisons incident with it.**
Two words on the same roster have the same residual order when both endpoints of every
retained comparison are different from the erased name and every such comparison agrees.
Erasing a name does not renumber or relabel any of the other names.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deletion of positions. The residual-order test is local. Defined here. -/
def erase (i : I) (p q : I → I → Bool) := ∀ a b, a ≠ i → b ≠ i → p a b = q a b

private abbrev varies (F : Finset (I → I → Bool)) (x y : I) := ∃ p ∈ F, ∃ q ∈ F, p x y ≠ q x y

private theorem meet (F : Finset (I → I → Bool)) (near : ∀ p ∈ F, ∀ q ∈ F, ∃ i, erase i p q)
    {a b c d : I} (ab : varies F a b) (cd : varies F c d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra! dis
  have lock {p q} (pF : p ∈ F) (qF : q ∈ F) (e : p a b ≠ q a b) : p c d = q c d := by
    obtain ⟨i,ok⟩:=near _ pF _ qF
    have atAB : i = a ∨ i = b := by by_contra! h; exact e (ok _ _ (Ne.symm h.1) (Ne.symm h.2))
    rcases atAB with rfl|rfl <;> apply ok <;> grind
  obtain ⟨p,hp,q,hq,n⟩:=ab
  have flat (r) (hr : r ∈ F) : r c d = p c d := by
    by_cases e : r a b = p a b
    · exact (lock hr hq (fun eq => n (e.symm.trans eq))).trans (lock hp hq n).symm
    · exact lock hr hp e
  obtain ⟨u,hu,v,hv,k⟩:=cd; exact k ((flat _ hu).trans (flat _ hv).symm)

private def code (r : I → I → Bool) (a b c : I) := (r a b,r b c,r c a)
private def small : Finset (Bool × Bool × Bool) :=
  {(true,false,false),(false,true,false),(false,false,true)}
private def large : Finset (Bool × Bool × Bool) :=
  {(true,true,false),(false,true,true),(true,false,true)}

set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- Exhaust all 256 subsets of the eight possible three-bit comparison codes.
private theorem six : ∀ C : Finset (Bool × Bool × Bool),
    (∀ t ∈ C, t ∈ small ∨ t ∈ large) →
    (∀ t ∈ C, (!t.1,!t.2.1,!t.2.2) ∉ C) →
    (∃ x ∈ C, ∃ y ∈ C, x.1 ≠ y.1) → (∃ x ∈ C, ∃ y ∈ C, x.2.1 ≠ y.2.1) →
    (∃ x ∈ C, ∃ y ∈ C, x.2.2 ≠ y.2.2) → C = small ∨ C = large := by decide +kernel

/-- **Without a common erasure the family is exactly one cyclic triple.**
A nonempty finite roster supports a finite family of strict permutation words. Each pair
agrees after erasing some one name, possibly a different name for every pair. If no single
name works throughout, there are three distinct exceptional names. All comparisons with an
outside endpoint are constant. On the three cyclically listed pairs the word codes are exactly
the three patterns having one true bit or exactly the three having two true bits. The family
has exactly three words. Each outside name is on the same side of all three exceptional names
in every word, so the exceptional triple is consecutive in its common surrounding context.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named subsequences. The three-word obstruction is local. Proved here. -/
theorem exception [Nonempty I] (F : Finset (I → I → Bool)) (words : ∀ p ∈ F, word p)
    (near : ∀ p ∈ F, ∀ q ∈ F, ∃ i, erase i p q) (no : ¬∃ i, ∀ p ∈ F, ∀ q ∈ F, erase i p q) :
    ∃ a b c : I, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ F.card = 3 ∧
      (∀ x, x ≠ a → x ≠ b → x ≠ c → ∀ p ∈ F, ∀ q ∈ F, ∀ y, p x y = q x y) ∧
      (∀ x, x ≠ a → x ≠ b → x ≠ c → ∀ p ∈ F, p x a = p x b ∧ p x b = p x c) ∧
      ((∀ p ∈ F, (p a b).toNat + (p b c).toNat + (p c a).toNat = 1) ∨
       (∀ p ∈ F, (p a b).toNat + (p b c).toNat + (p c a).toNat = 2)) := by
  classical
  have avoids (i : I) : ∃ x y, x ≠ i ∧ y ≠ i ∧ varies F x y := by
    by_contra! none; apply no; refine ⟨i,fun p hp q hq x y xi yi => ?_⟩
    exact none x y xi yi p hp q hq
  have diff {a b} (h : varies F a b) : a ≠ b := by
    rintro rfl; obtain ⟨p,hp,q,hq,ne⟩:=h
    exact ne (((words _ hp).1 _).trans ((words _ hq).1 _).symm)
  have flip {a b} (h : varies F a b) : varies F b a := by
    obtain ⟨p,hp,q,hq,ne⟩:=h; have ab:=diff ⟨p,hp,q,hq,ne⟩
    refine ⟨p,hp,q,hq,?_⟩; rw [(words _ hp).2.1 a b ab,(words _ hq).2.1 a b ab]; simpa using ne
  obtain ⟨a,b,_,_,ab⟩:=avoids (Classical.choice (inferInstance : Nonempty I))
  obtain ⟨u,v,ua,va,uv⟩:=avoids a
  have more : ∃ c, c ≠ a ∧ c ≠ b ∧ varies F b c := by
    rcases meet F near ab uv with h|h|h|h
    · exact (ua h.symm).elim
    · exact (va h.symm).elim
    · subst u; exact ⟨v,va,(diff uv).symm,uv⟩
    · subst v; exact ⟨u,ua,diff uv,flip uv⟩
  obtain ⟨c,ca,cb,bc⟩:=more; obtain ⟨u,v,ub,vb,uv⟩:=avoids b
  have ac : varies F a c := by
    have h:=meet F near ab uv; have t:=meet F near bc uv
    have rev:=flip uv; grind
  have outside x (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) p (hp : p ∈ F) q (hq : q ∈ F) y :
      p x y = q x y := by
    by_contra ne; have e : varies F x y := ⟨p,hp,q,hq,ne⟩
    have h:=meet F near e ab; have t:=meet F near e bc; have g:=meet F near e ac
    have na:=diff ab; clear * - h t g xa xb xc na cb ca; grind
  have noSplit {x i j : I} (out : ∀ p ∈ F, ∀ q ∈ F, ∀ y, p x y = q x y)
      (xi : x ≠ i) (xj : x ≠ j) (v : varies F i j) p (hp : p ∈ F) : p x i = p x j := by
    obtain ⟨u,hu,w,hw,ne⟩:=v; by_contra split
    have fixed (q) (hq : q ∈ F) : q i j= !(p x i) := by
      have ti:=out _ hq _ hp i; have tj:=out _ hq _ hp j
      have si:=(words _ hq).2.1 x i xi; have sj:=(words _ hq).2.1 x j xj
      have ij:=diff (show varies F i j from ⟨u,hu,w,hw,ne⟩)
      have rev:=(words _ hq).2.1 i j ij; have tr:=(words _ hq).2.2
      have forward:=tr i x j; have backward:=tr j x i
      clear * - ti tj si sj rev forward backward split
      cases b:p x i <;> cases d:p x j <;> cases z:q i j <;> simp_all
    exact ne ((fixed u hu).trans (fixed w hw).symm)
  let enc:=fun p => code p a b c
  let C:=F.image enc
  have each {p} (hp : p ∈ F) : enc p ∈ C := mem_image_of_mem _ hp
  have proper t (h : t ∈ C) : t ∈ small ∨ t ∈ large := by
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h
    have i:=(words _ hp).2.1 a b (diff ab); have j:=(words _ hp).2.1 b c cb.symm
    have k:=(words _ hp).2.1 c a ca; have tr:=(words _ hp).2.2
    have f:=tr a b c; have g:=tr c b a
    dsimp only [enc,code]; clear * - i j k f g
    cases x:p a b <;> cases y:p b c <;> cases z:p c a <;>
      simp_all [small,large]
  have anti t (h : t ∈ C) : (!t.1,!t.2.1,!t.2.2) ∉ C := by
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h; rintro rival; obtain ⟨q,hq,eq⟩:=mem_image.mp rival
    obtain ⟨del,ok⟩:=near p hp q hq
    have t : q a b= !(p a b) := congrArg Prod.fst eq
    have j : q b c= !(p b c) := congrArg (fun t => t.2.1) eq
    have k : q c a= !(p c a) := congrArg (fun t => t.2.2) eq
    have ne:=diff ab; dsimp only [erase] at ok
    have x:=ok a b; have y:=ok b c; have z:=ok c a
    clear * - x y z t j k ca cb ne
    by_cases a = del <;> by_cases b = del <;> by_cases c = del <;> grind
  have bits:=six C proper anti
    (by obtain ⟨p,hp,q,hq,h⟩:=ab; exact ⟨_,each hp,_,each hq,h⟩)
    (by obtain ⟨p,hp,q,hq,h⟩:=bc; exact ⟨_,each hp,_,each hq,h⟩)
    (by obtain ⟨p,hp,q,hq,h⟩:=flip ac; exact ⟨_,each hp,_,each hq,h⟩)
  have inj : Set.InjOn enc ↑F := by
    intro p hp q hq eq
    have v1 : p a b = q a b := congrArg Prod.fst eq
    have v2 : p b c = q b c := congrArg (fun t => t.2.1) eq
    have v3 : p c a = q c a := congrArg (fun t => t.2.2) eq
    funext i j; by_cases i = j; · subst j; rw [(words _ hp).1,(words _ hq).1]
    have rev:= (words _ hp).2.1; have rev':=(words _ hq).2.1
    have left := outside i; have right := outside j
    by_cases ri : i = a ∨ i = b ∨ i = c
    · by_cases rj : j = a ∨ j = b ∨ j = c
      · have ba : p b a = q b a := by rw [rev a b (diff ab),rev' a b (diff ab),v1]
        have cb' : p c b = q c b := by rw [rev b c cb.symm,rev' b c cb.symm,v2]
        have ac' : p a c = q a c := by rw [rev c a ca,rev' c a ca,v3]
        rcases ri with rfl|rfl|rfl <;> rcases rj with rfl|rfl|rfl <;>
          first | assumption | contradiction
      · have o:=right (fun h => rj (Or.inl h)) (fun h => rj (Or.inr (Or.inl h)))
            (fun h => rj (Or.inr (Or.inr h))) p hp q hq i
        have ne : j ≠ i := Ne.symm (by assumption)
        rw [rev j i ne,rev' j i ne,o]
    · exact left (fun h => ri (Or.inl h)) (fun h => ri (Or.inr (Or.inl h)))
        (fun h => ri (Or.inr (Or.inr h))) p hp q hq j
  have count : C.card = 3 := by rcases bits with h|h <;> rw [h] <;> decide
  refine ⟨a,b,c,diff ab,cb.symm,ca.symm,(card_image_of_injOn inj).symm.trans count,outside,?_,?_⟩
  · intro x xa xb xc p hp; have out:=outside x xa xb xc
    exact ⟨noSplit out xa xb ab p hp,noSplit out xb xc bc p hp⟩
  · rcases bits with h|h
    · left; intro p hp; have m:=each hp; rw [h] at m; dsimp [small,enc,code] at m; grind
    · right; intro p hp; have m:=each hp; rw [h] at m; dsimp [large,enc,code] at m; grind

/-- **Four distinct pairwise one-deletion neighbors must have a single common deleted name.**
A finite family contains at least four distinct permutation words on one finite nonempty
roster. For each pair of words some one-name deletion makes them agree. Then one name can be
deleted from every word to produce the same residual order; the deletion does not depend on
the pair. No common deletion witness is assumed at the outset.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies subsequences. The four-word rigidity threshold is local. Proved here. -/
theorem four [Nonempty I] (F : Finset (I → I → Bool)) (many : 4 ≤ F.card)
    (valid : ∀ p ∈ F, word p) (pairs : ∀ p ∈ F, ∀ q ∈ F, ∃ i, erase i p q) :
    ∃ i, ∀ p ∈ F, ∀ q ∈ F, erase i p q := by
  by_contra no; obtain ⟨_,_,_,_,_,_,eq,_⟩:=exception F valid pairs no; omega

end DeletionClique
