/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Endpoint readouts of marked occurrences during adjacent swaps

Repeated symbols can be tagged by stable rank, so that the orders in this file are orders of
occurrence tags.

Two remarks that no declaration of this file proves:
- on a script all of whose steps are `direct q` steps, each marked first answer changes at most
  once, with no transient answer;
- if equal letters keep their order between the endpoints, no shortest script exchanges two
  equal letters, since each step of a shortest script should remove an inversion of the
  endpoints.
-/

@[expose] public section
namespace ProjectedEnds
open Finset
variable {I : Type*} {n : ℕ}

/-- **One physical edit exchanges two neighboring occurrences.**
A word order is a bijection of its named occurrences onto the positions of the word. The
first designated tag is immediately before the second; the new order interchanges their
positions and keeps every other tag fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed strings. The occurrence swap convention is local. Defined here. -/
def Step [DecidableEq I] (u v : I ≃ Fin n) := ∃ x y, (u x).val+1=(u y).val ∧
  v=(Equiv.swap x y).trans u

/-- **A script is a chain of a given number of steps of a relation.**
For a relation `R` on a type `A`, `Script R a c k` says that `c` is reached from `a` by exactly
`k` `R`-steps, each starting where the previous one ended; with zero steps, `c = a`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word transformations. The counted script is local. Defined here. -/
inductive Script {A : Type*} (R : A → A → Prop) : A → A → ℕ → Prop
  | stop (a) : Script R a a 0
  | more {a b c k} (edge : R a b) (tail : Script R b c k) : Script R a c (k+1)

/-- **A marked readout is the earliest occurrence of a chosen nonempty set.**
For an order on the rank-tagged positions, the reported tag belongs to the marked set and
no other marked tag is earlier. The empty set has no answer. Reversing all positions gives
the analogous last readout.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The marked first readout is local. Defined here. -/
def winner (p : I ≃ Fin n) (S : Finset I) (a : I) := a∈S ∧ ∀ i∈S,p a ≤ p i

/-- **A change in a projected first answer must go directly to the final first answer.**
For each choice of marked occurrence tags, compare its first answers before and after the
tick. A changed answer must already be first in that set in the prescribed target word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite word order. The direct-readout test is local. Defined here. -/
def direct (q u v : I ≃ Fin n) := ∀ S a b,winner u S a → winner v S b → a=b ∨ winner q S b

/-- **The disagreement ledger lists the occurrence pairs still reversed relative to the target.**
For two orders on a finite set of named occurrences, orient each disagreeing pair by its
order in the target. A pair in agreement is absent. The size counts individual crossings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word order. The orientation ledger is local. Defined here. -/
def debt [Fintype I] (u q : I ≃ Fin n) :=
  univ.filter (fun p : I × I => q p.1 < q p.2 ∧ u p.2 < u p.1)
private theorem inside [Fintype I] (u q : I ≃ Fin n) (a b : I) :
    (a,b)∈debt u q ↔ q a < q b ∧ u b < u a := by simp [debt]
private theorem changePair [DecidableEq I] (u : I ≃ Fin n) (x y : I)
    (adj : (u x).val + 1 = (u y).val)
    (a b : I) : let v:=(Equiv.swap x y).trans u
    v a < v b ↔ (a=y ∧ b=x) ∨ (u a < u b ∧ ¬(a=x ∧ b=y)) := by
  intro v; have ne : x≠y := by rintro rfl; omega
  change (u (Equiv.swap x y a)).val < (u (Equiv.swap x y b)).val ↔
    (a=y ∧ b=x) ∨ ((u a).val < (u b).val ∧ ¬(a=x ∧ b=y))
  have inj := fun i j (eq : (u i).val=(u j).val) => u.injective (Fin.ext eq)
  simp only [Equiv.swap_apply_def]; split_ifs <;> grind
private theorem readStep [DecidableEq I] (u : I ≃ Fin n) (x y : I) (adj : (u x).val + 1 = (u y).val)
    (S : Finset I) (a b : I) (old : winner u S a) (new : winner ((Equiv.swap x y).trans u) S b)
    (ne : a ≠ b) : a = x ∧ b = y := by
  let v:=(Equiv.swap x y).trans u
  have ab : u a < u b := lt_of_le_of_ne (old.2 _ new.1) (u.injective.ne ne)
  have ba : v b < v a := lt_of_le_of_ne (new.2 _ old.1) (v.injective.ne ne.symm)
  obtain h|h:=(changePair u x y adj b a).mp ba
  · exact ⟨h.2,h.1⟩
  · exact False.elim (ab.not_gt h.1)
private theorem update [Fintype I] [DecidableEq I] (u q : I ≃ Fin n) (x y : I)
    (adj : (u x).val + 1 = (u y).val) : let v:=(Equiv.swap x y).trans u
    if q y < q x then debt v q=(debt u q).erase (y,x) else debt v q=insert (x,y) (debt u q) := by
  intro v; have ux : u x < u y := by change (u x).val < (u y).val; omega
  have sw a b : v a < v b ↔ (a=y ∧ b=x) ∨ (u a < u b ∧ ¬(a=x ∧ b=y)) := changePair u x y adj a b
  split_ifs with h
  · ext ⟨a,b⟩; rw [mem_erase,inside,inside,sw]
    grind
  · ext ⟨a,b⟩; rw [mem_insert,inside,inside,sw]; simp only [Prod.mk.injEq]
    have ne : q x≠q y := q.injective.ne (fun same => ux.ne (congrArg u same))
    grind
private theorem selfDebt [Fintype I] (p : I ≃ Fin n) : debt p p=∅ := by
  apply eq_empty_iff_forall_notMem.mpr; rintro ⟨a,b⟩ h; obtain ⟨l,r⟩:=(inside ..).mp h
  exact l.not_gt r
private theorem cost [Fintype I] [DecidableEq I] (u q : I ≃ Fin n) {k} (p : Script Step u q k) :
    (debt u q).card ≤ k := by
  induction p with
  | stop a => rw [selfDebt]; rfl
  | @more a b q k e _ ih =>
    obtain ⟨x,y,adj,rfl⟩:=e; have h:=update a q x y adj
    split at h
    · have c:=card_erase_add_one ((inside ..).mpr (show q y < q x ∧ a x < a y from
        ⟨by assumption,by change (a x).val < (a y).val; omega⟩)); rw [h] at ih; omega
    · rw [h] at ih
      exact (card_le_card (subset_insert (x,y) (debt a q))).trans (Nat.le_succ_of_le ih)
private theorem lift {A : Type*} {R T : A → A → Prop} (f : ∀ {a b}, R a b → T a b) {a b k}
    (p : Script R a b k) : Script T a b k := by
  induction p with | stop x => exact .stop x | more e _ ih => exact .more (f e) ih
private theorem findMove {u q : I ≃ Fin n} (ne : u ≠ q) :
    ∃ x y,(u x).val+1=(u y).val ∧ q y < q x ∧ ∀ b,q b < q y → u b < u x := by
  classical
  let _ := Fintype.ofEquiv (Fin n) u.symm
  let B:=univ.filter (fun i => ∃ j,u j < u i ∧ q i < q j)
  have non : B.Nonempty := by
    by_contra! no
    have increasing : StrictMono (fun i : Fin n => q (u.symm i)) := by
      intro i j lt; have noHit : u.symm j∉B := by rw [no]; simp
      have neq:=q.injective.ne (u.symm.injective.ne lt.ne)
      by_contra! rev; exact noHit (mem_filter.mpr ⟨mem_univ _,u.symm i,by simpa using lt,
        lt_of_le_of_ne rev (Ne.symm neq)⟩)
    have id : ∀ i : Fin n,q (u.symm i)=i := by
      intro i; have le:=increasing.id_le i
      have inv : StrictMono (fun i : Fin n => u (q.symm i)) := by
        intro a b h; apply increasing.lt_iff_lt.mp; simpa using h
      have back:=inv.id_le (q (u.symm i)); simpa using le_antisymm (by simpa using back) le
    apply ne; ext a; have v:=id (u a); simpa using congrArg Fin.val v.symm
  obtain ⟨y,hy,best⟩:=exists_min_image B (fun i => q i) non
  obtain ⟨z,zu,yz⟩:=(mem_filter.mp hy).2
  have pos : 0 < (u y).val := by change (u z).val < (u y).val at zu; omega
  let i : Fin n:=⟨(u y).val-1,by have h:=(u y).isLt; omega⟩
  let x:=u.symm i
  have adj : (u x).val+1=(u y).val := by dsimp [x,i]; simp; omega
  have no b (lo : q b < q y) : b∉B := fun m => lo.not_ge (best b m)
  have before b (lo : q b < q y) : u b < u y := by
    by_contra! o; have nz:=u.injective.ne (fun eq => lo.ne (congrArg q eq));
    exact no b lo (mem_filter.mpr ⟨mem_univ _,y,lt_of_le_of_ne o nz.symm,lo⟩)
  have xy : q y < q x := by
    by_contra! low; have neq : x≠y := fun eq => by have t:=congrArg (fun a => (u a).val) eq; omega
    have small:=lt_of_le_of_ne low (q.injective.ne neq); have zx : (u z).val ≤ (u x).val := by
      change (u z).val < (u y).val at zu; omega
    have diff : z≠x := fun eq => small.not_gt (eq ▸ yz)
    exact no x small (mem_filter.mpr ⟨mem_univ _,z,
      lt_of_le_of_ne zx (fun eq => diff (u.injective eq)),small.trans yz⟩)
  refine ⟨x,y,adj,xy,?_⟩; intro b lt; have h:=before b lt
  have bz : (u b).val ≠ (u x).val := fun eq => lt.not_gt (xy.trans_le (congrArg q
    (u.injective (Fin.ext eq))).symm.le)
  change (u b).val < (u y).val at h; change (u b).val < (u x).val; omega

/-- **One shortest script changes every projected first answer directly to its target.**
On two orders of a finite roster of named occurrences, use adjacent exchanges. There is
a shortest script, of length exactly the number of inverted occurrence pairs, on which
every subset's first answer changes directly to its final answer or stays put. No script
can use fewer moves, even if it need not respect any projected readouts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite strings. The simultaneous first-readout schedule is local. Proved here. -/
theorem firstSchedule [Fintype I] [DecidableEq I] (u q : I ≃ Fin n) :
    (∃ k, Script (fun a b => Step a b ∧ direct q a b) u q k ∧ k=(debt u q).card) ∧
      ∀ k, Script Step u q k → (debt u q).card ≤ k := by
  classical
  refine ⟨?_,fun k path => cost u q path⟩
  generalize eq:(debt u q).card=k
  induction k using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases same:u=q
    · subst q; exact ⟨0,.stop _,by simpa only [selfDebt,card_empty] using eq⟩
    obtain ⟨x,y,adj,xy,before⟩:=findMove same
    let v:=(Equiv.swap x y).trans u
    have edge : Step u v:=⟨x,y,adj,rfl⟩
    have shrink : debt v q=(debt u q).erase (y,x) := by
      simpa only [xy,↓reduceIte] using update u q x y adj
    have old : (y,x)∈debt u q := (inside ..).mpr ⟨xy,by change (u x).val < (u y).val; omega⟩
    have len:=card_erase_add_one old; rw [←shrink,eq] at len
    obtain ⟨h,p,hv⟩:=ih _ (show (debt v q).card < k by omega) v rfl
    refine ⟨h+1,Script.more ⟨edge,?_⟩ p,by omega⟩; intro S a b s t
    by_cases eq:a=b; · exact Or.inl eq
    obtain ⟨rfl,rfl⟩:=readStep u x y adj S a b s t eq
    right; exact ⟨t.1,fun i m => le_of_not_gt (fun lt => (s.2 i m).not_gt (before i lt))⟩


/-- **Reading the same physical word from the other end reverses every occurrence rank.**
The finite roster and the tag identities are unchanged. Only the direction in which the
word is read is reversed, so the marked first readout in this order is the original last.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The reversed readout convention is local. Defined here. -/
def back (p : I ≃ Fin n) := p.trans Fin.revPerm
private theorem flipLt (p : I ≃ Fin n) (a b : I) : back p a < back p b ↔ p b < p a :=
  Fin.rev_lt_rev
private theorem flipLe (p : I ≃ Fin n) (a b : I) : back p a ≤ back p b ↔ p b ≤ p a :=
  Fin.rev_le_rev
private theorem twice (p : I ≃ Fin n) : back (back p)=p := by
  apply Equiv.ext; intro a; exact Fin.rev_involutive _
private theorem opposite [DecidableEq I] {u v : I ≃ Fin n} (ed : Step u v) :
    Step (back u) (back v) := by
  obtain ⟨x,y,adj,rfl⟩:=ed; refine ⟨y,x,?_,?_⟩
  · change n-((u y).val+1)+1=n-((u x).val+1); have h:=(u y).isLt; omega
  · rw [Equiv.swap_comm x y]; rfl
private theorem mapped {A B : Type*} {R : A → A → Prop} {T : B → B → Prop} (f : A → B)
    (sub : ∀ {a b}, R a b → T (f a) (f b)) {a b k} (p : Script R a b k) :
    Script T (f a) (f b) k := by
  induction p with | stop x => exact .stop _ | more e _ ih => exact .more (sub e) ih
private theorem reverseCard [Fintype I] (u q : I ≃ Fin n) :
    (debt (back u) (back q)).card=(debt u q).card := by
  let swap := Equiv.prodComm I I
  have eq : debt (back u) (back q) = (debt u q).map swap.toEmbedding := by
    ext ⟨a,b⟩; rw [mem_map,inside,flipLt,flipLt]; constructor
    · intro h; exact ⟨(b,a),(inside ..).mpr h,rfl⟩
    · rintro ⟨⟨c,d⟩,m,h⟩; change (d,c)=(a,b) at h; cases h; exact (inside ..).mp m
  rw [eq,card_map]

/-- **There is also a shortest script protecting all last answers simultaneously.**
For two orders on a finite roster of occurrence tags, the marked last answers on some
shortest adjacent-exchange script always change directly to their target values.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies string order. The simultaneous last-readout schedule is local. Proved here. -/
theorem lastSchedule [Fintype I] [DecidableEq I] (p q : I ≃ Fin n) :
    Script (fun a b => Step a b ∧ direct (back q) (back a) (back b)) p q (debt p q).card := by
  obtain ⟨k,run,rfl⟩:=(firstSchedule (back p) (back q)).1
  have move {a b : I ≃ Fin n} (h : Step a b ∧ direct (back q) a b) :
      Step (back a) (back b) ∧ direct (back q) (back (back a)) (back (back b)) :=
    ⟨opposite h.1,by simpa only [twice] using h.2⟩
  simpa only [twice,reverseCard] using mapped back move run

private def clear3 (p q : I ≃ Fin n) :=
  ∀ x y z, p x < p y → p y < p z → q z < q y → q y < q x → False
private theorem cleanStep [Fintype I] [DecidableEq I] {p u v q : I ≃ Fin n} (no : clear3 p q)
    (old : debt u q ⊆ debt p q) {x y : I} (adj : (u x).val + 1 = (u y).val)
    (sw : v = (Equiv.swap x y).trans u) (xy : q y < q x) : direct q u v := by
  subst v; intro S a b win endWin; by_cases eq:a=b; · exact Or.inl eq
  obtain ⟨rfl,rfl⟩:=readStep u x y adj S a b win endWin eq
  right; refine ⟨endWin.1,?_⟩; intro z hit; by_contra! bad
  have near : u a < u b := by change (u a).val < (u b).val; omega
  have ab := ((inside ..).mp (old ((inside ..).mpr ⟨xy,near⟩))).2
  have left:=(win.2 z hit); have nz : z≠a := fun e => by subst z; exact bad.asymm xy
  have nz' : z≠b := fun e => by subst z; exact (lt_irrefl _) bad
  have az : (u a).val ≠ (u z).val := fun e => nz (u.injective (Fin.ext e.symm))
  have bz : (u b).val ≠ (u z).val := fun e => nz' (u.injective (Fin.ext e.symm))
  have ubz : u b < u z := by
    change (u a).val ≤ (u z).val at left; change (u b).val < (u z).val; omega
  have bc:=((inside ..).mp (old ((inside ..).mpr ⟨bad,ubz⟩))).2
  exact no a b z ab bc bad xy
private theorem guard [Fintype I] [DecidableEq I] {p a b q : I ≃ Fin n} (ok : clear3 p q)
    (old : debt a q ⊆ debt p q) (e : Step a b) {k} (near : (debt b q).card ≤ k)
    (size : k + 1 = (debt a q).card) : direct q a b ∧ direct (back q) (back a) (back b) ∧
      debt b q ⊆ debt p q ∧ k=(debt b q).card := by
  obtain ⟨x,y,adj,rfl⟩:=e; let v:=(Equiv.swap x y).trans a
  have lt : a x < a y := by change (a x).val < (a y).val; omega
  have diff:=update a q x y adj
  have xy : q y < q x := by
    by_contra! bad; rw [ite_eq_right (not_lt.mpr bad)] at diff; rw [diff] at near
    have absent : (x,y)∉debt a q := fun m => lt.not_gt ((inside ..).mp m).2
    rw [card_insert_of_notMem absent] at near; omega
  rw [ite_eq_left xy] at diff
  have sub : debt v q⊆debt a q := by rw [diff]; exact erase_subset ..
  have h:=card_erase_add_one ((inside ..).mpr ⟨xy,lt⟩); rw [←diff] at h
  refine ⟨cleanStep ok old adj rfl xy,?_,sub.trans old,by omega⟩
  have co : clear3 (back p) (back q) := by
    intro i j k a b c d
    exact ok k j i ((flipLt ..).mp b) ((flipLt ..).mp a) ((flipLt ..).mp d) ((flipLt ..).mp c)
  have inc : debt (back a) (back q) ⊆ debt (back p) (back q) := by
    rintro ⟨i,j⟩ mem; obtain ⟨u,v⟩:=(inside ..).mp mem
    have t:=old ((inside a q j i).mpr ⟨(flipLt ..).mp u,(flipLt ..).mp v⟩)
    exact (inside ..).mpr ⟨u,(flipLt ..).mpr ((inside ..).mp t).2⟩
  apply cleanStep co inc (x:=y) (y:=x) _ _ ((flipLt ..).mpr xy)
  · change n-((a y).val+1)+1=n-((a x).val+1); have h:=(a y).isLt; omega
  · rw [Equiv.swap_comm x y]; rfl
private theorem protect [Fintype I] [DecidableEq I] {p u q : I ≃ Fin n} (ok : clear3 p q)
    (old : debt u q ⊆ debt p q) {k} (path : Script Step u q k) (size : k = (debt u q).card) :
    Script (fun a b => Step a b ∧ direct q a b ∧ direct (back q) (back a) (back b)) u q k := by
  induction path with
  | stop => exact .stop _
  | more e rest ih =>
    obtain ⟨f,l,sub,len⟩:=guard ok old e (cost _ _ rest) size
    exact .more ⟨e,f,l⟩ (ih ok sub len)
private theorem join {A : Type*} {R : A → A → Prop} {a b c k h} (s : Script R a b k)
    (t : Script R b c h) : Script R a c (h+k) := by
  induction s with
  | stop => exact t
  | more e _ ih => exact .more e (ih t)
private theorem atTick [Fintype I] [DecidableEq I] {p u v a q : I ≃ Fin n} (ok : clear3 p q)
    {i j} (pre : Script Step a u i) (edge : Step u v) (post : Script Step v q j)
    (old : debt a q ⊆ debt p q) (len : (j + 1) + i = (debt a q).card) :
    direct q u v ∧ direct (back q) (back u) (back v) := by
  induction pre with
  | stop =>
    obtain ⟨f,l,_,_⟩:=guard ok old edge (cost _ _ post) len; exact ⟨f,l⟩
  | more e rest ih =>
    have rem:=join rest (.more edge post)
    obtain ⟨_,_,sub,size⟩:=guard ok old e (cost _ _ rem) len
    exact ih edge sub size
private theorem freeze [DecidableEq I] {u v q : I ≃ Fin n} (edge : Step u v) (d : direct q u v)
    {a b c} (ab : u a < u b) (bc : u b < u c) (tar : q c < q b) : v a < v b := by
  classical
  by_contra! bad; have ne : a≠b := fun eq => ab.ne (congrArg u eq)
  have rev:=lt_of_le_of_ne bad (v.injective.ne ne.symm)
  obtain ⟨x,y,adj,rfl⟩:=edge; rcases (changePair u x y adj b a).mp rev with ids|no
  · obtain ⟨rfl,rfl⟩:=ids; let S : Finset I:={a,b,c}
    have ca : c≠a := fun e => (ab.trans bc).ne (congrArg u e.symm)
    have cb : c≠b := fun e => bc.ne (congrArg u e.symm)
    have vbc : ((Equiv.swap a b).trans u) b ≤ ((Equiv.swap a b).trans u) c := by
      simpa [Equiv.swap_apply_of_ne_of_ne ca cb] using (ab.trans bc).le
    have old : winner u S a := by simp [winner,S,ab.le,(ab.trans bc).le]
    have now : winner ((Equiv.swap a b).trans u) S b := by
      simp [winner,S,ab.le,Equiv.swap_apply_of_ne_of_ne ca cb,(ab.trans bc).le]
    obtain eq|win:=d S a b old now
    · exact ne eq
    · exact tar.not_ge (win.2 c (by simp [S]))
  · exact ab.not_gt no.1

/-- **Protecting both ends is equivalent to the absence of a reversed marked triple.**
For two orders on a finite roster of named occurrences, require that every marked subset's
first and last answers change only directly to the final answer. Such a physical script
exists, without any limit on its length, exactly when no triple appears in opposite order
at the endpoints. When this holds every shortest script meets the two readout requirements.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The two-ended obstruction and realization are local. Proved here. -/
theorem twoEnds [Fintype I] [DecidableEq I] (p q : I ≃ Fin n) :
    let R:=fun a b => Step a b ∧ direct q a b ∧ direct (back q) (back a) (back b)
    ((∃ k,Script R p q k) ↔ ∀ x y z,p x < p y → p y < p z → q z < q y → q y < q x → False) ∧
      ((∃ k,Script R p q k) → ∀ u v i j, Script Step p u i → Step u v → Script Step v q j →
        (j+1)+i=(debt p q).card → direct q u v ∧ direct (back q) (back u) (back v)) := by
  classical
  intro R
  have necessary {k} (s : Script R p q k) : clear3 p q := by
    intro a b c ab bc cb ba
    have keep {u v t} (s : Script R u v t) (h : u a < u b) (g : u b < u c) :
        v a < v b ∧ v b < v c := by
      induction s with
      | stop => exact ⟨h,g⟩
      | more e _ ih =>
        apply ih (freeze e.1 e.2.1 h g cb); exact (flipLt ..).mp (freeze (opposite e.1) e.2.2
          ((flipLt ..).mpr g) ((flipLt ..).mpr h) ((flipLt ..).mpr ba))
    exact ba.not_gt (keep s ab bc).1
  refine ⟨⟨fun ⟨k,path⟩ => necessary path,?_⟩,fun ⟨_,path⟩ u v i j pre e post h =>
    atTick (necessary path) pre e post (by rfl) h⟩
  intro clear; obtain ⟨k,path,h⟩:=(firstSchedule p q).1
  exact ⟨k,protect clear (by rfl) (lift (fun e => e.1) path) h⟩

end ProjectedEnds
