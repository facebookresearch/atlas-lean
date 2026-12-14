/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Diagnosing skipped transpositions on a forest of addressed cells -/

@[expose] public section
namespace SwapDropouts
open Finset

/-- **Every command exchanges its two cells or is omitted completely.**
Supply the two cell addresses for each command name and a list of named commands with
execution bits. The initial names distinguish all cells. The resulting permutation sends
each initial name to its final address; the leftmost command runs first.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed cells. The complete-swap execution is local. Defined here. -/
def run {A E : Type*} [DecidableEq A] (l r : E → A) : List (E × Bool) → Equiv.Perm A
  | [] => 1
  | (e,b)::w => run l r w * (if b then Equiv.swap (l e) (r e) else 1)

/-- **At a skip budget the final tape must distinguish all permitted histories.**
For one fixed script both histories use the same ordered command names. Each omitted command
costs one, and an executed command is a full transposition of its two addressed cells.
Decoding means that equal final permutations force identical execution bits at every slot.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape updates. The omission decoder condition is local. Defined here. -/
def decodes {A E : Type*} [DecidableEq A] (l r : E → A) (script : List E) (b : ℕ) :=
  ∀ p q : List (E × Bool), p.map Prod.fst=script → q.map Prod.fst=script →
    p.countP (fun v => !v.2)≤b → q.countP (fun v => !v.2)≤b → run l r p=run l r q → p=q

/-- **A command has a private cut when no other allowed swap crosses it.**
For each named edge, its two endpoints lie on opposite sides of a Boolean cut of the cells.
All other allowed edges have both endpoints on the same side. This is the cut description
of a forest of distinct edges: it also admits isolated tape cells and disconnected trees.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named cells. The private-cut description is local. Defined here. -/
def privateCuts {A E : Type*} (l r : E → A) := ∀ e, ∃ F : A → Bool, F (l e)≠F (r e) ∧
  ∀ j, j≠e → F (l j)=F (r j)
private abbrev touch {A E : Type*} (l r : E → A) (e f : E) :=
  l e=l f ∨ l e=r f ∨ r e=l f ∨ r e=r f
private theorem append {A E : Type*} [DecidableEq A] (l r : E → A) (s t : List (E × Bool)) :
    run l r (s++t) = run l r t * run l r s := by
  induction s with
  | nil => simp [run]
  | cons v s ih => obtain ⟨e,b⟩:=v; simp [run,ih,mul_assoc]
private theorem side {A E : Type*} [DecidableEq A] {l r : E → A} (F : A → Bool)
    (w : List (E × Bool)) (no : ∀ e ∈ w.map Prod.fst, F (l e) = F (r e)) (a : A) :
    F (run l r w a)=F a := by
  induction w generalizing a with
  | nil => rfl
  | cons v w ih =>
    obtain ⟨e,b⟩:=v; have h:=no e (by simp)
    have tail:=ih (fun e hit => no e (by simp [hit]))
    cases b
    · exact tail a
    · change F (run l r w (Equiv.swap (l e) (r e) a))=F a; rw [tail,Equiv.swap_apply_def]
      split_ifs <;> grind
private theorem recover {A E : Type*} [DecidableEq A] {l r : E → A} (cuts : privateCuts l r)
    (s : List E) (unique : s.Nodup) (p q : List (E × Bool))
    (one : p.map Prod.fst = s) (two : q.map Prod.fst = s) (eq : run l r p = run l r q) : p = q := by
  induction s generalizing p q with
  | nil => exact (show p=[] by simpa using one).trans (show q=[] by simpa using two).symm
  | cons e s ih =>
    obtain ⟨ne,ns⟩:=List.nodup_cons.mp unique
    cases p with
    | nil => simp at one
    | cons v p =>
      cases q with
      | nil => simp at two
      | cons u q =>
        obtain ⟨a,b⟩:=v; obtain ⟨c,d⟩:=u; simp only [List.map_cons,List.cons.injEq] at one two
        obtain ⟨rfl,hp⟩:=one; obtain ⟨rfl,hq⟩:=two
        obtain ⟨F,diff,rest⟩:=cuts c
        have ok : ∀ x∈s,F (l x)=F (r x) := fun x m => rest x (fun same => ne (same ▸ m))
        have r1 := side F p (hp ▸ ok); have r2 := side F q (hq ▸ ok)
        have same : b=d := by
          have w:=congrArg (fun g : Equiv.Perm A => F (g (l c))) eq
          cases b <;> cases d <;> try rfl
          · change F (run l r p (l c)) = F (run l r q ((Equiv.swap (l c) (r c)) (l c))) at w
            rw [r1,r2,Equiv.swap_apply_left] at w; exact False.elim (diff w)
          · change F (run l r p ((Equiv.swap (l c) (r c)) (l c))) = F (run l r q (l c)) at w
            rw [r1,r2,Equiv.swap_apply_left] at w; exact False.elim (diff w.symm)
        subst d; simp only [run,mul_left_inj] at eq; rw [ih ns p q hp hq eq]
private theorem repeatBlock {E : Type*} (s : List E) (bad : ¬s.Nodup) :
    ∃ a e m b, s=a++e::m++e::b ∧ m.Nodup ∧ e∉m := by
  classical
  induction s with
  | nil => simp at bad
  | cons v s ih =>
    by_cases tail:s.Nodup
    · have hit : v∈s := by simpa [tail] using bad
      obtain ⟨m,b,rfl⟩:=List.append_of_mem hit; rw [List.nodup_append] at tail
      exact ⟨[],v,m,b,rfl,tail.1,fun h => tail.2.2 v h v (by simp) rfl⟩
    · obtain ⟨a,e,m,b,eq,nd,h⟩:=ih tail; exact ⟨v::a,e,m,b,by rw [eq]; rfl,nd,h⟩
private theorem disjointMoves {A E : Type*} [DecidableEq A] {l r : E → A} {e f : E}
    (h : ¬touch l r e f) : Commute (Equiv.swap (l e) (r e)) (Equiv.swap (l f) (r f)) := by
  apply Equiv.Perm.Disjoint.commute; intro a
  by_cases p:a=l e ∨ a=r e
  · right; apply Equiv.swap_apply_of_ne_of_ne <;> unfold touch at h <;> grind
  · left; exact Equiv.swap_apply_of_ne_of_ne (by tauto) (by tauto)
private def allOn {E : Type*} (w : List E) := w.map (fun x => (x,true))
private theorem noSkips {E : Type*} (w : List E) : (allOn w).countP (fun v => !v.2)=0 := by
  simp [allOn,List.countP_map,Function.comp_def]
private def fire {A E : Type*} [DecidableEq A] (l r : E → A) (e f : E) :=
  if touch l r e f then false else true
private theorem foldComm {A E : Type*} [DecidableEq A] (l r : E → A) (e : E) (w : List E) :
    let mid:=w.map (fun f => (f,fire l r e f))
    Commute (run l r mid) (Equiv.swap (l e) (r e)) := by
  classical
  induction w with
  | nil => exact Commute.one_left _
  | cons f w ih =>
    dsimp only; rw [List.map_cons,run]; by_cases same:touch l r e f
    · simpa only [fire,ite_eq_left same,Bool.false_eq_true,↓reduceIte,mul_one] using ih
    · simpa only [fire,ite_eq_right same,↓reduceIte] using ih.mul_left ((disjointMoves same).symm)

/-- **Boundedly many omissions expose every ambiguous script on a cut-separated tape.**
Take finitely many allowable named swaps with private cuts, as on any finite forest. Each
edge has at most the supplied number of other edges touching either endpoint. For any fixed
script, decoding at one more than this bound, decoding at all skip budgets, and using no
edge twice are equivalent. The final tape is a permutation of distinct initial names; the
missing commands themselves, not only their number, must be determined.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed swaps. The bounded diagnosis criterion is local. Proved here. -/
theorem criterion {A E : Type*} [DecidableEq A] [Fintype E] [DecidableEq E]
    (l r : E → A) (cuts : privateCuts l r) (s : List E) (m : ℕ)
    (cap : ∀ e, (univ.filter (fun f => f ≠ e ∧
      (l e = l f ∨ l e = r f ∨ r e = l f ∨ r e = r f))).card ≤ m) :
    (decodes l r s (m+1) ↔ s.Nodup) ∧ (s.Nodup ↔ ∀ k,decodes l r s k) := by
  classical
  have all (nd : s.Nodup) (k : ℕ) : decodes l r s k :=
    fun p q a b _ _ eq => recover cuts s nd p q a b eq
  have detect (solve : decodes l r s (m+1)) : s.Nodup := by
    by_contra bad
    obtain ⟨a,e,w,b,rfl,nd,off⟩:=repeatBlock s bad
    let t:=Equiv.swap (l e) (r e); let mid:=w.map (fun f => (f,fire l r e f))
    let v:=allOn a; let z:=allOn b
    let p:=v++(e,false)::mid++(e,true)::z; let q:=v++(e,true)::mid++(e,false)::z
    have sz : mid.countP (fun x => !x.2) ≤ m := by
      let subset:=w.filter (fun f => decide (touch l r e f))
      have nd' : subset.Nodup := nd.filter _
      have same : mid.countP (fun x => !x.2)=subset.length  := by
        rw [List.countP_eq_length_filter]; dsimp only [mid,subset]
        rw [List.filter_map,List.length_map]
        congr 2; funext j; change (!(fire l r e j)) = decide (touch l r e j)
        by_cases h:touch l r e j <;> simp [fire,h]
      rw [same,←List.toFinset_card_of_nodup nd']; apply le_trans (card_le_card ?_) (cap e)
      intro x hx; obtain ⟨mem,touch'⟩:=List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact mem_filter.mpr ⟨mem_univ _,fun eq => off (eq ▸ mem),of_decide_eq_true touch'⟩
    have oc := noSkips a; have bc:=noSkips b; have comm:=(foldComm l r e w).eq
    have eq : run l r p=run l r q := by
      simp only [p,q,append,run,Bool.false_eq_true,↓reduceIte,mul_one]
      change run l r z*t*run l r mid*run l r v=run l r z*run l r mid*t*run l r v
      change run l r mid*t=t*run l r mid at comm
      rw [mul_assoc (run l r z) t,←comm,←mul_assoc]
    have got := solve p q (by simp [p,v,mid,z,allOn,Function.comp_def])
      (by simp [q,v,mid,z,allOn,Function.comp_def])
      (by simp [p,v,z,List.countP_append,oc,bc]; omega)
      (by simp [q,v,z,List.countP_append,oc,bc]; omega) eq
    simp [p,q] at got
  exact ⟨⟨detect,fun nd => all nd _⟩,⟨all,fun h => detect (h _)⟩⟩


private abbrev Hub (E : Type*) := Bool ⊕ E
private def central {E : Type*} [DecidableEq E] : Equiv.Perm (Hub E) :=
  Equiv.swap (Sum.inl false) (Sum.inl true)
private def middle {E : Type*} [DecidableEq E] (link : E → Bool) (w : List E) :
    Equiv.Perm (Hub E) :=
  run (fun e => Sum.inl (link e)) Sum.inr (allOn w)
private theorem hold {E : Type*} [DecidableEq E] (link : E → Bool) (w : List E) (x : E)
    (h : x ∉ w) : middle link w (.inr x)=Sum.inr x := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have ne : x≠e := fun eq => h (by simp [eq]); have no : x∉w := fun mem => h (by simp [mem])
    change middle link w (Equiv.swap (.inl (link e)) (.inr e) (.inr x)) = _
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using ne),ih no]
private theorem movedLeaf {E : Type*} [DecidableEq E] (link : E → Bool) (w : List E) (x : E)
    (nd : w.Nodup) (mem : x ∈ w) : middle link w (.inr x) ≠ Sum.inr x := by
  induction w with
  | nil => simp at mem
  | cons e w ih =>
    obtain ⟨fresh,ok⟩:=List.nodup_cons.mp nd
    change middle link w (Equiv.swap (.inl (link e)) (.inr e) (.inr x)) ≠ _
    rcases List.mem_cons.mp mem with rfl|old
    · rw [Equiv.swap_apply_right,←hold link w x fresh]; exact (middle link w).injective.ne (by simp)
    · have ne:x≠e := fun h => fresh (h ▸ old)
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using ne)]; exact ih ok old
private theorem noComm {E : Type*} [DecidableEq E] (link : E → Bool) {w : List E} (nd : w.Nodup)
    (has : w ≠ []) : ¬Commute central (middle link w) := by
  obtain ⟨x,w,rfl⟩:=List.exists_cons_of_ne_nil has
  let f:=middle link (x::w)
  have go : f (.inl (link x))=Sum.inr x := by
    change middle link w (Equiv.swap (.inl (link x)) (.inr x) (.inl (link x)))=_
    rw [Equiv.swap_apply_left,hold link w x (List.nodup_cons.mp nd).1]
  intro eq; have h:=congrArg (fun p : Equiv.Perm (Hub E) => p (.inl (link x))) eq.eq
  change central (f (.inl (link x)))=f (central (.inl (link x))) at h
  rw [go] at h
  have fix : central (Sum.inr x)=Sum.inr x := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [fix,←go] at h; have no:=f.injective h
  cases bit:link x <;> simp [central,bit] at no
private theorem four {A : Type*} (p g : Equiv.Perm A) (ne : p ≠ 1) (invol : p * p = 1)
    (nc : ¬Commute p g) (a b c d : Bool) :
    (if a then p else 1)*g*(if b then p else 1)=(if c then p else 1)*g*(if d then p else 1) →
      a=c ∧ b=d := by
  have l : p*g≠g := fun eq => ne (mul_right_cancel (show p*g=1*g by simpa using eq))
  have r : g*p≠g := fun eq => ne (mul_left_cancel (show g*p=g*1 by simpa using eq))
  have cross : p*g≠g*p := nc
  have both : p*g*p≠g := by
    intro h; apply cross; calc
      p*g = (p*g*p)*p := by rw [mul_assoc (p*g),invol,mul_one]
      _ = g*p := by rw [h]
  have front : p*g*p≠g*p := fun h => l (mul_right_cancel h)
  have back : p*g*p≠p*g := by
    intro h; apply r; apply mul_left_cancel (a:=p); simpa only [←mul_assoc] using h
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [eq_comm]

/-- **A double star first loses history decoding at its full local skip budget.**
Use two center cells and one new leaf for every name in a finite list of distinct spokes.
Each spoke may be attached to either center; the order of the spokes is arbitrary. The
script exchanges the centers, offers each spoke once, and then exchanges the centers again.
All histories with at most the number of spokes omitted are distinguished by their final
tapes. Omitting every spoke and either one of the center commands gives a collision at the
next budget. In particular the four-cell line needs three omissions in its first collision.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed records. The sharp double-star scripts are local. Proved here. -/
theorem doubleStar {E : Type*} [DecidableEq E] (link : E → Bool) (w : List E) (nd : w.Nodup) :
    let output := fun (a b : Bool) (s : Finset E) =>
      (if b then (Equiv.swap (.inl false) (.inl true) : Equiv.Perm (Bool ⊕ E)) else 1) *
      run (fun e => Sum.inl (link e)) Sum.inr
        ((w.filter (fun e => decide (e∈s))).map (fun e => (e,true))) *
      (if a then (Equiv.swap (.inl false) (.inl true) : Equiv.Perm (Bool ⊕ E)) else 1)
    let loss := fun (a b : Bool) (s : Finset E) =>
      w.length-s.card+(if a then 0 else 1)+(if b then 0 else 1)
    (∀ a b c d (S T : Finset E), S⊆w.toFinset → T⊆w.toFinset → loss a b S≤w.length →
      loss c d T≤w.length → output a b S=output c d T → a=c ∧ b=d ∧ S=T) ∧
      output true false ∅=output false true ∅ ∧ loss true false ∅=w.length+1 ∧
      loss false true ∅=w.length+1 := by
  classical
  intro output loss
  let keep:=fun s : Finset E => w.filter (fun e => decide (e∈s))
  let C : Equiv.Perm (Hub E):=central
  have fixes (a : Bool) (x : E) : (if a then C else 1) (Sum.inr x)=Sum.inr x := by
    cases a; · rfl
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have read a b (S : Finset E) (sub : S⊆w.toFinset) x : output a b S (.inr x)=.inr x ↔ x∉S := by
    change (if b then C else 1) (middle link (keep S) ((if a then C else 1) (.inr x)))=_ ↔ _
    rw [fixes,←fixes b x,(if b then C else 1).injective.eq_iff,fixes]
    have iff : x∈keep S ↔ x∈S := by
      simp only [keep,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
    exact ⟨fun eq mem => movedLeaf link _ x (nd.filter _) (iff.mpr mem) eq,
      fun no => hold link _ x (fun m => no (iff.mp m))⟩
  have ne : C ≠ 1 := by
    intro h; have eq:=congrArg (fun p : Equiv.Perm (Hub E) => p (Sum.inl false)) h
    simp [C,central] at eq
  have inv : C*C=1 := by ext x; simp [C,central]
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c d S T st tt lp lq eq
    have sets : S=T := by
      ext x; have u := read a b S st x; have v:=read c d T tt x
      rw [eq] at u; have same:=u.symm.trans v
      tauto
    subst T; by_cases emp:S=∅
    · subst S; dsimp [loss] at lp lq
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    · have has : keep S≠[] := by
        obtain ⟨x,h⟩:=nonempty_iff_ne_empty.mpr emp; intro no
        have m : x∈keep S := List.mem_filter.mpr ⟨List.mem_toFinset.mp (st h),by simpa using h⟩
        simp [no] at m
      have bits:=four C (middle link (keep S)) ne inv (noComm link (nd.filter _) has) b a d c eq
      exact ⟨bits.2,bits.1,rfl⟩
  · simp [output,run]
  · simp [loss]
  · simp [loss]

end SwapDropouts
