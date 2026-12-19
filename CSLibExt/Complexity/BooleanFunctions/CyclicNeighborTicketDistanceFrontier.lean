/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Distinguishing a single active cyclic site with adjacent-pair tickets -/

@[expose] public section
namespace RingTickets
open Finset

/-- **A site's reply uses just the two tickets incident with that site.**
A rotor gives each named site its successor and predecessor. An edge ticket
is named by its source and tests that source and its successor. When exactly
one site is active, its positive ticket types are its own and its immediate
predecessor's. Repetitions do not change this set of ticket types.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input queries. The
local cyclic test is specified here. Defined here. -/
def lit {I : Type*} [DecidableEq I] (s : Equiv.Perm I) (i : I) : Finset I := {s.symm i,i}

/-- **Reply distance counts repetitions of the tickets lit at only one candidate site.**
Two possible active sites have different answers on a type exactly when that
edge touches one but not both. Add its nonnegative integer multiplicity.
A type never used contributes zero. The total is the Hamming distance of
the two complete ticket transcripts, not the number of distinct edge names.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit responses.
Repeated neighboring tickets are local. Defined here. -/
def gap {I : Type*} [DecidableEq I] (s : Equiv.Perm I) (w : I → ℕ) (i j : I) : ℕ :=
  ∑ k ∈ (lit s i\lit s j) ∪ (lit s j\lit s i),w k

private theorem adjacent {I : Type*} [DecidableEq I] (s : Equiv.Perm I) (w : I → ℕ)
    (free : ∀ i, s i ≠ i) (long : ∀ i, s (s i) ≠ i) (i : I) :
    gap s w i (s i)=w (s.symm i)+w (s i) := by
  have a : s.symm i≠i := fun eq => free i (by simpa using (congrArg s eq).symm)
  have b : s.symm i≠s i := fun eq => long i (by simpa using (congrArg s eq).symm)
  have e : (lit s i\lit s (s i)) ∪ (lit s (s i)\lit s i)={s.symm i,s i} := by
    ext j; simp only [lit,Equiv.symm_apply_apply,mem_union,mem_sdiff,mem_insert,mem_singleton]
    grind [free i]
  rw [gap,e,sum_pair b]

private theorem remote {I : Type*} [DecidableEq I] (s : Equiv.Perm I) (w : I → ℕ)
    (free : ∀ i, s i ≠ i) {i j : I} (ne : i ≠ j) (f : s i ≠ j) (b : s j ≠ i) :
    gap s w i j=(w (s.symm i)+w i)+(w (s.symm j)+w j) := by
  have a (x : I) : s.symm x≠x := fun eq => free x (by simpa using (congrArg s eq).symm)
  have d : Disjoint (lit s i) (lit s j) := by
    apply Finset.disjoint_left.mpr; intro k ki kj
    simp only [lit,mem_insert,mem_singleton] at ki kj; rcases ki with h|h <;> rcases kj with g|g
    · exact ne (s.symm.injective (h.symm.trans g))
    · have x:=congrArg s (h.symm.trans g); exact b (by simpa using x.symm)
    · have x:=congrArg s (h.symm.trans g); exact f (by simpa using x)
    · exact ne (h.symm.trans g)
  rw [gap,sdiff_eq_self_of_disjoint d,sdiff_eq_self_of_disjoint d.symm,sum_union d]
  simp only [lit,sum_pair (a i),sum_pair (a j)]

/-- **Two-step neighbors give all the distance constraints once every type has a modest baseline.**
On finite named cyclic sites assume the successor has no cycle of length one
or two. At required integer distance D at least two, suppose each ticket type
is used at least the floor of D over two times. Then all distinct single-site
rivals are separated by D replies exactly when each ticket and its two-step
successor have at least D uses between them. The necessity does not depend
on the baseline. This shortcut does not assert that distance one follows
just from checking neighboring rivals.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input queries. The
local distance reduction is specific to these tickets. Proved here. -/
theorem reduction {I : Type*} [DecidableEq I] (s : Equiv.Perm I) (w : I → ℕ)
    (free : ∀ i, s i ≠ i) (long : ∀ i, s (s i) ≠ i) (D : ℕ) (two : 2 ≤ D)
    (base : ∀ i, D / 2 ≤ w i) :
    (∀ i j, i ≠ j → D ≤ gap s w i j) ↔ ∀ i, D ≤ w i+w (s (s i)) := by
  constructor
  · intro h i; have z:=h (s i) (s (s i)) (free _).symm
    simpa [adjacent s w free long] using z
  · intro h i j ne; by_cases a : s i=j
    · subst j; rw [adjacent s w free long]; simpa using h (s.symm i)
    by_cases b : s j=i
    · subst i; rw [show gap s w (s j) j=gap s w j (s j) by simp [gap,union_comm],
        adjacent s w free long]
      simpa using h (s.symm j)
    · rw [remote s w free ne a b]; have a':=base i; have b':=base j
      have x:=base (s.symm i); have y:=base (s.symm j); omega

/-- **The last ticket count of a run must also meet the demand with a specified closing count.**
Read a finite list of natural multiplicities. Every two successive entries
must sum to at least the demand D; the last entry must satisfy the same rule
with the external closing value. An empty run has no condition. For a cycle
the closing value is its own first count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies binary query
responses. The ticket run condition is local. Defined here. -/
def joins (D first : ℕ) : List ℕ → Prop
  | [] => True
  | [a] => D≤a+first
  | a::b::l => D≤a+b ∧ joins D first (b::l)

private theorem twiceSum (D f : ℕ) (l : List ℕ) (valid : joins D f l) :
    D*l.length+l.headD f≤2*l.sum+f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => change D≤a+f at valid; simp; omega
    | cons b l =>
      obtain ⟨first,rest⟩:=valid; have prev:=ih rest
      simp only [List.length_cons,List.sum_cons,List.headD_cons,Nat.mul_succ] at *; omega

private def alternating (D : ℕ) (high : Bool) : ℕ → List ℕ
  | 0 => []
  | n+1 => (if high then (D+1)/2 else D/2)::alternating D (!high) n

private theorem altSum (D n : ℕ) (h : Bool) : (alternating D h n).length=n ∧
    (alternating D h n).sum=n*(D/2)+(if D%2=1 then (n+if h then 1 else 0)/2 else 0) := by
  induction n generalizing h with
  | zero => cases h <;> simp [alternating]
  | succ n ih =>
    have f:=ih false; have t:=ih true
    cases h
    · change (D/2::alternating D true n).length=_ ∧ _
      refine ⟨by simp [t.1],?_⟩
      change D/2+(alternating D true n).sum=_
      rw [t.2,Nat.succ_mul]; by_cases odd : D%2=1 <;> simp [odd] <;> omega
    · change ((D+1)/2::alternating D false n).length=_ ∧ _
      refine ⟨by simp [f.1],?_⟩
      change (D+1)/2+(alternating D false n).sum=_
      rw [f.2,Nat.succ_mul]; by_cases odd : D%2=1 <;> simp [odd] <;> omega

private theorem altJoin (D n : ℕ) (h : Bool) (f : ℕ) (low : (D + 1) / 2 ≤ f) :
    joins D f (alternating D h n) := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => cases h <;> dsimp [alternating,joins] <;> omega
    | succ n => constructor
                · cases h <;> dsimp [alternating] <;> omega
                · exact ih (!h)

/-- **One two-step cycle of ticket types has an exact least ticket count, with parity rounding.**
Take a natural cycle length n and natural distance demand D. Assign one
natural ticket count to each listed type. Every consecutive pair, including
the closing last-first pair, must total at least D; an empty list has no
conditions. The sum of all ticket
counts has least value the ceiling of n times D over two. It is achieved by
alternating ceiling and floor of D over two, starting high; every count in
this design is at least the floor. Thus different odd cycles have to round
up separately, rather than rounding once for their combined length.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit queries. The
attaining ticket allocation is local. Proved here. -/
theorem cycleCost (D n : ℕ) :
    (∀ l : List ℕ, l.length=n → joins D (l.headD 0) l → (n*D+1)/2≤l.sum) ∧
    (∃ l : List ℕ, l.length=n ∧ joins D (l.headD 0) l ∧ l.sum=(n*D+1)/2 ∧ ∀ t ∈ l,D/2≤t) := by
  constructor
  · intro l size ok; have h:=twiceSum D (l.headD 0) l ok
    cases l with
    | nil => subst n; simp
    | cons a l => simp only [List.headD_cons] at h; rw [size,Nat.mul_comm D n] at h; omega
  · have mem (v : Bool) (i : ℕ) : ∀ t ∈ alternating D v i,D/2≤t := by
      induction i generalizing v with
      | zero => simp [alternating]
      | succ i ih => intro t ht; rcases List.mem_cons.mp ht with rfl|m
                     · cases v <;> simp; omega
                     · exact ih _ _ m
    refine ⟨alternating D true n,(altSum D n true).1,?_,?_,mem true n⟩
    · cases n with
      | zero => trivial
      | succ n => exact altJoin D (n+1) true _ (by simp [alternating])
    · rw [(altSum D n true).2]; have d : D=2*(D/2)+D%2 := (Nat.div_add_mod D 2).symm
      have split : n*D=n*(D/2)*2+n*(D%2) := by
        calc n*D = n*(2*(D/2)+D%2) := congrArg (n*·) d
             _ = _ := by ring
      rw [split]; have k:=Nat.mod_lt D (by decide : 0<2); rcases Nat.lt_or_ge (D%2) 1 with h|h
      · simp only [show D%2=0 by omega,reduceCtorEq,ite_false,mul_zero,add_zero]; omega
      · simp [show D%2=1 by omega]; omega

/-- **At distance one a repeated empty reply is the extra obstruction missed by adjacent tests.**
On a finite roster suppose a successor permutation has no cycles of length
one or two. Use any natural multiplicities, including zero. To separate all
single-site candidates it is necessary and sufficient that every edge type
or its two-step successor be used, and that at most one site have both of
its incident edge types unused. No baseline usage is required. In particular
a design can pass every comparison of neighboring secrets but confuse two
remote sites that both have the empty reply.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies single-site tests.
The empty-reply obstruction is local. Proved here. -/
theorem sparse {I : Type*} [DecidableEq I] (s : Equiv.Perm I) (w : I → ℕ)
    (free : ∀ i, s i ≠ i) (long : ∀ i, s (s i) ≠ i) :
    (∀ i j, i ≠ j → 0 < gap s w i j) ↔
      (∀ i, 0 < w i + w (s (s i))) ∧ ∀ i j, w (s.symm i)+w i=0 → w (s.symm j)+w j=0 → i=j := by
  constructor
  · intro h; refine ⟨fun i => ?_,?_⟩
    · simpa [adjacent s w free long] using h (s i) (s (s i)) (free _).symm
    · intro i j a b; by_contra ne; have z:=h i j ne; by_cases nx : s i=j
      · subst j; rw [adjacent s w free long] at z; simp only [Equiv.symm_apply_apply] at b; omega
      by_cases px : s j=i
      · subst i; rw [show gap s w (s j) j=gap s w j (s j) by simp [gap,union_comm],
          adjacent s w free long] at z
        simp only [Equiv.symm_apply_apply] at a; omega
      · rw [remote s w free ne nx px] at z; omega
  · rintro ⟨near,one⟩ i j ne; by_cases nx : s i=j
    · subst j; rw [adjacent s w free long]; simpa using near (s.symm i)
    by_cases px : s j=i
    · subst i; rw [show gap s w (s j) j=gap s w j (s j) by simp [gap,union_comm],
          adjacent s w free long]
      simpa using near (s.symm j)
    rw [remote s w free ne nx px]; by_contra! zero; exact ne (one i j (by omega) (by omega))

/-- **Separated single-site reply sets need at least two thirds of the nonexceptional population.**
Use finitely many named sites and finitely many unit tickets. At most two
sites can give a positive reply on each ticket. Suppose no two sites give
the same full reply set. Then twice the site count is at most three times
the ticket count plus two. This bound does not need the cyclic order.
The conclusion counts actual tickets, so repeated types cannot evade it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit reply
transcripts. The sparse ticket bound is derived here. Proved here. -/
theorem budget {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (S : I → Finset J)
    (sep : Function.Injective S) (ends : ∀ j, (univ.filter (fun i => j ∈ S i)).card ≤ 2) :
    2*Fintype.card I ≤ 3*Fintype.card J+2 := by
  classical
  let A:=univ.filter (fun i => S i=∅); let B:=univ.filter (fun i => (S i).card=1)
  have a : A.card≤1 :=
    card_le_one.mpr (fun x hx y hy => sep ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have b : B.card≤Fintype.card J := by
    let name:=fun x : B => (card_eq_one.mp (mem_filter.mp x.property).2).choose
    have v (x : B) : S x.val={name x} := (card_eq_one.mp (mem_filter.mp x.property).2).choose_spec
    have inj : Function.Injective name := by
      intro x y eq; apply Subtype.ext; apply sep; rw [v x,v y,eq]
    simpa using Fintype.card_le_of_injective name inj
  have degree : (∑ i,(S i).card)≤2*Fintype.card J := by
    have eq (i : I) : (S i).card=∑ j,if j ∈ S i then 1 else 0 := by simp
    simp_rw [eq]; rw [sum_comm]; have bound j : (∑ i,if j ∈ S i then 1 else 0)≤2 := by
      simpa only [card_filter] using ends j
    simpa [mul_comm] using sum_le_sum (s:=(univ:Finset J)) (fun j _ => bound j)
  have local' i : (2:ℕ)≤(S i).card+(if i ∈ B then 1 else 0)+(if i ∈ A then 2 else 0) := by
    by_cases z : S i=∅ <;> by_cases o : (S i).card=1 <;> simp_all [A,B]
    have p:=card_pos.mpr (nonempty_iff_ne_empty.mpr z); omega
  have tally:=sum_le_sum (s:=(univ:Finset I)) (fun i _ => local' i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at tally
  have one : (∑ i,if i ∈ B then 1 else 0)=B.card := by simp
  have two : (∑ i,if i ∈ A then 2 else 0)=A.card*2 := by simp
  rw [one,two] at tally; change Fintype.card I*2≤(∑ i,(S i).card)+B.card+A.card*2 at tally
  omega

/-- **A path-size inventory of the bound's edge cost exists for every population of at least five.**
One may leave at most one isolated site and partition the other sites in
cyclic order into paths of at least three sites. On each path test each
internal adjacent pair once and leave the gaps untested. For every
population n at least five there is such a path-size inventory whose edge
cost is n minus the floor of (n plus two) over three. This cost meets the
preceding counting bound; the unused site need not be present in every
optimal inventory. The explicit separating ticket book is given below.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit tests. The
attaining path-size design is local. Proved here. -/
theorem paths (n : ℕ) (room : 5 ≤ n) : ∃ single : ℕ, ∃ blocks : List ℕ,
    single≤1 ∧ (∀ k ∈ blocks,3≤k) ∧ single+blocks.sum=n ∧
      (blocks.map (fun k => k-1)).sum=n-(n+2)/3 := by
  let t:=n/3; have eu:=Nat.div_add_mod n 3; have mod:=Nat.mod_lt n (by decide : 0<3)
  by_cases z : n%3=0
  · refine ⟨0,List.replicate t 3,by decide,by simp,?_,?_⟩ <;>
      simp [List.sum_replicate,t] <;> omega
  by_cases o : n%3=1
  · refine ⟨1,List.replicate t 3,by decide,by simp,?_,?_⟩ <;>
      simp [List.sum_replicate,t] <;> omega
  · refine ⟨1,4::List.replicate (t-1) 3,by decide,?_,?_,?_⟩ <;>
      simp [List.sum_replicate,t] <;> omega

/-- **An explicit sparse cyclic ticket book attains the single-site counting bound.**
Number n sites around a ring, with n at least five. Starting at zero, use
the two internal edges of each successive triple of sites. If there are two
sites left over, add the edge from the last full triple to the first leftover
site. Leave the closing edge unused. This uses exactly n minus the floor of
(n plus two) over three tickets. Every pair of different sites has different
incident selected-edge sets, so the site is identified from the ticket bits.
This is an actual set of edges, not only an inventory of possible path sizes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies nonadaptive tests.
The named sparse attaining design is local. Proved here. -/
theorem layout (n : ℕ) (room : 5 ≤ n) : ∃ E : Finset ℕ,
    (∀ i ∈ E, i+1<n) ∧ E.card=n-(n+2)/3 ∧
      Function.Injective (fun x : Fin n => E.filter (fun i => i=x.val ∨ i+1=x.val)) := by
  classical
  let t:=n/3; have div:=Nat.div_add_mod n 3; have rem:=Nat.mod_lt n (by decide : 0<3)
  let edge:=fun z : Fin t × Fin 2 => 3*z.1.val+z.2.val
  let B:=univ.image edge; let E:=if n%3=2 then insert (3*t-1) B else B
  have inj : Function.Injective edge := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq; change 3*i.val+a.val=3*j.val+b.val at eq
    have ai:=a.isLt; have bj:=b.isLt; exact Prod.ext (Fin.ext (by change i.val=j.val; omega))
      (Fin.ext (by change a.val=b.val; omega))
  have base e : e ∈ B ↔ e<3*t ∧ e%3<2 := by
    constructor
    · intro m; obtain ⟨⟨i,a⟩,_,rfl⟩:=mem_image.mp m; dsimp [edge]
      have hi:=i.isLt; have ha:=a.isLt; omega
    · rintro ⟨small,mod⟩; refine mem_image.mpr ⟨(⟨e/3,by omega⟩,⟨e%3,mod⟩),mem_univ _,?_⟩
      exact Nat.div_add_mod e 3
  have used e : e ∈ E ↔ (e<3*t ∧ e%3<2) ∨ (n%3=2 ∧ e+1=3*t) := by
    by_cases r : n%3=2 <;> simp [E,r,base,t]; omega
  have extra : 3*t-1 ∉ B := by rw [base]; dsimp [t]; omega
  have bc : B.card=t*2 := by simp [B,card_image_of_injective _ inj]
  refine ⟨E,?_,?_,?_⟩
  · intro e m; have h:=(used e).mp m; dsimp [t] at h; omega
  · dsimp [E]; split_ifs <;> simp [extra,bc,t] <;> omega
  · intro x y eq
    have local' (e : ℕ) : e ∈ E → ((e=x.val ∨ e+1=x.val) ↔ (e=y.val ∨ e+1=y.val)) := by
      intro m; have z:=congrArg (fun F : Finset ℕ => e ∈ F) eq; simpa [m] using z
    have a:=local' (x.val-1); have b:=local' x.val
    have c:=local' (y.val-1); have d:=local' y.val
    rw [used] at a b c d; dsimp [t] at a b c d; apply Fin.ext
    have px:=x.isLt; have py:=y.isLt; omega

end RingTickets
