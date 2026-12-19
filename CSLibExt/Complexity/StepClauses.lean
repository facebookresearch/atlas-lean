/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A direct CNF for one nondeterministic configuration edge

Head position is stored as a prefix of ones with two endpoint conditions. Its sole falling edge
identifies the scanned cell. At that cell one of two entire instructions must match; checking
state, write and movement independently would allow spurious mixed transitions.
-/

@[expose] public section
namespace Cslib.Complexity.StepClauses
open Cslib.Logic.LegacyPL
private abbrev Lit := ℕ × Bool

/-- **A binary branching local transition table.**
For each control state and read bit provide at most two instructions. A present instruction
contains the next state, replacement bit and direction (none stays, false moves left, true
moves right). Missing instructions produce no edge. Tape ends clamp head motion.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The fixed finite transition directory is specified here. -/
abbrev Table (q : ℕ) := Fin q → Bool → Bool → Option (Fin q × Bool × Option Bool)

/-- **A physical configuration in a window of $s$ binary cells.**
The fields are the finite control state, the single head position, and the tape contents.
The input is already in the window. No constant-time lookup into an unbounded external input
is assumed, and local adjacency does not test reachability from a designated initial state.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The bounded binary-tape configuration layout is specified here. -/
abbrev Cfg (q s : ℕ) := Fin q × Fin s × (Fin s → Bool)
private def dest {s} (i : Fin s) : Option Bool → Fin s
  | none => i | some false => ⟨i.val-1,by omega⟩ | some true => ⟨min (s-1) (i.val+1),by omega⟩

/-- **One permitted rewrite and head movement.**
Choose an enabled branch of the transition table, write only the scanned cell, move its head,
and enter the specified next state. The same branch determines all three results.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes directed one-step adjacency. The particular one-tape step relation is
defined here. -/
@[no_expose] def Edge {q s} (M : Table q) (c d : Cfg q s) := ∃ b u a dir,
  M c.1 (c.2.2 c.2.1) b = some (u,a,dir) ∧ d.1 = u ∧ d.2.1 = dest c.2.1 dir ∧
    d.2.2 = Function.update c.2.2 c.2.1 a
private def origin (q s : ℕ) (side : Bool) := if side then q+2*s+1 else 0
private def stateId (q s : ℕ) (side : Bool) (u : Fin q) := origin q s side+u.val
private def mark (q s : ℕ) (side : Bool) (i : ℕ) := origin q s side+q+i
private def dataId (q s : ℕ) (side : Bool) (i : Fin s) := origin q s side+q+s+1+i.val

/-- **Read one of the two configuration blocks of a Boolean assignment.**
Within each block, control is one-hot, the head is a decreasing unary prefix (including the
true and false sentinels), and each tape cell occupies one bit. This relation specifies the
values of *all* fields rather than assuming the input strings are well formed.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The two-block layout and malformed-input conventions are specified here. -/
@[no_expose] def Reads {q s} (v : ℕ → Bool) (side : Bool) (c : Cfg q s) : Prop :=
  (∀ u, v (stateId q s side u) = decide (u = c.1)) ∧
    (∀ i ≤ s, v (mark q s side i) = decide (i ≤ c.2.1.val)) ∧
    (∀ i, v (dataId q s side i) = c.2.2 i)
private def all {α} (xs : List α) (f : α → CNF) := xs.flatMap f
private def sat (v : ℕ → Bool) (F : CNF) := F.all fun c => c.any fun (x,b) => v x == b
private theorem all_ok {α} (xs : List α) (f : α → CNF) (v : ℕ → Bool) :
    sat v (all xs f) = true ↔ ∀ a ∈ xs, sat v (f a) = true := by
  simp [sat,all,List.all_eq_true]
private theorem sat_app (v : ℕ → Bool) (F G : CNF) :
    sat v (F++G) = true ↔ sat v F = true ∧ sat v G = true := by
  simp [sat]
private def shape (q s : ℕ) (side : Bool) : CNF :=
  let st := stateId q s side; let h := mark q s side; let qs := List.finRange q
  [[(h 0,true)],[(h s,false)],qs.map fun u => (st u,true)] ++
    all qs (fun u => all qs fun w => if u = w then [] else [[(st u,false),(st w,false)]]) ++
    all (List.finRange s) fun i => [[(h i.val,true),(h (i.val+1),false)]]
private theorem prefix_exists (h : ℕ → Bool) (s : ℕ) (a : h 0 = true) (b : h s = false)
    (d : ∀ i < s, h (i + 1) = true → h i = true) :
    ∃ p : Fin s, ∀ i ≤ s, h i = decide (i ≤ p.val) := by
  induction s with
  | zero => simp_all
  | succ s ih => cases e : h s with
    | true => refine ⟨⟨s,by omega⟩,fun i hi => ?_⟩
              by_cases l : i ≤ s
              · have down (j : ℕ) (hj : j ≤ s) : h (s-j) = true := by
                  induction j with
                  | zero => simpa using e
                  | succ j ih => have f := ih (by omega); apply d _ (by omega)
                                 rwa [show s-(j+1)+1 = s-j by omega]
                have eq := down (s-i) (by omega); simpa [show s-(s-i) = i by omega,l] using eq
              · have eq : i = s+1 := by omega
                subst i; simp [b]
    | false => obtain ⟨p,hp⟩ := ih e (fun j hj => d j (by omega))
               refine ⟨p.castSucc,fun i hi => ?_⟩; by_cases le : i ≤ s
               · exact hp i le
               · have eq : i = s+1 := by omega
                 subst i; simp [b]; omega
private theorem shape_ok (q s : ℕ) (side : Bool) (v : ℕ → Bool) :
    sat v (shape q s side) = true ↔ ∃ c : Cfg q s, Reads v side c := by
  let st := stateId q s side; let h := mark q s side
  have spec : sat v (shape q s side) = true ↔ v (h 0) = true ∧ v (h s) = false ∧
      (∃ u, v (st u) = true) ∧ (∀ u w, u ≠ w → v (st u) = true → v (st w) = false) ∧
      ∀ i : Fin s, v (h (i.val+1)) = true → v (h i.val) = true := by
    have pair (u w : Fin q) : sat v (if u = w then [] else [[(st u,false),(st w,false)]]) = true ↔
        u ≠ w → v (st u) = true → v (st w) = false := by
      by_cases eq : u = w <;> cases hv : v (st u) <;> simp [eq,sat,hv]
    have near (i : Fin s) : sat v [[(h i.val,true),(h (i.val+1),false)]] = true ↔
        v (h (i.val+1)) = true → v (h i.val) = true := by cases hv : v (h i.val) <;> simp [sat,hv]
    dsimp only [st,h] at pair near
    simp only [shape,sat_app,all_ok,List.mem_finRange,forall_const,pair,near]
    simp [sat,List.any_map,List.any_eq_true,h,st,and_assoc]
  rw [spec]; constructor
  · rintro ⟨l,r,⟨u,yes⟩,uniq,down⟩
    obtain ⟨p,hp⟩ := prefix_exists (v ∘ h) s l r (fun i hi => down ⟨i,hi⟩)
    refine ⟨(u,p,fun i => v (dataId q s side i)),fun w => ?_,hp,fun _ => rfl⟩
    by_cases eq : w = u
    · simpa [eq] using yes
    · simpa [eq] using uniq u w (Ne.symm eq) yes
  · rintro ⟨⟨u,p,t⟩,hs,hp,_⟩
    refine ⟨by simp [h,hp],by simp [h,hp],⟨u,by simp [st,hs]⟩,?_,?_⟩
    · intro a b ne ha; simp [st,hs] at ha ⊢; grind
    · intro i hi; simp [h,hp,i.isLt.le,show i.val+1 ≤ s by omega] at hi ⊢; omega
private def req {q s} (i : Fin s) : Option (Fin q × Bool × Option Bool) → List (Option Lit)
  | none => [none]
  | some (u,a,dir) =>
    let j := (dest i dir).val
    [some (stateId q s true u,true),some (dataId q s true i,a),
                        some (mark q s true j,true),some (mark q s true (j+1),false)]
private def combine (guard : List Lit) (l r : List (Option Lit)) : CNF :=
  all l fun a => all r fun b => [guard ++ a.toList ++ b.toList]
private def atHead {q s} (M : Table q) (i : Fin s) (u : Fin q) (a : Bool) :=
  combine [(mark q s false i.val,false),(mark q s false (i.val+1),true),
    (stateId q s false u,false),(dataId q s false i,!a)]
    (req i (M u a false)) (req i (M u a true))
private def keep {q s : ℕ} (i : Fin s) (a : Bool) : CNF :=
  let old := dataId q s false i; let new := dataId q s true i
  [[(mark q s false i.val,true),(old,!a),(new,a)],
   [(mark q s false (i.val+1),false),(old,!a),(new,a)]]
private def cellChecks {q s} (M : Table q) (i : Fin s) := all [false,true] fun a =>
  keep (q := q) i a ++ all (List.finRange q) fun u => atHead M i u a

/-- **Compile a Boolean CNF for one directed configuration step.**
Each old head cell guards a disjunction of two whole successor instructions. Distribute the
two constant-width conjunctions before emitting clauses. Outside the head, two clauses per
symbol enforce that the bit is unchanged. Unary endpoint and monotonicity clauses enforce
one head without pairwise tests between all tape positions. No branch-choice variable or
intermediate tableau is introduced.

Source: Arora–Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2) and its proof sketch,
pp. 77–78, <https://theory.cs.princeton.edu/complexity/book.pdf>. The formula here is for the
single bounded binary tape above; it makes no claim for an arbitrary external input lookup. -/
@[no_expose] def compile {q} (M : Table q) (s : ℕ) : CNF :=
  shape q s false ++ shape q s true ++ all (List.finRange s) (cellChecks M)
private def holds (v : ℕ → Bool) (l : Lit) : Prop := v l.1 = l.2
private def opt (v : ℕ → Bool) (l : Option Lit) : Prop := ∃ a, l = some a ∧ holds v a
private theorem combine_ok (v : ℕ → Bool) (g : List Lit) (l r : List (Option Lit)) :
    sat v (combine g l r) = true ↔ (∃ a ∈ g, holds v a) ∨
      (∀ a ∈ l, opt v a) ∨ (∀ b ∈ r, opt v b) := by
  simp only [combine,all_ok]; simp [sat,List.any_eq_true,holds,opt]; grind
private def action {q s} (_c d : Cfg q s) (i : Fin s) (o : Option (Fin q × Bool × Option Bool)) :=
  ∃ u a dir, o = some (u,a,dir) ∧ d.1 = u ∧ d.2.2 i = a ∧ d.2.1 = dest i dir
private theorem req_ok {q s} (v : ℕ → Bool) (c d : Cfg q s) (hd : Reads v true d) (i : Fin s)
    (o : Option (Fin q × Bool × Option Bool)) : (∀ a ∈ req i o, opt v a) ↔ action c d i o := by
  rcases o with _ | ⟨u,a,dir⟩
  · simp [req,opt,action]
  · let j := dest i dir
    have h1 := hd.2.1 j.val j.isLt.le; have h2 := hd.2.1 (j.val+1) j.isLt
    simp [req,action,opt,holds,hd.1,hd.2.2,←show j = dest i dir from rfl,h1,h2]; grind [Fin.ext_iff]
private theorem local_ok {q s} (M : Table q) (v : ℕ → Bool) (c d : Cfg q s)
    (hc : Reads v false c) (hd : Reads v true d) (i : Fin s) :
    sat v (cellChecks M i) = true ↔
      (i ≠ c.2.1 → d.2.2 i = c.2.2 i) ∧
      (i = c.2.1 → ∃ b, action c d i (M c.1 (c.2.2 i) b)) := by
  have h1 := hc.2.1 i.val i.isLt.le; have h2 := hc.2.1 (i.val+1) i.isLt
  have guard (a : Bool) (u : Fin q) : sat v (atHead M i u a) = true ↔
      (i = c.2.1 ∧ u = c.1 ∧ a = c.2.2 i → ∃ b, action c d i (M u a b)) := by
    rw [atHead,combine_ok,req_ok v c d hd,req_ok v c d hd]
    simp [holds,h1,h2,hc.1,hc.2.2,Bool.exists_bool]; grind [Fin.ext_iff]
  have rest (a : Bool) : sat v (keep (q := q) i a) = true ↔
      (i ≠ c.2.1 → c.2.2 i = a → d.2.2 i = a) := by
    simp [keep,sat,h1,h2,hc.2.2,hd.2.2,Bool.or_eq_true]; grind [Fin.ext_iff]
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  simp only [cellChecks,all_ok,sat_app,guard,List.mem_finRange,mem,forall_const,rest]
  constructor
  · intro tests; exact ⟨fun ne => (tests _).1 ne rfl,fun eq => (tests _).2 _ ⟨eq,rfl,rfl⟩⟩
  · rintro ⟨same,step⟩ a; refine ⟨fun ne eq => (same ne).trans eq,?_⟩
    rintro u ⟨eq,rfl,rfl⟩; exact step eq
private theorem edge_iff {q s} (M : Table q) (c d : Cfg q s) : Edge M c d ↔
    ∀ i : Fin s, (i ≠ c.2.1 → d.2.2 i = c.2.2 i) ∧
      (i = c.2.1 → ∃ b, action c d i (M c.1 (c.2.2 i) b)) := by
  constructor
  · rintro ⟨b,u,a,dir,h,hu,hi,ht⟩ i; refine ⟨fun ne => by simp [ht,ne],?_⟩
    rintro rfl; exact ⟨b,u,a,dir,h,hu,by simp [ht],hi⟩
  · intro h; obtain ⟨b,u,a,dir,ho,hu,ha,hi⟩ := (h c.2.1).2 rfl
    refine ⟨b,u,a,dir,ho,hu,hi,?_⟩; funext i; by_cases eq : i = c.2.1
    · simpa [eq] using ha
    · simpa [eq] using (h i).1 eq

/-- **Exact one-step test on arbitrary assignments to the two configuration blocks.**
The compiled clauses hold iff both blocks describe physical configurations and one enabled
instruction takes the old configuration to the new one. A halted state has no successor;
malformed control or head fields never pass, even if the tape suffix happens to be unchanged.

Source: Arora–Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Only one bounded local step is tested. -/
theorem compile_iff {q s} (M : Table q) (v : ℕ → Bool) : (compile M s).Satisfies v ↔
    ∃ c d : Cfg q s, Reads v false c ∧ Reads v true d ∧ Edge M c d := by
  have sem : (compile M s).Satisfies v ↔ sat v (compile M s) = true := by
    simp [sat,CNF.Satisfies,CNFClause.Satisfies,List.all_eq_true,List.any_eq_true]
  rw [sem]; simp only [compile,sat_app,shape_ok,all_ok,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨⟨⟨c,hc⟩,⟨d,hd⟩⟩,p⟩
    exact ⟨c,d,hc,hd,(edge_iff ..).mpr fun i => (local_ok M v c d hc hd i).mp (p i)⟩
  · rintro ⟨c,d,hc,hd,edge⟩
    exact ⟨⟨⟨c,hc⟩,⟨d,hd⟩⟩,fun i => (local_ok M v c d hc hd i).mpr ((edge_iff ..).mp edge i)⟩

private def weight (f : CNF) : ℕ := (f.map (fun c => c.length+1)).sum
private theorem w_app (f g : CNF) : weight (f++g) = weight f + weight g := by simp [weight]
private theorem w_all {A} (xs : List A) (f : A → CNF) (B : ℕ)
    (h : ∀ a ∈ xs, weight (f a) ≤ B) : weight (all xs f) ≤ xs.length*B := by
  induction xs with
  | nil => simp [all,weight]
  | cons a l ih => have one := h a (by simp); have tail := ih (fun u hu => h u (by simp [hu]))
                   change weight (f a ++ all l f) ≤ _
                   rw [w_app,List.length_cons,Nat.succ_mul]; omega
private theorem w_shape (q s : ℕ) (side : Bool) : weight (shape q s side) ≤ 5+q+3*q*q+3*s := by
  let st := stateId q s side; let h := mark q s side; let qs := List.finRange q
  have p (u : Fin q) := w_all qs (fun w => if u = w then [] else [[(st u,false),(st w,false)]]) 3
    (fun w _ => by split_ifs <;> simp [weight])
  have pairs := w_all qs _ (q*3) (fun u _ => by simpa [qs] using p u)
  have edges := w_all (List.finRange s) (fun i => [[(h i.val,true),(h (i.val+1),false)]]) 3
    (fun i _ => le_rfl)
  simp only [shape,w_app]; simp [qs] at pairs; simp only [List.length_finRange] at edges
  have init : weight [[(h 0,true)],[(h s,false)],qs.map fun u => (st u,true)] = 5+q := by
    simp [weight,qs]; omega
  change weight _ + _ + _ ≤ _; rw [init]; nlinarith only [pairs,edges]
private theorem req_length {q s} (i : Fin s) (o : Option (Fin q × Bool × Option Bool)) :
    (req i o).length ≤ 4 := by rcases o with _ | ⟨a,b,d⟩ <;> simp [req]
private theorem w_head {q s} (M : Table q) (i : Fin s) (u : Fin q) (a : Bool) :
    weight (atHead M i u a) ≤ 112 := by
  let g : List Lit := [(mark q s false i.val,false),(mark q s false (i.val+1),true),
    (stateId q s false u,false),(dataId q s false i,!a)]
  let l := req i (M u a false); let r := req i (M u a true)
  have lenL : l.length ≤ 4 := req_length ..; have lenR : r.length ≤ 4 := req_length ..
  have rows (v : Option Lit) := w_all r (fun w => [g++v.toList++w.toList]) 7
    (fun w _ => by cases v <;> cases w <;> simp [weight,g])
  have sum := w_all l _ (4*7) (fun v _ => (rows v).trans (Nat.mul_le_mul_right 7 lenR))
  exact sum.trans (Nat.mul_le_mul_right _ lenL)
private theorem w_cell {q s} (M : Table q) (i : Fin s) : weight (cellChecks M i) ≤ 2*(8+112*q) := by
  apply w_all [false,true]; intro a _; rw [w_app]
  have cap := w_all (List.finRange q) _ 112 (fun u _ => w_head M i u a)
  have eq : weight (keep (q := q) i a) = 8 := rfl
  rw [eq]; simpa [Nat.mul_comm] using Nat.add_le_add_left cap 8

/-- **Linear size of the direct configuration-edge CNF.**
Counting one token per clause plus one per literal, the formula uses at most
$2(5+q+3q^2+3s)+2s(8+112q)$ tokens. Thus the bound is linear in the tape window for a fixed
machine. This counts literal occurrences, not the binary lengths of their numerical addresses.
The cost of distributing a binary nondeterministic choice is bounded independently of $s$.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states a linear size bound. The clause and literal counts are for this
representation. -/
theorem linear_size {q} (M : Table q) (s : ℕ) :
    ((compile M s).map (fun c => c.length+1)).sum ≤ 2*(5+q+3*q*q+3*s)+2*s*(8+112*q) := by
  change weight (compile M s) ≤ _; rw [compile,w_app,w_app]
  have h := w_all (List.finRange s) _ _ (fun i _ => w_cell M i)
  simp only [List.length_finRange] at h
  nlinarith only [w_shape q s false,w_shape q s true,h]

private def slot {q s} (c : Cfg q s) (j : ℕ) : Bool :=
  if j < q then decide (j = c.1.val) else if j < q+s+1 then decide (j-q ≤ c.2.1.val)
  else if h : j-(q+s+1) < s then c.2.2 ⟨j-(q+s+1),h⟩ else false

/-- **Lay out an old and a new configuration on precisely two blocks of input bits.**
Order each block by control indicators, head-prefix bits and work cells. All addresses after
the two blocks may be ignored; this assignment uses false there. Hence every physical pair
has an encoding and can be passed directly to the emitted CNF.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The literal indices for the two tape configurations are specified here. -/
@[no_expose] def pairBits {q s} (c d : Cfg q s) (j : ℕ) : Bool :=
  let width := q+2*s+1
  if j < width then slot c j else slot d (j-width)
private theorem reads_slot {q s} (c : Cfg q s) : Reads (slot c) false c := by
  refine ⟨fun u => ?_,fun i hi => ?_,fun i => ?_⟩
  · simp [slot,stateId,origin,u.isLt,Fin.ext_iff]
  · simp [slot,mark,origin,show ¬q+i < q by omega,show q+i < q+s+1 by omega]
  · simp [slot,dataId,origin,show ¬q+s+1+i.val < q by omega,i.isLt]
private theorem read_pair {q s} (c d : Cfg q s) :
    Reads (pairBits c d) false c ∧ Reads (pairBits c d) true d := by
  have getL (a : ℕ) (h : a < q+2*s+1) : pairBits c d a = slot c a := by simp [pairBits,h]
  have getR (a : ℕ) : pairBits c d (q+2*s+1+a) = slot d a := by simp [pairBits]
  have l := reads_slot c; have r := reads_slot d
  simp only [Reads,stateId,dataId,mark,origin,Bool.false_eq_true,ite_false,ite_true,
    Nat.zero_add] at *
  constructor
  · exact ⟨fun u => (getL _ (by omega)).trans (l.1 u),
      fun i h => (getL _ (by omega)).trans (l.2.1 _ h),
      fun i => (getL _ (by have := i.isLt; omega)).trans (l.2.2 i)⟩
  · refine ⟨fun u => (getR _).trans (r.1 u),fun i hi => ?_,fun i => ?_⟩
    · simpa only [Nat.add_assoc] using (getR _).trans (r.2.1 i hi)
    · simpa only [Nat.add_assoc] using (getR _).trans (r.2.2 i)
private theorem read_inj {q s} (v : ℕ → Bool) (b : Bool) (c d : Cfg q s)
    (hc : Reads v b c) (hd : Reads v b d) : c = d := by
  have state := (hc.1 c.1).symm.trans (hd.1 c.1)
  have f := (hc.2.1 c.2.1.val c.2.1.isLt.le).symm.trans (hd.2.1 _ c.2.1.isLt.le)
  have g := (hd.2.1 d.2.1.val d.2.1.isLt.le).symm.trans (hc.2.1 _ d.2.1.isLt.le)
  have cells (i) := (hc.2.2 i).symm.trans (hd.2.2 i)
  exact Prod.ext (by simpa using state) (Prod.ext (Fin.ext (by simp_all; omega)) (funext cells))

/-- **The formula on an encoded physical pair agrees with the machine transition relation.**
No additional Boolean variables must be guessed or existentially projected away: simply evaluate
at the bits of the supplied pair. A disabled branch cannot witness an edge.

Source: Arora and Barak, joint 8 January 2007 draft, §4.1, Claim 4.4(2), pp. 77–78,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the encoded one-step equivalence for the bounded binary tape. -/
theorem encoded_iff {q s} (M : Table q) (c d : Cfg q s) :
    (compile M s).Satisfies (pairBits c d) ↔ Edge M c d := by
  rw [compile_iff]; obtain ⟨l,r⟩ := read_pair c d
  constructor
  · rintro ⟨c',d',hc,hd,edge⟩; rwa [read_inj _ _ _ _ hc l,read_inj _ _ _ _ hd r] at edge
  · exact fun edge => ⟨c,d,l,r,edge⟩

private theorem dest_val {s} (i : Fin s) (dir : Option Bool) : (dest i dir).val =
    dir.elim i.val fun r => if r then min (s-1) (i.val+1) else i.val-1 := by
  rcases dir with _ | _ | _ <;> rfl

/-- **Branch-level characterization of a configuration edge.**
`Edge M c d` holds iff, for some choice bit $b$, the table entry `M c.1 (c.2.2 c.2.1) b` at the
old state and scanned bit is an instruction `some (u,a,dir)` such that the new state is $u$, the
new tape is the old tape with only the scanned cell overwritten by $a$, and the new head position
is the old one $h$ when `dir = none`, $h-1$ (truncated at $0$) when `dir = some false`, and
$\min(s-1,h+1)$ when `dir = some true`. -/
theorem edge_iff_branch {q s} (M : Table q) (c d : Cfg q s) : Edge M c d ↔
    ∃ b u a dir, M c.1 (c.2.2 c.2.1) b = some (u,a,dir) ∧ d.1 = u ∧
      d.2.1.val = (dir.elim c.2.1.val fun r =>
        if r then min (s-1) (c.2.1.val+1) else c.2.1.val-1) ∧
      d.2.2 = Function.update c.2.2 c.2.1 a := by
  simp only [Edge,Fin.ext_iff,dest_val]

/-- **Bit-level specification of the old configuration block.**
`Reads v false c` holds iff bits $0,\dots,q-1$ are the one-hot indicator of the state `c.1`,
bit $q+i$ is true exactly when $i \le$ `c.2.1` for every $i \le s$, and bit $q+s+1+i$ equals
tape cell $i$ for every $i < s$. -/
theorem reads_false_iff {q s} (v : ℕ → Bool) (c : Cfg q s) : Reads v false c ↔
    (∀ u : Fin q, v u.val = decide (u = c.1)) ∧
      (∀ i ≤ s, v (q+i) = decide (i ≤ c.2.1.val)) ∧
      (∀ i : Fin s, v (q+s+1+i.val) = c.2.2 i) := by
  simp [Reads,stateId,mark,dataId,origin]

/-- **Bit-level specification of the new configuration block.**
With offset $o = q+2s+1$, `Reads v true d` holds iff bits $o,\dots,o+q-1$ are the one-hot
indicator of the state `d.1`, bit $o+q+i$ is true exactly when $i \le$ `d.2.1` for every
$i \le s$, and bit $o+q+s+1+i$ equals tape cell $i$ for every $i < s$. -/
theorem reads_true_iff {q s} (v : ℕ → Bool) (d : Cfg q s) : Reads v true d ↔
    (∀ u : Fin q, v (q+2*s+1+u.val) = decide (u = d.1)) ∧
      (∀ i ≤ s, v (q+2*s+1+q+i) = decide (i ≤ d.2.1.val)) ∧
      (∀ i : Fin s, v (q+2*s+1+q+s+1+i.val) = d.2.2 i) := by
  simp [Reads,stateId,mark,dataId,origin]

/-- **Readback of the two configurations encoded by `pairBits`.**
For configurations $c,d$ and any $c',d'$, the old block of `pairBits c d` reads as $c'$ iff
$c' = c$, and its new block reads as $d'$ iff $d' = d$. -/
theorem reads_pairBits_iff {q s} (c d c' d' : Cfg q s) :
    (Reads (pairBits c d) false c' ↔ c' = c) ∧ (Reads (pairBits c d) true d' ↔ d' = d) := by
  obtain ⟨l,r⟩ := read_pair c d
  exact ⟨⟨fun h => read_inj _ _ _ _ h l,fun h => h ▸ l⟩,
    ⟨fun h => read_inj _ _ _ _ h r,fun h => h ▸ r⟩⟩

end Cslib.Complexity.StepClauses
