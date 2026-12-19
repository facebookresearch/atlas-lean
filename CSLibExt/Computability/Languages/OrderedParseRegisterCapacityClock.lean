/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # An aligned capacity clock for the register orders of arbitrary ordered parses -/

@[expose] public section
namespace RegisterClock

/-- **A parse retains the supplied order of its terminal register demands.**
A terminal needs a natural number of registers in the order convention used
here. An ordered binary fork has exactly two children. There is no empty tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered full binary parses. The ranked leaves are local. Defined here. -/
inductive Parse where
  | tip (a : Nat)
  | fork (left right : Parse)

/-- **A parse reads its terminal demands from left to right.**
Concatenate the two child rows at a fork, without sorting or coalescing equal
demands. The resulting finite row is nonempty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered leaves. The demand row is local. Defined here. -/
def leaves : Parse → List Nat
  | .tip a => [a]
  | .fork a b => leaves a ++ leaves b

private def join (a b : Nat) := if a=b then a+1 else max a b

/-- **Equal child orders earn one extra register; unequal orders keep the larger one.**
This convention counts from the demands supplied at the leaves, which may be
zero and need not all be the same.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary forks. The variable-demand rank convention is local. Defined here. -/
def order : Parse → Nat
  | .tip a => a
  | .fork a b => if order a=order b then order a+1 else max (order a) (order b)

private def next (a c : Nat) := (c/2^a+1)*2^a

/-- **An aligned capacity counter rounds down before adding the next dyadic block.**
Scan a finite row of natural demands starting at a given natural counter. A
demand a removes the partial remainder at block width two to the power a, then
adds one complete block of this width. The empty row leaves the counter alone.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered rows. The capacity meter is local. Defined here. -/
def capacity (l : List Nat) (c : Nat) := l.foldl (fun n a => (n/2^a+1)*2^a) c

private theorem cat (l r : List Nat) (c : Nat) : capacity (l++r) c=capacity r (capacity l c) := by
  simp [capacity,List.foldl_append]

private theorem mono (l : List Nat) : Monotone (capacity l) := by
  induction l with
  | nil => exact monotone_id
  | cons a l ih =>
    intro x y le; apply ih
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right le) 1)

private theorem stepUp (a c : Nat) : c<next a c := by
  have p : 0<2^a := by positivity
  dsimp [next]; have m:=Nat.div_add_mod' c (2^a); have r:=Nat.mod_lt c p
  rw [add_mul,one_mul]; omega

private theorem double (a c : Nat) : next (a+1) c≤next a (next a c) := by
  let b:=2^a; have pos : 0<b := by dsimp [b]; positivity
  change (c/2^(a+1)+1)*2^(a+1)≤(((c/b+1)*b)/b+1)*b
  rw [pow_succ]; change (c/(b*2)+1)*(b*2)≤_; rw [←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ pos]
  calc _ = ((c/b/2+1)*2)*b := by ring
       _ ≤ _ := Nat.mul_le_mul_right b (by omega)

private theorem upper (t : Parse) (c : Nat) : next (order t) c≤capacity (leaves t) c := by
  induction t generalizing c with
  | tip a => exact le_rfl
  | fork t u lt ru =>
    let a:=order t; let b:=order u
    have reach:=le_trans ((stepUp a c).le) (lt c)
    rw [leaves,cat]; change next (join a b) c≤_
    have bound : next b (next a c) ≤ capacity (leaves u) (capacity (leaves t) c) := by
      exact (ru (next a c)).trans (mono _ (lt c))
    apply le_trans _ bound; dsimp only [join]; split_ifs with e
    · rw [e]; exact double ..
    · rcases le_total a b with le|le
      · rw [max_eq_right le]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_div_right (stepUp a c).le))
      · rw [max_eq_left le]; exact (stepUp ..).le

private theorem aligned (a k c : Nat) (le : a ≤ k) : next a (2^k+c)=2^k+next a c := by
  obtain ⟨h,eq⟩:=pow_dvd_pow 2 le; have pos : 0<2^a := by positivity
  dsimp [next]; rw [eq,Nat.mul_add_div pos]; ring

private theorem stays (a k c : Nat) (le : a ≤ k) (low : c < 2 ^ k) : next a c≤2^k := by
  obtain ⟨h,eq⟩:=pow_dvd_pow 2 le; rw [eq] at low ⊢; have pos : 0<2^a := by positivity
  have l : c/2^a<h := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [mul_comm] using low)
  simpa [next,mul_comm] using Nat.mul_le_mul_right (2^a) (Nat.succ_le_of_lt l)

private theorem translate (l : List Nat) (k c : Nat) (small : ∀ a ∈ l, a ≤ k) :
    capacity l (2^k+c)=2^k+capacity l c := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    change capacity l (next a (2^k+c))=_; rw [aligned a k c (small a (by simp))]
    exact ih _ (fun b m => small b (by simp [m]))

private theorem divide (l : List Nat) (k c : Nat) (low : c < 2 ^ k) (small : ∀ a ∈ l, a ≤ k)
    (high : 2 ^ k ≤ capacity l c) : ∃ p s,l=p++s ∧ capacity p c=2^k := by
  induction l generalizing c with
  | nil => exact False.elim (low.not_ge high)
  | cons a l ih =>
    have fit:=stays a k c (small a (by simp)) low
    rcases fit.eq_or_lt with e|e
    · exact ⟨[a],l,rfl,e⟩
    · obtain ⟨p,s,eq,cut⟩:=ih _ e (fun b m => small b (by simp [m])) high
      exact ⟨a::p,s,congrArg (a::·) eq,cut⟩

private def left (l : List Nat) (t : Parse) := l.foldr (fun a t => .fork (.tip a) t) t
private def right (l : List Nat) (t : Parse) := l.foldl (fun t a => .fork t (.tip a)) t

private theorem put (p s : List Nat) (t : Parse) :
    leaves (right s (left p t))=p++leaves t++s ∧ order t≤order (right s (left p t)) := by
  have L : leaves (left p t)=p++leaves t ∧ order t≤order (left p t) := by
    induction p with
    | nil => simp [left]
    | cons a p ih =>
      obtain ⟨e,bound⟩:=ih
      change leaves (.fork (.tip a) (left p t))=_ ∧ order t≤join a (order (left p t))
      refine ⟨by simp [leaves,e],?_⟩; dsimp [join]; split_ifs <;> omega
  have R (s : List Nat) (u : Parse) :
      leaves (right s u)=leaves u++s ∧ order u≤order (right s u) := by
    induction s generalizing u with
    | nil => simp [right]
    | cons a s ih =>
      obtain ⟨e,l⟩:=ih (.fork u (.tip a)); change leaves (right s (.fork u (.tip a)))=_ ∧ _
      rw [e]; simp only [leaves,List.append_assoc,List.singleton_append]; refine ⟨trivial,?_⟩
      exact le_trans (by change order u≤join (order u) a; dsimp [join]; split_ifs <;> omega) l
  obtain ⟨e,l⟩:=R s (left p t); exact ⟨by rw [e,L.1],L.2.trans l⟩

/-- **The capacity clock decides exactly which register thresholds can be reached.**
The finite ordered row of terminal demands is fixed, but every full binary
parenthesization of that row may be used. A natural threshold k is reachable
by some actual parse with register order at least k exactly when the clock,
started at zero, finishes at or above two to the power k. This includes the
empty row, which has no parse and does not reach even threshold zero. It is
not enough in general to sum the dyadic leaf weights without aligning them.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered full binary parses. The capacity criterion is local. Proved here. -/
theorem threshold (k : Nat) (l : List Nat) :
    (∃ t : Parse, leaves t=l ∧ k≤order t) ↔ 2^k ≤ capacity l 0 := by
  constructor
  · rintro ⟨t,rfl,lo⟩; have b:=upper t 0
    exact (Nat.pow_le_pow_right (by omega) lo).trans (by simpa [next] using b)
  · intro high; induction k generalizing l with
    | zero =>
      cases l with
      | nil => simp [capacity] at high
      | cons a l =>
        exact ⟨right l (.tip a),by simpa [left,leaves] using (put [] l (.tip a)).1,by omega⟩
    | succ k ih =>
      by_cases tall : ∃ a ∈ l,k+1≤a
      · obtain ⟨a,m,lo⟩:=tall; obtain ⟨p,s,rfl⟩:=List.mem_iff_append.mp m
        obtain ⟨e,ge⟩:=put p s (.tip a)
        exact ⟨_,by simpa [leaves] using e,lo.trans ge⟩
      · have small a (m : a ∈ l) : a≤k := by by_contra! no; exact tall ⟨a,m,no⟩
        rw [pow_succ] at high; have pos : 0<2^k := by positivity
        obtain ⟨p,s,eq,cut⟩:=divide l k 0 pos small (by omega); subst l
        have endAt:=translate s k 0 (fun a m => small a (List.mem_append_right p m))
        simp only [Nat.add_zero] at endAt; rw [cat,cut,endAt] at high
        obtain ⟨t,et,atLeast⟩:=ih p cut.ge; obtain ⟨u,eu,both⟩:=ih s (by omega)
        exact ⟨.fork t u,by simp [leaves,et,eu],by dsimp [order,join]; split_ifs <;> omega⟩

private theorem keep (p s : List Nat) (t : Parse)
    (lo : ∀ a ∈ p, a < order t) (hi : ∀ a ∈ s, a < order t) :
    order (right s (left p t)) = order t := by
  have a : order (left p t) = order t := by
    induction p with
    | nil => rfl
    | cons v p ih =>
      have e:=ih (fun a h => lo a (by simp [h])); have low:=lo v (by simp)
      change join v (order (left p t)) = _; rw [e]; simp [join,low.ne,max_eq_right low.le]
  have b (s : List Nat) (u : Parse) (equal : order u = order t) (small : ∀ a ∈ s,a < order t) :
      order (right s u) = order t := by
    induction s generalizing u with
    | nil => exact equal
    | cons v s ih =>
      apply ih (.fork u (.tip v)) _ (fun a h => small a (by simp [h]))
      have low:=small v (by simp); change join (order u) v = _
      simp [join,equal,Ne.symm low.ne,max_eq_left low.le]
  exact b _ _ a hi

private theorem peak (t : Parse) (x : Nat) : x ∈ leaves t → x ≤ order t := by
  induction t with
  | tip a => simp [leaves,order]; omega
  | fork t u a b =>
    intro h; rcases List.mem_append.mp h with l|r
    · have :=a l; change _ ≤ join (order t) (order u); dsimp [join]; split_ifs <;> omega
    · have :=b r; change _ ≤ join (order t) (order u); dsimp [join]; split_ifs <;> omega

private theorem countPeak (t : Parse) (M : Nat) (h : order t ≤ M) : (leaves t).count M ≤ 1 := by
  induction t with
  | tip a => simp [leaves,List.count_cons]; split_ifs <;> omega
  | fork t u a b =>
    change join (order t) (order u) ≤ M at h
    have l : order t ≤ M := by dsimp [join] at h; split_ifs at h <;> omega
    have r : order u ≤ M := by dsimp [join] at h; split_ifs at h <;> omega
    have both : order t < M ∨ order u < M := by dsimp [join] at h; split_ifs at h <;> omega
    rw [leaves,List.count_append]; rcases both with lt|lt
    · have m : M ∉ leaves t := fun h => lt.not_ge (peak t _ h)
      simpa [List.count_eq_zero.mpr m] using b r
    · have m : M ∉ leaves u := fun h => lt.not_ge (peak u _ h)
      simpa [List.count_eq_zero.mpr m] using a l

private theorem isolate (t : Parse) (k : Nat) (big : k ≤ order t) (small : ∀ a ∈ leaves t, a < k) :
    ∃ p s u,leaves t = p++leaves u++s ∧ order u = k := by
  by_cases eq : order t = k; · exact ⟨[],[],t,by simp,eq⟩
  induction t with
  | tip a => exact False.elim ((small a (by simp [leaves])).not_ge big)
  | fork t u lt ru =>
    have either : k ≤ order t ∨ k ≤ order u := by
      change k ≤ join (order t) (order u) at big; change join (order t) (order u) ≠ k at eq
      dsimp [join] at *; split_ifs at * <;> omega
    rcases either with l|r
    · have hyp (a) (h : a ∈ leaves t) : a < k := small a (List.mem_append_left _ h)
      by_cases e : order t = k; · exact ⟨[],leaves u,t,by simp [leaves],e⟩
      obtain ⟨p,s,v,d,vk⟩:=lt l hyp e
      exact ⟨p,s++leaves u,v,by simp [leaves,d,List.append_assoc],vk⟩
    · have hyp (a) (h : a ∈ leaves u) : a < k := small a (List.mem_append_right _ h)
      by_cases e : order u = k; · exact ⟨leaves t,[],u,by simp [leaves],e⟩
      obtain ⟨p,s,v,d,vk⟩:=ru r hyp e
      exact ⟨leaves t++p,s,v,by simp [leaves,d,List.append_assoc],vk⟩

/-- **Every admissible register order is attainable, with an exact test at the largest leaf.**
On a nonempty finite row of natural leaf demands let M be a largest entry.
A full binary parse in the original leaf order can have natural register order
exactly k if and only if k is at least M, its dyadic threshold fits the final
zero-start capacity, and, when k equals M, the maximum occurs only once.
Thus between the first attainable order and the greatest attainable one no
intermediate order is missing, including for repeated largest demands.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parses. The exact register band is local. Proved here. -/
theorem band (l : List Nat) (M k : Nat) (occurs : M ∈ l) (highest : ∀ a ∈ l, a ≤ M) :
    (∃ t : Parse, leaves t = l ∧ order t = k) ↔
      M ≤ k ∧ 2^k ≤ capacity l 0 ∧ (k = M → l.count M = 1) := by
  constructor
  · rintro ⟨t,rfl,rfl⟩; refine ⟨peak t _ occurs,(threshold ..).mp ⟨t,rfl,le_rfl⟩,?_⟩
    intro eq; have lo:=List.count_pos_iff.mpr occurs; have hi:=countPeak t M eq.le; omega
  · rintro ⟨lo,room,extreme⟩; by_cases eq : k = M
    · subst k; obtain ⟨p,s,rfl⟩:=List.mem_iff_append.mp occurs
      have unique:=extreme rfl; simp only [List.count_append,List.count_cons_self] at unique
      have lp : ∀ a ∈ p,a < M := by
        intro a h; have le:=highest a (List.mem_append_left _ h)
        by_contra! nope; have eq : a = M := by omega
        subst a; have :=List.count_pos_iff.mpr h; omega
      have rp : ∀ a ∈ s,a < M := by
        intro a h; have le:=highest a (List.mem_append_right p (List.mem_cons_of_mem _ h))
        by_contra! nope; have eq : a = M := by omega
        subst a; have :=List.count_pos_iff.mpr h; omega
      exact ⟨_,by simpa [leaves] using (put p s (.tip M)).1,keep p s (.tip M) lp rp⟩
    · obtain ⟨t,rfl,big⟩:=(threshold k l).2 room
      have small a (m : a ∈ leaves t) : a < k := by have :=highest a m; omega
      obtain ⟨p,s,u,row,ord⟩:=isolate t k big small
      rw [row] at small; have a v (m : v ∈ p) : v < order u := by
        rw [ord]; exact small v (by simp [m])
      have b v (m : v ∈ s) : v < order u := by rw [ord]; exact small v (by simp [m])
      exact ⟨_,(put p s u).1.trans row.symm,(keep p s u a b).trans ord⟩

end RegisterClock
