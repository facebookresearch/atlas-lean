/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Common reports after one block deletion in each word -/

@[expose] public section
namespace BurstCore

/-- **Skip a contiguous window and retain the indexed letters on both sides.**
Only the first $n+k$ input positions are used, and a legal cut starts between
zero and $n$ inclusive.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The fixed-burst observation is local. Defined here. -/
def cut {A : Type*} (n k : Nat) (w : Nat → A) (s : Nat) (i : Fin n) :=
  if i.val<s then w i.val else w (i.val+k)

/-- **The common deletion fiber is a sliding synchronized core or two endpoint candidates.**
Let $P$ be the length of the common prefix, capped at the output length, and
$Q$ the earliest output cut after which the shifted suffixes agree. If $Q≤P$,
all common outputs arise by deleting at the same cut between $Q$ and $P$. If
$P<Q$, the only possibilities delete first at $P$ in one word and last at $Q$
in the other; the two possible orders must be tested separately. These are
statements about distinct outputs, not counts of pairs of deletion positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
words and their indexed positions. The common-burst fiber is local. Proved here. -/
theorem core {A : Type*} (n k P Q : Nat) (u v : Nat → A) (pn : P ≤ n) (qn : Q ≤ n)
    (left : ∀ s ≤ n, (∀ j < s, u j = v j) ↔ s ≤ P)
    (right : ∀ s ≤ n, (∀ j, s ≤ j → j < n → u (j + k) = v (j + k)) ↔ Q ≤ s) (w : Fin n → A) :
    (∃ s≤n,∃ t≤n,cut n k u s=w ∧ cut n k v t=w) ↔
      if Q≤P then ∃ m,Q≤m ∧ m≤P ∧ cut n k u m=w else
        (cut n k u P=w ∧ cut n k v Q=w) ∨ (cut n k u Q=w ∧ cut n k v P=w) := by
  have sync m (a : Q≤m) (b : m≤P) : cut n k u m=cut n k v m := by
    funext i; dsimp [cut]; split_ifs with h
    · exact (left m (by omega)).2 b _ h
    · exact (right m (by omega)).2 a _ (by omega) i.isLt
  have ordered (a b : Nat → A) (s t : Nat) (st : s≤t) (tn : t≤n)
      (pre : ∀ z≤n,(∀ j<z,a j=b j) ↔ z≤P)
      (suf : ∀ z≤n,(∀ j,z≤j → j<n → a (j+k)=b (j+k)) ↔ Q≤z)
      (ha : cut n k a s=w) (hb : cut n k b t=w) :
      (Q≤P → ∃ m,Q≤m ∧ m≤P ∧ cut n k a m=w) ∧
      (P<Q → cut n k a P=w ∧ cut n k b Q=w) := by
    have eq z (zn : z<n) := congrFun (ha.trans hb.symm) (⟨z,zn⟩ : Fin n)
    have sp : s≤P := (pre _ (by omega)).1 (by
      intro j h; simpa [cut,h,show j<t by omega] using eq j (by omega))
    have qt : Q≤t := (suf _ tn).1 (by
      intro j h jn; simpa [cut,show ¬j<s by omega,show ¬j<t by omega] using eq j jn)
    have reach m (sm : s≤m) (mp : m≤P) (mt : m≤t) : cut n k a m=w := by
      rw [←ha]; funext i; by_cases h : i.val<s; · simp [cut,h,show i.val<m by omega]
      by_cases f : i.val<m
      · have same := (pre P pn).2 le_rfl i.val (by omega)
        have cross := eq i.val i.isLt; simp [cut,h,show i.val<t by omega] at cross
        simp [cut,h,f,same,cross]
      · simp [cut,h,f]
    constructor
    · intro qp; exact ⟨max Q s,by omega,by omega,reach _ (by omega) (by omega) (by omega)⟩
    · intro pq; refine ⟨reach P sp le_rfl (by omega),?_⟩; rw [←hb]; funext i
      by_cases f : i.val<Q; · simp [cut,f,show i.val<t by omega]
      by_cases h : i.val<t
      · have same := (suf Q qn).2 le_rfl i.val (by omega) i.isLt
        have cross := eq i.val i.isLt; simp [cut,h,show ¬i.val<s by omega] at cross
        simp [cut,h,f,←same,cross]
      · simp [cut,h,f]
  constructor
  · rintro ⟨s,sn,t,tn,hu,hv⟩; rcases le_total s t with st|ts
    · have h := ordered u v s t st tn left right hu hv; split_ifs with a
      · exact h.1 a
      · exact Or.inl (h.2 (by omega))
    · have l z (h : z≤n) : (∀ j<z,v j=u j) ↔ z≤P := by
        constructor
        · intro e; exact (left z h).1 (fun j l => (e j l).symm)
        · intro e j l; exact ((left z h).2 e j l).symm
      have r z (h : z≤n) : (∀ j,z≤j → j<n → v (j+k)=u (j+k)) ↔ Q≤z := by
        constructor <;> intro a
        · exact (right z h).1 (fun j l h => (a j l h).symm)
        · exact fun j l jn => ((right z h).2 a j l jn).symm
      have h := ordered v u t s ts sn l r hv hu; split_ifs with a
      · obtain ⟨m,l,r,eq⟩ := h.1 a; exact ⟨m,l,r,(sync m l r).trans eq⟩
      · exact Or.inr (h.2 (by omega)).symm
  · split_ifs with qp
    · rintro ⟨m,l,r,e⟩; exact ⟨m,by omega,m,by omega,e,(sync m l r).symm.trans e⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨P,pn,Q,qn,a,b⟩
      · exact ⟨Q,qn,P,pn,a,b⟩

/-- **The common burst-deletion fiber can contain at least the burst width many words.**
For every positive width, two binary inputs differing in just one letter have
that many distinct common shortened outputs. The two-candidate bound from a
one-letter deletion cannot hold at arbitrary width.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary strings. The growing common family is local. Proved here. -/
theorem many (k : Nat) (hk : 0 < k) : ∃ u v : Nat → Bool, (∃ j<2*k,u j≠v j) ∧
    ∃ w : Fin k → (Fin k → Bool),Function.Injective w ∧ ∀ m,cut k k u m.val=w m ∧
      cut k k v m.val=w m := by
  let u := fun j : Nat => decide (k≤j)
  let v := fun j : Nat => decide (k≤j+1)
  let w := fun m i : Fin k => decide (m.val ≤ i.val)
  refine ⟨u,v,⟨k-1,by omega,by simp [u,v]; omega⟩,w,?_,?_⟩
  · intro a b eq; have x := congrFun eq a; have y := congrFun eq b
    simp [w] at x y; exact Fin.ext (by omega)
  · intro m; constructor <;> funext i <;> dsimp [u,v,cut,w] <;> split_ifs <;>
      have := i.isLt <;> have := m.isLt <;> simp_all <;> omega

end BurstCore
