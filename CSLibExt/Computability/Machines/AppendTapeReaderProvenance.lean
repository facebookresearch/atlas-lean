/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Read provenance and queue length on a one-way append tape -/

@[expose] public section
namespace TagStream

/-- **Run a tag controller on a nonempty pending queue for a finite number of steps.**
A transition reads the first pending symbol, writes one symbol at the back and may
consume the front. True means advance. The result gives final control, pending queue
and the chronological read/write/advance records. An empty queue makes no step.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 8, tag-Turing machines, p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the read and append heads of a tag machine. Defined here. -/
def run {Q A : Type*} (δ : Q → A → Q × A × Bool) : Nat → Q → List A →
    Q × List A × List (A × A × Bool)
  | 0,q,s => (q,s,[]) | _+1,q,[] => (q,[],[])
  | n+1,q,a::s => let (q',v,adv) := δ q a
                   let (last,rest,log) := run δ n q' ((if adv then s else a::s)++[v])
                   (last,rest,(a,v,adv)::log)

/-- **List the physical input addresses at the successive read times.**
The read head starts at the given address and advances by at most one after the current
read. The write head appends unconditionally and does not appear in this list.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 8, tag-Turing machines, p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the read and append heads of a tag machine. Defined here. -/
def addresses {A : Type*} (i : Nat) : List (A × A × Bool) → List Nat
  | [] => [] | x::s => i::addresses (i+x.2.2.toNat) s

/-- **Every read in a nonempty run has a unique physical origin before its write step.**
At time $j$ the origin is the address in the original input followed by the first $j$
appended symbols. Reads beyond the initial prefix originate at the earlier writer with
index equal to the address minus the input length. The final pending queue is the suffix
of the complete tape after all advances; its length is the initial length plus the number
of stays. The control rule may depend on the current read symbol.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 8, tag-Turing machines, p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the read and append heads of a tag machine. Proved here. -/
theorem ledger {Q A : Type*} (δ : Q → A → Q × A × Bool) (q : Q) (s : List A) (ne : s ≠ [])
    (n : Nat) :
    let res := run δ n q s
    let log := res.2.2
    log.length=n ∧ res.2.1=(s++log.map (fun x => x.2.1)).drop (log.countP (fun x => x.2.2)) ∧
    res.2.1.length=s.length+log.countP (fun x => !x.2.2) ∧
    ∀ j<n, ∃ i, (addresses 0 log)[j]?=some i ∧ i<s.length+j ∧
      (s++(log.take j).map (fun x => x.2.1))[i]?=(log[j]?).map Prod.fst := by
  let W := fun (l : List (A × A × Bool)) => l.map (fun x => x.2.1)
  have shift (l : List (A × A × Bool)) (i k : Nat) :
      addresses (i+k) l=(addresses i l).map (k+·) := by
    induction l generalizing i with
    | nil => simp [addresses]
    | cons x l ih => simp [addresses,Nat.add_comm,Nat.add_left_comm,←ih]
  have go (k : Nat) (p : Q) (x : List A) (alive : x≠[]) :
      let res := run δ k p x; let l := res.2.2
      l.length=k ∧ res.2.1=(x++W l).drop (l.countP (fun z => z.2.2)) ∧
      res.2.1.length=x.length+l.countP (fun z => !z.2.2) ∧
      ∀ j<k, ∃ i, (addresses 0 l)[j]?=some i ∧ i<x.length+j ∧
        (x++W (l.take j))[i]?=(l[j]?).map Prod.fst := by
    induction k generalizing p x with
    | zero => simp [run,W]
    | succ k ih =>
      obtain ⟨a,x,rfl⟩ := List.exists_cons_of_ne_nil alive; rcases d : δ p a with ⟨p',v,b⟩
      cases b <;> simp only [run,d,Bool.false_eq_true,ite_false,ite_true] <;>
        generalize eq : run δ k p' _=next
      all_goals obtain ⟨last,rest,l⟩ := next
      case false =>
        have h := ih p' ((a::x)++[v]) (by simp); rw [eq] at h
        obtain ⟨len,buf,lag,read⟩ := h
        refine ⟨by simp [len],?_,by simp_all; omega,?_⟩
        · simpa [W,List.append_assoc] using buf
        · intro j lt; cases j with
          | zero => exact ⟨0,rfl,by simp,rfl⟩
          | succ j => obtain ⟨i,ad,lim,atI⟩ := read j (by omega)
                      refine ⟨i,by simpa [addresses] using ad,?_,?_⟩
                      · simp at lim ⊢; omega
                      · simpa [W,List.append_assoc] using atI
      case true =>
        have h := ih p' (x++[v]) (by simp); rw [eq] at h; obtain ⟨len,buf,lag,read⟩ := h
        refine ⟨by simp [len],?_,by simp_all,?_⟩
        · simpa [W,List.append_assoc] using buf
        · intro j lt; cases j with
          | zero => exact ⟨0,rfl,by simp,rfl⟩
          | succ j => obtain ⟨i,ad,lim,atI⟩ := read j (by omega)
                      refine ⟨i+1,?_,by simp at lim ⊢; omega,?_⟩
                      · simp [addresses,shift l 0 1,List.getElem?_map,ad,Nat.add_comm]
                      · simpa [W,List.append_assoc] using atI
  exact go n q s ne

/-- **Every read after the initial input is supplied by a strictly earlier writer.**
The physical address is relative to the initial head. If it lies inside the input the
read comes from that original index. Otherwise subtracting the initial length identifies
the earlier writing step, uniquely, since exactly one cell is appended on every step.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 8, tag-Turing machines, p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies the read and append heads of a tag machine. Proved here. -/
theorem producer {Q A : Type*} (δ : Q → A → Q × A × Bool) (q : Q) (s : List A)
    (ne : s ≠ []) (n j : Nat) (lt : j < n) :
    let log := (run δ n q s).2.2
    ∃ i, (addresses 0 log)[j]?=some i ∧
      ((i<s.length ∧ s[i]?=(log[j]?).map Prod.fst) ∨
       (∃! k, k<j ∧ s.length+k=i ∧ (log[k]?).map (fun x => x.2.1)=(log[j]?).map Prod.fst)) := by
  intro log; obtain ⟨i,addr,lim,eq⟩ := (ledger δ q s ne n).2.2.2 j lt
  refine ⟨i,addr,?_⟩; by_cases early : i<s.length
  · exact Or.inl ⟨early,by simpa only [List.getElem?_append,ite_eq_left early] using eq⟩
  · right; refine ⟨i-s.length,⟨by omega,by omega,?_⟩,fun k hk => by omega⟩
    simpa [List.getElem?_append,early,List.getElem?_take,show i-s.length<j by omega] using eq

end TagStream
