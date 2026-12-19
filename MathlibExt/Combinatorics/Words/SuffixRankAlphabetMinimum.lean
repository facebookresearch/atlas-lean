/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Range
import Mathlib.Tactic

/-! # Least alphabet labeling of a prescribed suffix ranking -/

@[expose] public section
namespace TailRanks

/-- **A suffix lists the letters at all positions from its start to the end of the text.**
The empty suffix has start equal to the text length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, suffixes and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
word suffixes. The ranked labeling is local. Defined here. -/
def suffix (n : Nat) (w : Nat → Nat) (i : Nat) := (List.range' i (n-i)).map w

/-- **A ranked position needs a new label when its tail no longer increases.**
This cumulative count starts at zero on the first nonempty suffix. Rank zero is
reserved for the empty suffix and never consumes an alphabet symbol.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, suffixes and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed words. The compulsory label increase is local. Defined here. -/
def rises (tail : Nat → Nat) : Nat → Nat
  | 0 => 0 | q+1 => rises tail q+(if 0 < q ∧ tail (q+1) ≤ tail q then 1 else 0)

/-- **Local inequalities characterize every alphabet labeling for a given suffix permutation.**
Writing letters in increasing suffix rank gives a nondecreasing sequence. At an
adjacent descent of tail ranks an increase is mandatory. Conversely these conditions
suffice even though the suffixes overlap. The number of mandatory rises so far gives
the pointwise least nonnegative label. For a nonempty word its last such label plus
one is therefore the least size of an alphabet numbered from zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, suffixes and word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
suffixes. The inverse labeling and sharp minimum are local. Proved here. -/
theorem labels (n : Nat) (rank pos : Nat → Nat) (end' : rank n = 0)
    (valid : ∀ i, i < n → 0 < rank i ∧ rank i ≤ n ∧ pos (rank i) = i)
    (onto : ∀ q, 0 < q → q ≤ n → pos q < n ∧ rank (pos q) = q) :
    let tail := fun q => rank (pos q+1)
    let fits := fun a : Nat → Nat => ∀ i ≤ n,∀ j ≤ n,
      (suffix n (a ∘ rank) i < suffix n (a ∘ rank) j ↔ rank i < rank j)
    let local' := fun a : Nat → Nat => ∀ q,0 < q → q<n →
      a q < a (q+1) ∨ (a q=a (q+1) ∧ tail q < tail (q+1))
    (∀ a,fits a ↔ local' a) ∧ fits (rises tail) ∧
      ∀ a,fits a → ∀ q,q ≤ n → rises tail q ≤ a q := by
  intro tail fits local'
  have peel (a : Nat → Nat) i (lt : i<n) :
      suffix n (a ∘ rank) i=a (rank i)::suffix n (a ∘ rank) (i+1) := by
    dsimp [suffix]; nth_rw 1 [show n-i=(n-(i+1))+1 by omega]; rw [List.range'_succ]; rfl
  have nil (a : Nat → Nat) : suffix n a n=[] := by simp [suffix]
  have inject (i j) (hi : i ≤ n) (hj : j ≤ n) (eq : rank i=rank j) : i=j := by
    by_cases a : i=n <;> by_cases b : j=n
    · omega
    · have := (valid j (by omega)).1; simp_all
    · have := (valid i (by omega)).1; simp_all
    · have l := (valid i (by omega)).2.2; have r := (valid j (by omega)).2.2
      rw [eq,r] at l; exact l.symm
  have char' a : fits a ↔ local' a := by
    constructor
    · intro h q hp hq; obtain ⟨qi,ri⟩ := onto q hp (by omega)
      obtain ⟨qj,rj⟩ := onto (q+1) (by omega) (by omega)
      have e := (h _ qi.le _ qj.le).2 (by omega)
      rw [peel a _ qi,peel a _ qj,List.cons_lt_cons_iff,ri,rj] at e
      exact e.imp_right (fun ⟨e,t⟩ => ⟨e,(h _ (by omega) _ (by omega)).1 t⟩)
    · intro h
      have across (p q) (pp : 0 < p) (pq : p<q) (qn : q ≤ n) :
          a p<a q ∨ (a p=a q ∧ tail p<tail q) := by
        induction q with
        | zero => omega
        | succ q ih => by_cases eq : p=q
                       · rw [eq]; exact h q (by omega) (by omega)
                       · have l := ih (by omega) (by omega)
                         have r := h q (by omega) (by omega); omega
      have beforeEnd {i j} (lj : j ≤ n) (ord : rank i<rank j) : j<n := by
        by_contra! no
        have e : j=n := by omega
        rw [e,end'] at ord; omega
      have forward (d i j) (len : n-i=d) (le : i ≤ n) (lj : j ≤ n) (ord : rank i<rank j) :
          suffix n (a ∘ rank) i < suffix n (a ∘ rank) j := by
        induction d generalizing i j with
        | zero => have e : i=n := by omega
                  have nj := beforeEnd lj ord
                  subst i; rw [nil,peel a j nj]; exact List.Lex.nil
        | succ d ih =>
          have ni : i<n := by omega
          have nj := beforeEnd lj ord
          obtain ⟨_,qi,li⟩ := valid i ni; obtain ⟨_,qj,lj'⟩ := valid j nj
          have step := across _ _ (valid i ni).1 ord qj
          rw [peel a i ni,peel a j nj,List.cons_lt_cons_iff]; rcases step with z|⟨e,order⟩
          · exact Or.inl z
          · dsimp only [tail] at order; rw [li,lj'] at order
            exact Or.inr ⟨e,ih _ _ (by omega) (by omega) (by omega) order⟩
      intro i le j lj; refine ⟨?_,forward _ i j rfl le lj⟩; intro hlt; by_contra! bad
      rcases eq_or_lt_of_le bad with e|e
      · have a := inject _ _ lj le e; subst j; exact lt_irrefl _ hlt
      · exact lt_asymm hlt (forward _ _ _ rfl lj le e)
  have cheap : local' (rises tail) := by
    intro q pq _; rw [rises]; by_cases le : tail (q+1) ≤ tail q <;> simp [pq,le]; omega
  refine ⟨char', (char' _).2 cheap,?_⟩; intro a h q bound; have inc := (char' a).1 h
  induction q with
  | zero => simp [rises]
  | succ q ih => by_cases zero : q=0
                 · subst q; simp [rises]
                 · have l := ih (by omega); have r := inc q (by omega) (by omega)
                   rw [rises]; split_ifs <;> omega

end TailRanks
