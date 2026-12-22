/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Binary patience growth traces -/

@[expose] public section
namespace PatienceTrace

/-- **Record longest nondecreasing subsequence growth and the number of zeroes read.**
Words and reply lists store the newest bit first. Appending a one extends a best
subsequence. Appending a zero can improve only the all-zero subsequence, whose
new length is the preceding zero count plus one. The number of growth replies
therefore equals the current best length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The binary growth recorder is local. Defined here. -/
def record : List Bool → List Bool × Nat
  | [] => ([],0)
  | x::w => let (t,z) := record w
            ((x || decide (z=t.count true))::t,if x then z else z+1)

/-- **A legal growth trace has never had more flat steps than growing steps.**
Since lists are stored newest first, earlier chronological prefixes are tails of
the list. A flat step requires strict slack at its beginning.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite words. The binary recording-path test is local. Defined here. -/
def legal : List Bool → Prop
  | [] => True
  | x::t => legal t ∧ (x=false → t.count false<t.count true)

/-- **Exactly one binary word realizes a legal trace with each admissible final zero count.**
The final zero count ranges from the number of flat steps through the number of
growing steps, inclusive. Illegal traces have no preimage, and no content outside
this interval is possible. The observations do not identify arbitrary words without
the final content.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture is used
for words only. Historical sources: G. de B. Robinson, "On the representations of the
symmetric group" (1938) (not read; unverified); C. Schensted, "Longest increasing and
decreasing subsequences" (1961) (not read; unverified); D. E. Knuth, "Permutations, matrices,
and generalized Young tableaux" (1970) (not read; unverified). Proved here. -/
theorem inverse (t : List Bool) (z : Nat) :
    ((∃ w,record w=(t,z)) ↔ legal t ∧ t.count false≤z ∧ z≤t.count true) ∧
      (∀ u v,record u=(t,z) → record v=(t,z) → u=v) := by
  have sound w : legal (record w).1 ∧ (record w).1.count false≤(record w).2 ∧
      (record w).2≤(record w).1.count true := by
    induction w with
    | nil => simp [record,legal]
    | cons x w ih =>
      generalize eq : record w=p at *; obtain ⟨t,z⟩ := p
      change legal t ∧ t.count false≤z ∧ z≤t.count true at ih
      cases x <;> by_cases h : z=t.count true <;> simp [record,eq,legal,h,ih.1] <;> omega
  have peel {x : Bool} {w t : List Bool} {z : Nat} (h : record (x::w)=(t,z)) :
      ∃ a r,t=a::r ∧ (if x then (r,z) else (r,z-1))=record w ∧
        x=(a && decide (z≤r.count true)) := by
    generalize e : record w=p at h; obtain ⟨r,k⟩ := p; have bound := sound w
    rw [e] at bound; cases x
    · simp only [record,e,Bool.false_or,Bool.false_eq_true,ite_false,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h; refine ⟨_,r,rfl,by simp,?_⟩; simp; omega
    · simp only [record,e,Bool.true_or,ite_true,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h; exact ⟨_,r,rfl,by simp,by simp [bound.2.2]⟩
  have ballot s (ok : legal s) : s.count false≤s.count true := by
    induction s with
    | nil => decide
    | cons a s ih => obtain ⟨l,h⟩ := ok; have e := ih l; cases a <;> simp_all; omega
  have build (s : List Bool) (k : Nat) (valid : legal s) (lo : s.count false≤k)
      (hi : k≤s.count true) : ∃ w,record w=(s,k) := by
    induction s generalizing k with
    | nil =>
      change k≤0 at hi; obtain rfl : k=0 := by omega
      exact ⟨[],rfl⟩
    | cons a s ih =>
      obtain ⟨ok,more⟩ := valid; have bal := ballot _ ok; cases a
      · simp at lo hi
        obtain ⟨w,hw⟩ := ih (k-1) ok (by omega) (by omega)
        exact ⟨false::w,by simp [record,hw]; omega⟩
      · change _≤k at lo; rw [List.count_cons_self] at hi; by_cases le : k≤s.count true
        · obtain ⟨w,hw⟩ := ih k ok lo le; exact ⟨true::w,by simp [record,hw]⟩
        · obtain ⟨w,hw⟩ := ih (k-1) ok (by omega) (by omega)
          exact ⟨false::w,by simp [record,hw]; omega⟩
  refine ⟨⟨?_,fun ⟨ok,lo,hi⟩ => build t z ok lo hi⟩,?_⟩
  · rintro ⟨w,eq⟩; simpa only [eq] using sound w
  · intro u; induction u generalizing t z with
    | nil => intro v hu hv; cases v with
             | nil => rfl
             | cons b v => obtain ⟨_,_,eq,_⟩ := peel hv; simp [record] at hu; grind
    | cons a u ih =>
      intro v hu hv; obtain ⟨b,r,rt,ru,ax⟩ := peel hu
      cases v with
      | nil => simp [record] at hv; grind
      | cons c v => obtain ⟨d,s,st,sv,cx⟩ := peel hv
                    obtain ⟨rfl,rfl⟩ := List.cons.inj (rt.symm.trans st)
                    rw [←cx] at ax; subst a; congr 1
                    cases c
                    · exact ih _ _ v ru.symm sv.symm
                    · exact ih _ _ v ru.symm sv.symm

end PatienceTrace
