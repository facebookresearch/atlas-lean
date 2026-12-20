/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Fibers of padding bounded binary witnesses with ordinary zero bits -/

@[expose] public section
namespace WitnessPadding

/-- **List all candidate originals by stripping successively more leading zeroes.**
The full field is always a candidate. A leading one prevents stripping further, and an
all-zero field includes the empty witness among its possible originals.

Source: defined here. Motivated by A. Maheshwari and M. Smid, Introduction to Theory of
Computation, 29 August 2024, §6.3, proof of Theorem 6.3.8, p. 210,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, where
certificates of bounded length are enumerated as fixed-width words over 0, 1 and a separate blank
symbol, and padding with zero is not considered. This alternative padding reuses a data
symbol. -/
def originals : List Bool → List (List Bool)
  | [] => [[]] | true::w => [true::w] | false::w => (false::w)::originals w

/-- **Enumerate binary fields with a prescribed fixed width.**
The two branches prepend different possible field bits. The zero-width field is present
once, so histograms of possible original lengths include that boundary case.

Source: defined here. Motivated by A. Maheshwari and M. Smid, Introduction to Theory of
Computation, 29 August 2024, §6.3, proof of Theorem 6.3.8, p. 210,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, where
certificates of bounded length are enumerated as fixed-width words over 0, 1 and a separate blank
symbol, and padding with zero is not considered. This is the finite field space for
comparing witness representations. -/
def fields : Nat → List (List Bool)
  | 0 => [[]] | n+1 => (fields n).map (false::·) ++ (fields n).map (true::·)

/-- **Leading-zero padding has an exact fiber and a geometric multiplicity histogram.**
For a field of width $n$, the candidate originals are distinct and are exactly the words
which pad to that field without truncation. A multiplicity of $j+1$ occurs for $2^{n-j-1}$
fields when $j<n$, for one field when $j=n$, and for none when $j>n$. Thus the all-zero
field has the largest ambiguity, even though it carries no set bit.

Source: derived here. Motivated by A. Maheshwari and M. Smid, Introduction to Theory of
Computation, 29 August 2024, §6.3, proof of Theorem 6.3.8, p. 210,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, where
certificates of bounded length are enumerated as fixed-width words over 0, 1 and a separate blank
symbol, and padding with zero is not considered. -/
theorem fibers (y : List Bool) (n j : Nat) :
    (originals y).Nodup ∧ (∀ w, w ∈ originals y ↔ w.length≤y.length ∧
      List.replicate (y.length-w.length) false++w=y) ∧
    (originals y).length=(y.takeWhile (!·)).length+1 ∧
    ((fields n).filter (fun v => (originals v).length=j+1)).length=
      (if j<n then 2^(n-j-1) else if j=n then 1 else 0) := by
  have mem (v w : List Bool) : w ∈ originals v ↔ ∃ k, List.replicate k false++w=v := by
    induction v with
    | nil => simp [originals]
    | cons b v ih =>
      cases b <;> simp only [originals,List.mem_cons,List.not_mem_nil,or_false,ih] <;> constructor
      · rintro (rfl|⟨k,eq⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨k+1,by simp [List.replicate_succ,eq]⟩
      · rintro ⟨k,eq⟩; cases k <;> simp_all [List.replicate_succ]; grind
      · rintro rfl; exact ⟨0,rfl⟩
      · rintro ⟨k,eq⟩; cases k <;> simp_all [List.replicate_succ]
  have nod (v : List Bool) : (originals v).Nodup := by
    induction v with
    | nil => simp [originals]
    | cons b v ih => cases b <;> simp [originals,ih,mem]; grind [List.length_append]
  have len (v : List Bool) : (originals v).length=(v.takeWhile (!·)).length+1 := by
    induction v with | nil => rfl | cons b v ih => cases b <;> simp [originals,ih]
  have tot (k : Nat) : (fields k).length=2^k := by
    induction k <;> simp_all [fields,pow_succ]; omega
  have hist (k a : Nat) : ((fields k).filter (fun v => (originals v).length=a+1)).length=
      (if a<k then 2^(k-a-1) else if a=k then 1 else 0) := by
    induction k generalizing a with
    | zero => cases a <;> simp [fields,originals]
    | succ k ih => cases a with
      | zero => simp [fields,List.filter_map,Function.comp_def,len,tot]
      | succ a => simp [fields,List.filter_map,Function.comp_def,originals,ih]
  refine ⟨nod _,?_,len _,hist ..⟩; intro w; rw [mem]; constructor
  · rintro ⟨k,eq⟩; rw [←eq]; simp
  · exact fun ⟨_,eq⟩ => ⟨_,eq⟩

end WitnessPadding
