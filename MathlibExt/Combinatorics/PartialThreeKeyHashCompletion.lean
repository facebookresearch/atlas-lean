/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Completing partial three-key hash tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5, p. 75. Vadhan defines exact pairwise
independent hash outputs and asks for seed-size lower bounds. This fixed partial multiset
completion for three binary keys is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PartialThreeKeyHashCompletion
open Finset

/-- **Uniform pair counts at three binary keys.** In each projection onto two keys,
every ordered pair of bit values must occur the specified number of times. Repetition of
identical seed rows is permitted, and the definition uses integer counts rather than
probabilities, so it also admits the empty table at count zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5, p. 75. Vadhan defines pairwise independent
hash outputs. These equations impose that condition on a table of triples with uniformly sampled
rows when its size is positive. -/
def balanced (c : Bool → Bool → Bool → ℕ) (k : ℕ) :=
  (∀ a b,c a b false+c a b true=k) ∧ (∀ a b,c a false b+c a true b=k) ∧
    ∀ a b,c false a b+c true a b=k

/-- **The two parity levels determine every balanced table.** For three binary hash
keys, fixing each pair count to $k$ forces all four even cells to share a count and all four
odd cells to share the complementary count. Conversely every such table has the prescribed
pair counts. In particular the two levels need not be equal: every pair `e + o = k` gives a
balanced table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5, p. 75. Vadhan asks for lower bounds on family
size. The parity parameterization concerns the special three-key binary count table, not a lower
bound for arbitrary domain sizes. -/
theorem parity (c : Bool → Bool → Bool → ℕ) (k : ℕ) : balanced c k ↔
    ∃ e o : ℕ,e+o=k ∧ ∀ a b d,c a b d=if xor (xor a b) d then o else e := by
  constructor
  · rintro ⟨h,j,t⟩; refine ⟨c false false false,c false false true,h false false,?_⟩
    have a := h false true; have b := h true false; have d := h true true
    have a₁ := j false false; have a₂ := t false false; have a₃ := j true false
    have a₄ := j false true; have a₅ := j true true; have a₆ := t true false
    intro x y z; cases x <;> cases y <;> cases z <;> simp only [Bool.xor_self,Bool.false_xor,
      Bool.true_xor,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;> omega
  · rintro ⟨e,o,sz,v⟩; refine ⟨?_,?_,?_⟩ <;> intro a b <;>
      cases a <;> cases b <;> simp [v] <;> omega

/-- **Least completion size is four times the sum of two maxima.** Given partial
nonnegative multiplicities of all eight triples, retain every existing row and allow any
additional rows. Group the initial counts by output parity. Completion to pair multiplicity
$k$ is possible precisely when $k$ is at least the sum of the maxima in the two groups.
Every completed table then has exactly $4k$ rows. At the least feasible size, both parity
levels are forced, even if several initial cells attain a maximum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5, p. 75. The source considers unconstrained
constructions and lower bounds for pairwise independence. This extension test fixes the observed
multiplicities and changes them only by adding seeds. -/
theorem complete (c : Bool → Bool → Bool → ℕ) :
    let E := max (max (c false false false) (c false true true))
      (max (c true false true) (c true true false))
    let O := max (max (c false false true) (c false true false))
      (max (c true false false) (c true true true))
    let ext := fun (a : Bool → Bool → Bool → ℕ) ↦ ∀ i j d,c i j d ≤ a i j d
    (∀ k,(∃ a, ext a ∧ balanced a k) ↔ E+O ≤ k) ∧
      (∀ k a,balanced a k → (∑ i,∑ j,∑ d,a i j d)=4*k) ∧
      (∀ a,ext a → balanced a (E+O) → ∀ i j d,a i j d=if xor (xor i j) d then O else E) := by
  intro E O ext
  have fits (e o : ℕ) : ext (fun a b d ↦ if xor (xor a b) d then o else e) ↔ E ≤ e ∧ O ≤ o := by
    simp [ext,E,O,Bool.forall_bool,max_le_iff]; omega
  have lower (k : ℕ) (a) (h : ext a) (b : balanced a k) : ∃ e o,e+o=k ∧ E ≤ e ∧ O ≤ o ∧
      ∀ i j d,a i j d=if xor (xor i j) d then o else e := by
    obtain ⟨e,o,eq,all⟩ := (parity a k).mp b
    have u := (fits e o).mp (fun i j d ↦ (h i j d).trans_eq (all i j d)); exact ⟨e,o,eq,u.1,u.2,all⟩
  refine ⟨?_,?_,?_⟩
  · intro k; constructor
    · rintro ⟨a,h,b⟩; obtain ⟨e,o,eq,le,ge,_⟩ := lower k a h b; omega
    · intro h; let a := fun i j d ↦ if xor (xor i j) d then k-E else E
      exact ⟨a,(fits E (k-E)).mpr ⟨le_rfl,by omega⟩,
        (parity a k).mpr ⟨E,k-E,by omega,by intros; rfl⟩⟩
  · intro k a b; have row := b.1; simp_rw [Fintype.sum_bool]; simp only [Nat.add_comm (a _ _ true)]
    simp_rw [row]; omega
  · intro a h b; obtain ⟨e,o,eq,le,ge,all⟩ := lower _ a h b; have ee : e=E := by omega
    have oo : o=O := by omega
    simpa only [ee,oo] using all

end MathlibExt.Combinatorics.PartialThreeKeyHashCompletion
