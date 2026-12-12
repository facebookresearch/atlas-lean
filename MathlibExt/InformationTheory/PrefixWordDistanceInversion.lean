/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Distance profiles of prefix words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines substitution distance between words. The
range and inverse of this full ordered family of distance readings are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrefixWordDistanceInversion
open Finset

/-- **Distance from a prefix word.** Count disagreements on the first $n$ sites
with the word whose positions strictly below $k$ are one and whose other positions are
zero. Integer-valued counts permit a signed difference between consecutive readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.1–5.4, pp. 132–134. Vadhan measures coordinate disagreement of words. This
observation uses an ordered chain of binary reference words. -/
def dist (n : ℕ) (x : ℕ → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ range n, if x i = decide (i<k) then 0 else 1

/-- **Range and inverse of all prefix-distance readings.** For a block of length
$n$, an integer profile on cuts zero through $n$ occurs exactly when consecutive
readings differ by one in absolute value and the two endpoint readings sum to $n$.
The received bit at site $k<n$ is one precisely for a down step. Two words therefore
have the same full profile exactly when all their bits on the observed block agree;
entries outside that block and profile values after its last cut are unconstrained.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.1–5.4, pp. 132–134. Vadhan defines Hamming disagreement. The endpoint
constraint and complete inverse for the ordered prefix probes are proved here. -/
theorem profiles (n : ℕ) :
    (∀ x k,k<n → dist n x (k+1)-dist n x k=if x k then -1 else 1) ∧
      (∀ v : ℕ → ℤ,(∃ x,∀ k,k≤n → dist n x k=v k) ↔ v 0+v n=n ∧
        ∀ k,k<n → v (k+1)-v k=1 ∨ v (k+1)-v k= -1) ∧
      ∀ x y,(∀ k,k≤n → dist n x k=dist n y k) ↔ ∀ i,i<n → x i=y i := by
  have ends x : dist n x 0+dist n x n=n := by
    dsimp only [dist]; rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n,(1 : ℤ) := by
        apply sum_congr rfl; intro i hi; have lt := mem_range.mp hi; cases x i <;> simp [lt]
      _ = _ := by simp
  have step (x : ℕ → Bool) k (hk : k<n) : dist n x (k+1)-dist n x k=if x k then -1 else 1 := by
    dsimp only [dist]; rw [← sum_sub_distrib,sum_eq_single k]
    · simp only [Nat.lt_succ_self,decide_true,Nat.lt_irrefl,decide_false]; cases x k <;> decide
    · intro i _ ne; have eq : (i<k+1) ↔ i<k := by omega
      simp [eq]
    · simp [mem_range.mpr hk]
  refine ⟨step,?_,?_⟩
  · intro v; constructor
    · rintro ⟨x,h⟩; refine ⟨by rw [← h 0 (Nat.zero_le _),← h n le_rfl]; exact ends x,?_⟩
      intro k hk; rw [← h (k+1) hk,← h k hk.le,step x k hk]; cases x k <;> simp
    · rintro ⟨endv,steps⟩; let x := fun k ↦ decide (v (k+1)-v k= -1)
      have delta k (hk : k<n) : dist n x (k+1)-dist n x k=v (k+1)-v k := by
        rw [step _ _ hk]; rcases steps k hk with up|dn
        · simp [x,up]
        · simp [x,dn]
      have off k (hk : k≤n) : dist n x k-v k=dist n x 0-v 0 := by
        induction k with
        | zero => rfl
        | succ k ih => have z := ih (by omega); have d := delta k (by omega); omega
      have last := off n le_rfl; have e := ends x
      exact ⟨x,fun k hk ↦ by have z := off k hk; omega⟩
  · intro x y; constructor
    · intro same k hk; have a := step x k hk; have b := step y k hk
      rw [same (k+1) hk,same k hk.le] at a
      have e := a.symm.trans b; cases hx : x k <;> cases hy : y k <;> simp_all
    · intro bits k _; exact sum_congr rfl fun i hi ↦ by rw [bits i (mem_range.mp hi)]

end MathlibExt.InformationTheory.PrefixWordDistanceInversion
