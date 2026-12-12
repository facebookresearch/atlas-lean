/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Run changes after independent deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and coordinate disagreements, pp. 132–134; §2.3.1, independent sampling, p.
24. Vadhan uses relative Hamming distance and independent sampling. The deletion experiment and
its lag-inventory inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DeletionRunResponseLagDeck
open Finset

/-- **Expected change count within a thinned word.** At deletion rate $t$, a
pair of sites with $j$ intermediate sites becomes adjacent in the surviving stream when
both endpoints survive and every intermediate site is deleted. Independent deletions give
the factor $(1-t)^2t^j$. Only unequal endpoint pairs contribute a change.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and coordinate disagreements, pp. 132–134; §2.3.1, independent sampling, p.
24. Vadhan describes word disagreements and independent samples. The thinned run-change
experiment is defined here. -/
noncomputable def changes {A : Type*} [DecidableEq A] (x : ℕ → A) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ range n,∑ i ∈ range (n-(j+1)),if x i=x (i+j+1) then 0 else (1-t)^2*t^j

/-- **Disagreements separated by a specified number of intermediate positions.**
Count each ordered left-to-right pair once, and do not wrap at the end of the word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and coordinate disagreements, pp. 132–134; §2.3.1, independent sampling, p.
24. Vadhan compares symbols at indexed sites. This lag-resolved inventory is defined here. -/
def lag {A : Type*} [DecidableEq A] (n : ℕ) (s : ℕ → A) (j : ℕ) :=
  ((range (n-(j+1))).filter (fun i ↦ s i≠s (i+j+1))).card

private theorem form {T : Type*} [DecidableEq T] (s : ℕ → T) m (t : ℝ) : changes s m t=(1-t)^2*
    ∑ j : Fin m,(lag m s j.val:ℝ)*t^j.val := by
  dsimp only [changes]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (lag m s j:ℝ)*t^j) m,mul_sum]
  apply sum_congr rfl; intro j _
  dsimp [lag]; rw [card_filter,Nat.cast_sum,sum_mul,mul_sum]; apply sum_congr rfl; intro i _
  by_cases e : s i=s (i+j+1) <;> simp [e]

/-- **A thinning curve gives all disagreement counts by lag, not the whole word.**
Use $n$ distinct deletion rates strictly between zero and one for a length-$n$ word.
Expected counts of changes agree at these settings exactly when each original separation
has the same number of unequal pairs, and then the responses agree at every setting. Even
for binary words, the profile and total weight together need not identify a word up to
complement or reversal. Two length-nine examples witness all these failures at once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed words and coordinate disagreements, pp. 132–134; §2.3.1, independent sampling, p.
24. Vadhan uses indexed words and independent draws. The lag-deck inverse and the binary
ambiguity for this deletion readout are proved here. -/
theorem classify {A B : Type*} [DecidableEq A] [DecidableEq B] (x : ℕ → A) (y : ℕ → B)
    (n : ℕ) (r : Fin n → ℝ) (diff : Function.Injective r) (bound : ∀ k, r k < 1) :
    ((∀ k,changes x n (r k)=changes y n (r k)) ↔ ∀ j,lag n x j=lag n y j) ∧
      ((∀ j,lag n x j=lag n y j) → ∀ t,changes x n t=changes y n t) ∧
      ∃ c d : Fin 9 → Bool,(∑ i,if c i then 1 else 0 : ℕ)=(∑ i,if d i then 1 else 0 : ℕ) ∧
        c≠d ∧ (∃ i,c i≠d i.rev) ∧ (∃ i,c i=d i) ∧ (∃ i,c i=d i.rev) ∧
        ∀ t,changes (fun i ↦ c (Fin.ofNat 9 i)) 9 t=changes (fun i ↦ d (Fin.ofNat 9 i)) 9 t := by
  classical
  have back (h : ∀ j,lag n x j=lag n y j) t : changes x n t=changes y n t := by
    rw [form,form]; simp_rw [h]
  refine ⟨⟨?_,fun h k ↦ back h (r k)⟩,back,?_⟩
  · intro obs; let v := fun j : Fin n ↦ (lag n x j.val:ℝ)-lag n y j.val
    have step (k : Fin n) : (∑ j,v j*(r k)^j.val)=0 := by
      have h := obs k; rw [form,form] at h
      have e := mul_left_cancel₀ (pow_ne_zero 2 (sub_pos.mpr (bound k)).ne') h
      dsimp only [v,lag]; simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr e
    have zero := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero diff step
    intro j; by_cases lt : j < n
    · have e := congrFun zero ⟨j,lt⟩; change (lag n x j:ℝ)-lag n y j=0 at e
      exact_mod_cast sub_eq_zero.mp e
    · dsimp [lag]; simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j+1)]
  · let c : Fin 9 → Bool := ![false,false,true,true,true,false,true,true,false]
    let d : Fin 9 → Bool := ![true,false,false,false,true,true,false,true,true]
    refine ⟨c,d,by decide,by decide,by decide,by decide,by decide,?_⟩
    have eq (j : Fin 9) : lag 9 (fun i ↦ c (Fin.ofNat 9 i)) j.val=
        lag 9 (fun i ↦ d (Fin.ofNat 9 i)) j.val := by fin_cases j <;> decide
    intro t; rw [form,form]; simp_rw [eq]

end MathlibExt.InformationTheory.DeletionRunResponseLagDeck
