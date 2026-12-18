/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Updates of a random-priority sample

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.3, p. 67. Vadhan discusses
sampling and random address functions. The uniform-permutation priority model and update-history
counts are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BottomRankUpdateSignatures
open Finset Equiv

/-- **Arrival indicators of a priority sample.** Give distinct items a uniformly
permuted priority ranking, indexing the newest item by zero when stripping it from the
stream. At chronological index $j$ (starting at zero), record whether its rank among the
first $j+1$ arrivals is below the integer cutoff $k(j)$. With a fixed cutoff this records
entries into the bottom-rank sample, including the initial filling period.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.3, p. 67. Vadhan discusses
sampling. This rank-based streaming experiment uses a uniform permutation, not independent draws
with replacement. -/
noncomputable def history (k : ℕ → ℕ) : (n : ℕ) → Perm (Fin n) → Fin n → Bool
  | 0,_,i => i.elim0
  | 1,_,_ => decide (0<k 0)
  | n+2,σ,i =>
    let p := Equiv.Perm.decomposeFin' σ
    Fin.lastCases (decide (p.1.val<k (n+1))) (history k (n+1) p.2) i

/-- **Product law for every update-history score.** On a uniformly ranked stream
of $n$ distinct items, let $a_j=\min(k(j),j+1)$. Among the $j+1$ insertion ranks, $a_j$
make the latest item enter. Summing any product of arrival-specific nonnegative integer
scores over the priority permutations gives the product of these one-step weighted counts.
In particular every prescribed bit pattern is counted exactly, and weighting each update
by $z$ gives the unnormalized generating function of the update count. Dividing counts by
$n!$ gives probabilities. Cutoffs zero and cutoffs larger than the prefix are included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.3, p. 67. Vadhan treats
uniform sampling and random functions. The complete rank-history factorization for a time-varying
cutoff is proved here. -/
theorem counts (k : ℕ → ℕ) (n : ℕ) :
    let a := fun j ↦ min (k j) (j+1)
    (∀ g : ℕ → Bool → ℕ,(∑ σ : Perm (Fin n),∏ j : Fin n,g j (history k n σ j))=
      ∏ j ∈ range n,(a j*g j true+(j+1-a j)*g j false)) ∧
      (∀ e : ℕ → Bool,#{σ : Perm (Fin n) | ∀ j,history k n σ j=e j}=
        ∏ j ∈ range n,(if e j then a j else j+1-a j)) ∧
      ∀ z : ℕ,(∑ σ : Perm (Fin n),z^(#{j | history k n σ j=true}))=
        ∏ j ∈ range n,(a j*z+(j+1-a j)) := by
  classical
  intro a
  have row m : #{i : Fin m | i.val<k (m-1)}=min (k (m-1)) m := by
    let t := min (k (m-1)) m; let inc : Fin t ↪ Fin m := Fin.castLEEmb (min_le_right ..)
    have eq : univ.filter (fun i : Fin m ↦ i.val<k (m-1))=univ.map inc := by
      ext i; constructor
      · intro h; exact mem_map.mpr ⟨⟨i.val,lt_min (mem_filter.mp h).2 i.isLt⟩,mem_univ _,rfl⟩
      · intro h; obtain ⟨u,_,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨mem_univ _,(lt_min_iff.mp u.isLt).1⟩
    rw [eq,card_map,card_univ,Fintype.card_fin]
  have factor (g : ℕ → Bool → ℕ) N : (∑ σ : Perm (Fin N),∏ j : Fin N,g j (history k N σ j))=
      ∏ j ∈ range N,(a j*g j true+(j+1-a j)*g j false) := by
    induction N with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => by_cases z : 0<k 0
                · simp [history,a,z,min_eq_right (show 1≤k 0 by omega)]
                · simp [history,a,show k 0=0 by omega]
      | succ m =>
        rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm,Fintype.sum_prod_type,prod_range_succ]
        have pt (i : Fin (m+2)) (σ : Perm (Fin (m+1))) :
            (∏ j : Fin (m+2),g j (history k (m+2) (Equiv.Perm.decomposeFin'.symm (i,σ)) j))=
              (∏ j : Fin (m+1),g j (history k (m+1) σ j))*g (m+1) (decide (i.val<k (m+1))) := by
          rw [Fin.prod_univ_castSucc]; simp only [history,Equiv.apply_symm_apply,Fin.lastCases_last,
            Fin.lastCases_castSucc,Fin.val_castSucc,Fin.val_last]
        simp_rw [pt,← sum_mul,ih,← mul_sum]; congr 1
        have one (i : Fin (m+2)) : g (m+1) (decide (i.val<k (m+1)))=
            if i.val<k (m+1) then g (m+1) true else g (m+1) false := by
          by_cases h : i.val < k (m+1) <;> simp [h]
        simp_rw [one]; rw [sum_ite]; simp only [sum_const,smul_eq_mul]
        let s := univ.filter (fun i : Fin (m+2) ↦ i.val<k (m+1))
        have sz : s.card=a (m+1) := by simpa [s,a] using row (m+2)
        have compl : univ.filter (fun i : Fin (m+2) ↦ ¬i.val<k (m+1))=sᶜ := by ext; simp [s]
        rw [compl,card_compl,← sz]; simp [s]
  refine ⟨fun g ↦ factor g n,?_,?_⟩
  · intro e; let g := fun j (b : Bool) ↦ if b=e j then 1 else 0
    have pt σ : (∏ j : Fin n,g j (history k n σ j))=if ∀ j,history k n σ j=e j then 1 else 0 := by
      split_ifs with h
      · apply prod_eq_one; intro j _; exact ite_eq_left (h j)
      · obtain ⟨j,ne⟩ := not_forall.mp h; exact prod_eq_zero (mem_univ j) (ite_eq_right ne)
    have rhs j : a j*g j true+(j+1-a j)*g j false=if e j then a j else j+1-a j := by
      cases h : e j <;> simp [g,h]
    have eq := factor g n; simp_rw [pt,rhs] at eq; rw [card_filter]; exact eq
  · intro z; let g := fun (_ : ℕ) (b : Bool) ↦ if b then z else 1
    have pt σ : (∏ j : Fin n,g j (history k n σ j))=z^(#{j | history k n σ j=true}) := by
      simp [g,prod_ite]
    have eq := factor g n; simp_rw [pt] at eq; simpa [g] using eq

end MathlibExt.Probability.BottomRankUpdateSignatures
