/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Sorting column assignments by their exact image -/

@[expose] public section
namespace ImagePermanent
open Finset

/-- **Add the weights of all column-to-row choices having exactly the indicated row image.**
Let $A$ be a square matrix over a commutative semiring, indexed by a finite set $V$, and let
$T\subseteq V$. The mass of $T$ is the sum, over maps $f:V\to V$ with image exactly $T$, of
$\prod_i A_{f(i),i}$ over the columns $i$. Several columns may choose the same row; for a
proper subset $T$ those terms are not counted as perfect matchings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §9.2.1, defining equation (2), p. 174,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The full-image bin isolates the
permutation weights of the source definition. -/
def mass {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R)
    (T : Finset V) : R :=
  ∑ f : V → V, if univ.image f=T then ∏ i, A (f i) i else 0

/-- **Subset-restricted column products sum the exact-image bins, with permanent at the top.**
For any finite square matrix over a commutative semiring and any allowed row set, the
product of the restricted column sums equals the sum of the bins for its subsets. The
bin using every row is the permanent because a surjective self-map of a finite set is
a permutation. In particular the complete column product is the permanent plus all the
proper-image masses; no alternating signs or cancellation are needed for the identity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §9.2.1, defining equation (2), p. 174,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines a permanent by
weighted permutations. The decomposition by exact images below is an additional accounting
identity, not a complexity lower bound. -/
theorem ledger {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R) :
    (∀ S : Finset V, (∏ i, ∑ j ∈ S, A j i)=∑ T ∈ S.powerset, mass A T) ∧
    mass A univ=A.permanent ∧
    (∏ i, ∑ j, A j i)=A.permanent+∑ T ∈ (univ : Finset V).powerset.erase univ, mass A T := by
  classical
  have restricted (S : Finset V) : (∏ i, ∑ j ∈ S, A j i)=∑ T ∈ S.powerset, mass A T := by
    rw [Finset.prod_univ_sum]; unfold mass; rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq,Finset.mem_powerset]; rw [←Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext f; simp [Fintype.mem_piFinset,Finset.image_subset_iff]
  have onto (f : V → V) : univ.image f=univ ↔ Function.Surjective f := by
    simp [Finset.ext_iff,Function.Surjective]
  have top : mass A univ=A.permanent := by
    unfold mass Matrix.permanent; simp_rw [onto]; rw [←Finset.sum_filter]
    apply Finset.sum_bij' (fun f hf => Equiv.ofBijective f
      (Finset.mem_filter.mp hf).2.bijective_of_finite) (fun σ _ => (σ : V → V))
    · simp
    · intros; rfl
    · intros; ext; rfl
    · intros; rfl
    · intro σ _; exact Finset.mem_filter.mpr ⟨mem_univ _,σ.surjective⟩
  refine ⟨restricted,top,?_⟩; rw [restricted]
  have h := Finset.add_sum_erase ((univ : Finset V).powerset) (mass A)
    (show univ ∈ (univ : Finset V).powerset by simp)
  simpa [top] using h.symm

end ImagePermanent
