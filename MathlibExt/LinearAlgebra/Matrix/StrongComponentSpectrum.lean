/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Extension.Linear

/-!
# Spectrum of the strongly connected diagonal blocks of a square matrix

Sets of predecessors label the components canonically: their equality is mutual reachability.
Extending inclusion to a linear order makes the matrix block triangular without choosing a
numbering of its components.
-/

@[expose] public section

namespace Matrix

open Relation Finset

/-- The predecessors of `i` in the nonzero support graph of a square matrix `M` are the indices
from which a finite path of nonzero entries reaches `i`; a path of length zero is allowed.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, §2.3, Defs. 2.5–2.6; generalized here. -/
def supportPredecessors {ι R : Type*} [Zero R] (M : Matrix ι ι R) (i : ι) : Set ι :=
  {j | ReflTransGen (fun a b => M a b ≠ 0) j i}

/-- Two indices of a square matrix over a type with zero have equal predecessor sets if and
only if each reaches the other along its nonzero entries (including length-zero paths).
Sources: derived here for the component decomposition of arXiv:0803.0635v3, Prop. 2.2. -/
theorem supportPredecessors_eq_iff {ι R : Type*} [Zero R] (M : Matrix ι ι R) (i j : ι) :
    M.supportPredecessors i = M.supportPredecessors j ↔
      i ∈ M.supportPredecessors j ∧ j ∈ M.supportPredecessors i := by
  constructor
  · intro h
    have hi : i ∈ M.supportPredecessors i := ReflTransGen.refl
    have hj : j ∈ M.supportPredecessors j := ReflTransGen.refl
    exact ⟨h ▸ hi, h.symm ▸ hj⟩
  · rintro ⟨hij, hji⟩
    exact Set.Subset.antisymm (fun _ hk => hk.trans hij) (fun _ hk => hk.trans hji)

/-- For any finite square matrix over a field, a scalar belongs to its spectrum if and only
if it belongs to a diagonal block on one strongly connected component of its nonzero support.
Each block is a fiber of the predecessor-set map, equivalently a mutual-reachability class.
The linear extension orders these labels without changing their fibers. There are no blocks
and no eigenvalues when the index type is empty.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, Prop. 2.2; general field form derived here. -/
theorem mem_spectrum_iff_exists_supportBlock {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (M : Matrix ι ι K) (z : K) :
    let b := fun i => toLinearExtension (M.supportPredecessors i)
    z ∈ spectrum K M ↔ ∃ i : ι, z ∈ spectrum K (M.toSquareBlock b (b i)) := by
  intro b
  have ht : M.BlockTriangular b := by
    intro i j hji
    by_contra hij
    exact (not_le_of_gt hji) (toLinearExtension.monotone (show M.supportPredecessors i ⊆
      M.supportPredecessors j from fun _ hk => hk.tail hij))
  simp only [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  rw [ht.charpoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨s, hs, hz⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨i, hz⟩
  · rintro ⟨i, hi⟩
    exact ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i), hi⟩

end Matrix
