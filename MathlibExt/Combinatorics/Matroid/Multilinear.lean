/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.RingTheory.Finiteness.Lattice

/-!
# Multilinear matroid representations

A multilinear representation of a finite matroid assigns a subspace to each ground-set element.
For each subset of the ground set, the dimension of its subspace sum is the matroid rank times a
single positive natural number `c`. A loop can be represented by the zero subspace. A strict
`c`-arrangement, in contrast, requires every subspace to have dimension exactly `c`.

## References

* L. Kühne and G. Yashfe, *On entropic and almost multilinear representability of matroids*,
  [arXiv:2206.03465v3](https://arxiv.org/abs/2206.03465v3), Definition 2.2, p. 8.
* L. Kühne and G. Yashfe, *Representability of matroids by `c`-arrangements is undecidable*,
  [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2), Definitions 3.1 and 3.5.
-/

namespace Matroid

universe u v

variable {α : Type v} {K : Type u} [Field K]

/-- A multilinear representation of a finite matroid `M` over `K` consists of a
finite-dimensional `K`-vector space, a positive integer scale `c`, and a subspace `Wₑ`
for each ground-set element `e`. For every subset `S` of the ground set, the sum of the
subspaces `Wₑ` for `e ∈ S` has dimension `c` times the rank of `S` in `M`.
The ambient space may be taken finite-dimensional: restricting it to the sum over the
whole ground set preserves all the smaller sums. -/
public structure MultilinearRepresentation (K : Type u) [Field K] (M : Matroid α) [M.Finite] where
  /-- Vector space containing the representing subspaces. -/
  V : Type u
  /-- Additive group structure on the vector space. -/
  [addCommGroup : AddCommGroup V]
  /-- Scalar multiplication by `K`. -/
  [module : Module K V]
  /-- Finiteness of the ambient dimension. -/
  [finiteDimensional : Module.Finite K V]
  /-- Common integer scale of the rank function. -/
  scale : ℕ
  /-- The scale is strictly positive. -/
  scale_pos : 0 < scale
  /-- One subspace per ground-set element. -/
  space : M.E → Submodule K V
  /-- The dimension of every subspace sum equals the corresponding scaled matroid rank. -/
  finrank_eq (S : Set M.E) :
    Module.finrank K (⨆ i : S, space i.1 : Submodule K V) = scale * (M.eRk (Subtype.val '' S)).toNat

attribute [instance] MultilinearRepresentation.addCommGroup MultilinearRepresentation.module
  MultilinearRepresentation.finiteDimensional

/-- A finite matroid is multilinear over `K` if it has a multilinear representation over `K`. -/
@[expose] public def IsMultilinearOver (K : Type u) [Field K] (M : Matroid α) [M.Finite] : Prop :=
  Nonempty (MultilinearRepresentation K M)

/-- A finite matroid is multilinear if it is multilinear over a field. The universe of the
witness field is a parameter. -/
@[expose] public def IsMultilinear (M : Matroid α) [M.Finite] : Prop :=
  ∃ (L : Type u) (f : Field L),
    letI : Field L := f
    IsMultilinearOver L M

/-- In a strict `c`-arrangement, `c` is positive, each subspace has dimension `c`, and every
subset sum has dimension divisible by `c`. -/
@[expose] public def IsCArrangement {ι V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (c : ℕ) (W : ι → Submodule K V) : Prop :=
  0 < c ∧ (∀ i, Module.finrank K (W i) = c) ∧
    ∀ S : Set ι, c ∣ Module.finrank K (⨆ i : S, W i.1 : Submodule K V)

/-- A finite matroid `M` is representable over `K` as a strict `c`-arrangement if some
multilinear representation of `M` over `K` has scale `c` and its subspaces form a strict
`c`-arrangement. In particular, each representing subspace has dimension `c`. -/
@[expose] public def HasCArrangementRepresentation (K : Type u) [Field K] (M : Matroid α) [M.Finite]
    (c : ℕ) : Prop :=
  ∃ R : MultilinearRepresentation K M, R.scale = c ∧ IsCArrangement c R.space

variable {M : Matroid α} [M.Finite]

/-- The dimension of the subspace assigned to an element is its scaled singleton rank. -/
public theorem MultilinearRepresentation.finrank_space (R : MultilinearRepresentation K M)
    (e : M.E) : Module.finrank K (R.space e) = R.scale * (M.eRk {e.1}).toNat := by
  have hs : (⨆ i : ({e} : Set M.E), R.space i.1 : Submodule K R.V) = R.space e := by
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rw [Set.mem_singleton_iff.mp i.2]
    · exact le_iSup (fun i : ({e} : Set M.E) ↦ R.space i.1) ⟨e, rfl⟩
  have hdim := congrArg (fun W : Submodule K R.V ↦ Module.finrank K W) hs
  rw [← hdim]
  simpa only [Set.image_singleton] using R.finrank_eq ({e} : Set M.E)

/-- In any multilinear representation, a loop is represented by the zero subspace. -/
public theorem MultilinearRepresentation.space_eq_bot_of_isLoop
    (R : MultilinearRepresentation K M) {e : M.E} (he : M.IsLoop e.1) : R.space e = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [R.finrank_space, he.eRk_eq]
  simp

/-- A multilinear representation is a strict arrangement at its scale exactly when the matroid
is loopless. Divisibility of every subspace-sum dimension follows from the rank identity. -/
public theorem MultilinearRepresentation.isCArrangement_iff
    (R : MultilinearRepresentation K M) : IsCArrangement R.scale R.space ↔ M.Loopless := by
  constructor
  · intro h
    apply loopless_iff_forall_not_isLoop.mpr
    intro e he heLoop
    let i : M.E := ⟨e, he⟩
    have hdim := h.2.1 i
    rw [R.space_eq_bot_of_isLoop heLoop, finrank_bot] at hdim
    exact R.scale_pos.ne' hdim.symm
  · intro h
    refine ⟨R.scale_pos, fun e ↦ ?_, fun S ↦ ?_⟩
    · have he := (loopless_iff_forall_isNonloop.mp h) e.1 e.2
      rw [R.finrank_space, he.eRk_eq]
      simp
    · exact ⟨(M.eRk (Subtype.val '' S)).toNat, R.finrank_eq S⟩

/-- A loopless finite matroid is multilinear over `K` precisely when it admits a strict
`c`-arrangement representation over `K` for some `c`. -/
public theorem isMultilinearOver_iff_exists_cArrangement [M.Loopless] :
    IsMultilinearOver K M ↔ ∃ c, HasCArrangementRepresentation K M c := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.scale, R, rfl, R.isCArrangement_iff.mpr inferInstance⟩
  · rintro ⟨_, R, _, _⟩
    exact ⟨R⟩

end Matroid
