/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.Pure

/-!
# The elementwise criterion for pure ideals

* `Ideal.pure_iff_forall_exists_eq_mul`: an ideal `I` of a commutative ring is pure, that is,
  `R ⧸ I` is flat, if and only if every `x ∈ I` satisfies `x = x * y` for some `y ∈ I`.

Mathlib's `Ideal.exists_eq_mul_of_pure` is the forward direction. For the converse,
`Ideal.Pure.of_inf_eq_mul` reduces purity to `I ⊓ J = I * J` for finitely generated `J`: for
`x ∈ I ⊓ J`, `x = x * y = y * x ∈ I * J`.

Reference: the Stacks project, Algebra, Lemma 10.108.2 (Tag 04PS), the equivalence of (1) and (5).
-/

@[expose] public section

namespace Ideal

/-- **Elementwise criterion for pure ideals.** An ideal `I` of a commutative ring `R` is pure, that
is, `R ⧸ I` is a flat `R`-module, if and only if for every `x ∈ I` there is `y ∈ I` with
`x = x * y`. This is the Stacks project, Algebra, Lemma 10.108.2 (Tag 04PS), the equivalence of (1)
and (5). -/
theorem pure_iff_forall_exists_eq_mul {R : Type*} [CommRing R] (I : Ideal R) :
    I.Pure ↔ ∀ x ∈ I, ∃ y ∈ I, x = x * y := by
  refine ⟨fun _ x hx => exists_eq_mul_of_pure hx, fun h => ?_⟩
  refine Pure.of_inf_eq_mul I fun J _ => le_antisymm (fun x hx => ?_) mul_le_inf
  obtain ⟨y, hy, hxy⟩ := h x hx.1
  have hmem : y * x ∈ I * J := Ideal.mul_mem_mul hy hx.2
  rwa [mul_comm y x, ← hxy] at hmem

end Ideal
