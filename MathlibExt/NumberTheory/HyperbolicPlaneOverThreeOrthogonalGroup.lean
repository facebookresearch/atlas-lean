/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# The split orthogonal plane over the field of three elements

## References
* P. L. Clark, [*Quadratic Forms Chapter I: Witt's Theory*](https://web.archive.org/web/20210107203631id_/http://math.uga.edu/~pete/quadraticforms.pdf),
  Theorem 8.10(a), p. 26.
-/

namespace MetaMathlibExt
open Matrix
private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)
private abbrev V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
private def swap : Mˣ := ⟨!![0,1;1,0], !![0,1;1,0], by decide +kernel, by decide +kernel⟩
private def sign : Mˣ := ⟨-1, -1, by simp, by simp⟩
private def rep (v : V) : Mˣ :=
  (if v.1 = 1 then 1 else sign) * (if v.2 = 1 then 1 else swap)
private def morphism : V →* Mˣ where
  toFun := rep
  map_one' := by decide +kernel
  map_mul' := by decide +kernel
private def preserves (m : M) : Prop := ∀ x y : ZMod 3,
  (m 0 0 * x + m 0 1 * y) * (m 1 0 * x + m 1 1 * y) = x * y

/-- **The full orthogonal group of the hyperbolic plane over three is the Klein four-group.**
On the two-dimensional vector space over $\mathbb F_3$, write the split quadratic form as
$q(x,y)=xy$. The group of all invertible matrices preserving $q$ is isomorphic to the
product of two cyclic groups of order two, and equals its own center.

Source: P. L. Clark, [*Quadratic Forms Chapter I: Witt's Theory*](https://web.archive.org/web/20210107203631id_/http://math.uga.edu/~pete/quadraticforms.pdf),
Theorem 8.10(a), p. 26, identifies this exceptional orthogonal group and its center. -/
public theorem hyperbolic_plane_over_three_orthogonal_klein_four :
    ∃ G : Subgroup (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ,
      (∀ m, m ∈ G ↔ ∀ x y : ZMod 3,
        (m.val 0 0 * x + m.val 0 1 * y) * (m.val 1 0 * x + m.val 1 1 * y) = x * y) ∧
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      Subgroup.center G = ⊤ := by
  have inj : Function.Injective morphism := by decide +kernel
  let e := MonoidHom.ofInjective inj
  refine ⟨morphism.range, ?_, ⟨e.symm⟩, ?_⟩
  · intro m; change m ∈ morphism.range ↔ preserves m.val
    constructor
    · rintro ⟨v, rfl⟩
      exact (show ∀ v : V, preserves (morphism v).val by unfold preserves; decide +kernel) v
    · intro hm
      have table : ∀ a : M, preserves a → ∃ v : V, (morphism v).val = a := by
        unfold preserves; decide +kernel
      obtain ⟨v,hv⟩ := table _ hm; exact ⟨v,Units.ext hv⟩
  · apply top_unique; intro a _; rw [Subgroup.mem_center_iff]
    intro b; apply e.symm.injective; simp only [map_mul]; exact mul_comm ..

end MetaMathlibExt
