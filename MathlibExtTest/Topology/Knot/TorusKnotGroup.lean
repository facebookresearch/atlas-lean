/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Knot.TorusKnotGroup
import Mathlib.Tactic

open TorusKnot Set Function
namespace EuclideanTorusKnotTest

-- The (1, n) knot group is infinite cyclic: the first generator can be eliminated.
example (n : ℕ) (x : ↥((range (euclideanCurve 1 n))ᶜ)) :
    Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := euclidean (show Nat.Coprime 1 n by simp) x
  let b : PresentedGroup {coreRelator 1 n} := .of true
  let f : Bool → Multiplicative ℤ := fun k ↦ Multiplicative.ofAdd (if k then 1 else n)
  let F := PresentedGroup.toGroup (f := f) (rels := {coreRelator 1 n}) (by
    rintro r ⟨⟩; simp only [coreRelator, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
      pow_one]
    apply mul_inv_eq_one.mpr; change (n : ℤ) = n • (1:ℤ); simp)
  let G := zpowersHom _ b
  have h : (PresentedGroup.of false : PresentedGroup {coreRelator 1 n}) = b ^ n := by
    have eq := PresentedGroup.one_of_mem (rels := {coreRelator 1 n}) (x := coreRelator 1 n) rfl
    change (PresentedGroup.mk _) (FreeGroup.of false ^ 1 * (FreeGroup.of true ^ n)⁻¹) = 1 at eq
    rw [map_mul, map_inv, map_pow, pow_one, mul_inv_eq_one] at eq; exact eq
  refine ⟨e.trans (MonoidHom.toMulEquiv F G ?_ ?_)⟩
  · apply PresentedGroup.ext; rintro (_|_)
    · change G (F (.of false)) = _
      rw [show F (.of false) = f false from PresentedGroup.toGroup.of ..]
      exact (zpow_natCast b n).trans h.symm
    · change G (F b) = b; rw [show F b = f true from PresentedGroup.toGroup.of ..]; exact zpow_one b
  · apply MonoidHom.ext; intro z; change F (b ^ z.toAdd) = z
    rw [map_zpow, show F b = f true from PresentedGroup.toGroup.of ..]
    change z.toAdd • (1:ℤ) = z.toAdd; simp

end EuclideanTorusKnotTest
