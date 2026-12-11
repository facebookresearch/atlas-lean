/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.CyclicTor
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology

open CategoryTheory ModuleCat.CyclicTor AlgebraicTopology

noncomputable section

private abbrev ZN (n : ℕ) := ModuleCat.of ℤ (ZMod n)
private abbrev T (n m : ℕ) := ((Tor' (ModuleCat ℤ) 1).obj (ZN n)).obj (ZN m)

private def reduce {m n : ℕ} (h : n ∣ m) : ZN m ⟶ ZN n :=
  ModuleCat.ofHom (ZMod.castHom h (ZMod n)).toAddMonoidHom.toIntLinearMap

-- Reduction 4 → 2 multiplies the degree-one coordinate by two, not by one. Changing the
-- second coefficient from ℤ/8 to ℤ/4 then kills the resulting nonzero class.
example : ∃ x : T 4 8,
    let y := (((Tor' (ModuleCat ℤ) 1).map (reduce (by decide : 2 ∣ 4))).app (ZN 8)).hom x
    (equivTorsion 4 (ZN 8) x).val = 2 ∧ (equivTorsion 2 (ZN 8) y).val = 4 ∧ y ≠ 0 ∧
      (((Tor' (ModuleCat ℤ) 1).obj (ZN 2)).map (reduce (by decide : 4 ∣ 8))).hom y = 0 := by
  let z : (nsmulAddMonoidHom (α := ZMod 8) 4).ker := ⟨2, by decide⟩
  let x := (equivTorsion 4 (ZN 8)).symm z
  refine ⟨x, ?_⟩
  let y := (((Tor' (ModuleCat ℤ) 1).map (reduce (by decide : 2 ∣ 4))).app (ZN 8)).hom x
  have hx : equivTorsion 4 (ZN 8) x = z := AddEquiv.apply_symm_apply ..
  have hy : (equivTorsion 2 (ZN 8) y).val = 4 := by
    rw [show (equivTorsion 2 (ZN 8) y).val = _ from
      equivTorsion_map_cyclic 4 2 1 2 (by decide) (reduce (by decide)) rfl (ZN 8) x, hx]
    decide
  refine ⟨congrArg Subtype.val hx, hy, ?_, ?_⟩
  · intro hz
    change y = 0 at hz
    rw [hz, map_zero] at hy
    exact (show (0 : ZMod 8) ≠ 4 by decide) hy
  · apply (equivTorsion 2 (ZN 4)).injective
    apply Subtype.ext
    rw [equivTorsion_natural, map_zero, hy]
    decide

private abbrev topSphere (k : ℕ) : AddCommGrpCat.{0} :=
  ((singularHomologyFunctor AddCommGrpCat.{0} (k + 1)).obj (AddCommGrpCat.of ℤ)).obj
    (TopCat.sphere.{0} (k + 1))

-- The top integral homology of a positive-dimensional sphere has no cyclic Tor contribution.
example (k n : ℕ) [NeZero n] :
    Subsingleton (((Tor' (ModuleCat ℤ) 1).obj (ZN n)).obj (ModuleCat.of ℤ (topSphere k))) := by
  let e : topSphere k ≃+ ℤ :=
    (sphereHomologyDiagonalIso (AddCommGrpCat.of ℤ) (k + 1) (by omega)).addCommGroupIsoToAddEquiv
  let F := equivTorsion n (ModuleCat.of ℤ (topSphere k))
  have h (a : (nsmulAddMonoidHom (α := topSphere k) n).ker) : a.val = 0 := by
    apply e.injective
    rw [map_zero]
    have ha : n • e a.val = 0 := by
      rw [← map_nsmul]
      exact (congrArg e a.property).trans e.map_zero
    simpa only [nsmul_eq_mul, mul_eq_zero, Int.natCast_ne_zero.mpr (NeZero.ne n), false_or] using ha
  exact ⟨fun a b ↦ F.injective (Subtype.ext ((h (F a)).trans (h (F b)).symm))⟩

end
