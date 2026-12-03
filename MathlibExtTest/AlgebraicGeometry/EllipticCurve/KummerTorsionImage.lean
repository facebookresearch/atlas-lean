/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerTorsionImage

/-!
# The image of the cohomology of the torsion of an elliptic curve

Membership in the `m`-torsion of `H¹` read through the range statement, over an algebraically
closed integral extension and over the algebraic closure.
-/

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace MathlibExtTest.KummerTorsionImage

section Galois

variable {K : Type u} [Field K] (W' : WeierstrassCurve.Affine K) (L : Type u) [Field L]
  [Algebra K L] [DecidableEq L] [LocallyCompactSpace Gal(L/K)] [IsAlgClosed L]
  [Algebra.IsIntegral K L] [W'.IsElliptic]

example {m : ℕ} (hm : m ≠ 0)
    (x : (continuousCohomology 1 (W'.pointsTopRep L)).toModuleCat) :
    (∃ y, (ContinuousCohomology.map (X := W'.torsionTopRep L m) (.id _)
        (W'.torsionTopRepι L m) 1).hom y = x) ↔ x ∈ Submodule.torsionBy ℤ _ (m : ℤ) :=
  LinearMap.mem_range.symm.trans (SetLike.ext_iff.1 (W'.range_map_torsionTopRepι L hm 1) x)

example (n : ℕ) (y : (continuousCohomology n (W'.torsionTopRep L 2)).toModuleCat) :
    ((2 : ℕ) : ℤ) • (ContinuousCohomology.map (X := W'.torsionTopRep L 2) (.id _)
      (W'.torsionTopRepι L 2) n).hom y = 0 := by
  have hy := W'.range_map_torsionTopRepι L two_ne_zero n ▸ LinearMap.mem_range_self _ y
  exact (int_smul_eq_zsmul _ _ _).symm.trans ((Submodule.mem_torsionBy_iff _ _).1 hy)

end Galois

section Absolute

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [DecidableEq (AlgebraicClosure K)]
  [LocallyCompactSpace (Field.absoluteGaloisGroup K)] [W.IsElliptic]

example {m : ℕ} (hm : m ≠ 0) :
    LinearMap.range (ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1).hom.toLinearMap =
      Submodule.torsionBy ℤ (continuousCohomology 1 W.galoisPoints) m :=
  W.range_map_torsionTopRepι hm 1

end Absolute

end MathlibExtTest.KummerTorsionImage
