/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerCohomology

/-!
# The Kummer map of an elliptic curve

The value of the Kummer map on a point, and consequences of its kernel and range: a point is in
the kernel exactly when it is an `m`-th multiple, the induced map on the quotient by the kernel is
injective, and a class is in the range exactly when its image in
`H¹(G_K, W(AlgebraicClosure K))` vanishes. The comparison with the generic Kummer sequence and
Kummer map of `W.galoisPoints`: the value of `WeierstrassCurve.pointsAddEquivInvariants`, the
connecting maps applied to a class, and the Kummer map through the generic one.
-/

open CategoryTheory TopRep
open scoped WeierstrassCurve.Affine Pointwise

universe u

namespace MathlibExtTest.KummerCohomology

variable {K : Type u} [Field K] [PerfectField K] [DecidableEq K]
  [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ}

example (hm : m ≠ 0) (P : (W.toAffine⁄K).Point) :
    W.kummerMap hm P = ContinuousCohomology.δ (W.kummer_contShortExact hm) 0 1 rfl
      ((ContinuousCohomology.zeroIso (W.kummerShortComplex m).X₃).inv
        ⟨WeierstrassCurve.Affine.Point.baseChange K (AlgebraicClosure K) P,
          (ContRepresentation.mem_invariants _).2 fun σ =>
            WeierstrassCurve.Affine.Point.map_baseChange (AlgEquiv.toAlgHom σ) P⟩) :=
  rfl

example (hm : m ≠ 0) (P : (W.toAffine⁄K).Point) :
    W.kummerMap hm P = 0 ↔ ∃ Q : (W.toAffine⁄K).Point, m • Q = P := by
  rw [← AddMonoidHom.mem_ker, W.ker_kummerMap hm, AddSubgroup.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨Q, _, h⟩ => ⟨Q, h⟩, fun ⟨Q, h⟩ => ⟨Q, trivial, h⟩⟩

example (hm : m ≠ 0) (Q : (W.toAffine⁄K).Point) : W.kummerMap hm (m • Q) = 0 :=
  AddMonoidHom.mem_ker.1 (W.ker_kummerMap hm ▸ AddSubgroup.smul_mem_pointwise_smul Q m ⊤ trivial)

example (hm : m ≠ 0) : Function.Injective (QuotientAddGroup.kerLift (W.kummerMap hm)) :=
  QuotientAddGroup.kerLift_injective _

example (hm : m ≠ 0) (c : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
    (continuousCohomology 1 (W.galoisTorsion m))) :
    c ∈ (W.kummerMap hm).range ↔ ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) 1)).hom c = 0 := by
  rw [W.range_kummerMap hm]
  exact LinearMap.mem_ker

example (P : (W.toAffine⁄K).Point) : W.kummerMap two_ne_zero (2 • P) = 0 :=
  AddMonoidHom.mem_ker.1
    (W.ker_kummerMap two_ne_zero ▸ AddSubgroup.smul_mem_pointwise_smul P 2 ⊤ trivial)

-- The comparison with the generic Kummer sequence of `W.galoisPoints`.

example (P : (W.toAffine⁄K).Point) :
    ((W.pointsAddEquivInvariants P).1 : (W.toAffine⁄(AlgebraicClosure K)).Point) =
      WeierstrassCurve.Affine.Point.baseChange K (AlgebraicClosure K) P :=
  rfl

example (hm : m ≠ 0) (x : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
    (continuousCohomology 0 W.galoisPoints)) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (.id _) (W.galoisPointsTorsionByIso m).hom 1)
      (ContinuousCohomology.δ
        (W.galoisPoints.kummerShortComplex_contShortExact (𝓜 := {m | m ≠ 0}) hm) 0 1 rfl x) =
      ContinuousCohomology.δ (W.kummer_contShortExact hm) 0 1 rfl x :=
  ConcreteCategory.congr_hom (W.δ_galoisPoints_comp_map_galoisPointsTorsionByIso_hom hm 0 1 rfl) x

example (hm : m ≠ 0) (P : (W.toAffine⁄K).Point) :
    W.kummerMap hm P = (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (.id _) (W.galoisPointsTorsionByIso m).hom 1)
      (W.galoisPoints.kummerMap (𝓜 := {m | m ≠ 0}) hm (W.pointsAddEquivInvariants P)) :=
  W.kummerMap_apply_eq_map_kummerMap hm P

end MathlibExtTest.KummerCohomology
