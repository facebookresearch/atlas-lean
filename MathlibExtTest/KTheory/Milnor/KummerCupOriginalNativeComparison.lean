/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.KTheory.Milnor.KummerCupOriginalNativeComparison
import MathlibExt.KTheory.Milnor.NormResidue.DegreeOneComparison

/-! # Clients of the Kummer cup and original native norm-residue comparison -/

noncomputable section

open CategoryTheory MilnorK

variable (F : Type) [Field F] (ell n : ℕ) (hell : IsUnit (ell : F))

private theorem finiteKummerCupCompatibility (L : FiniteGaloisKummerLayer F) (a : Fin (n + 1) → Fˣ)
    (d : Fin (n + 1) → Lˣ)
    (hpow : ∀ i, (d i : L) ^ ell = algebraMap F L (a i : F)) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (finiteGaloisKummerLayerIteratedCupToContinuous F ell L n
        (kernelKummerIteratedCupClassZMod F L ell n (fun i => (a i : F)) d hpow)) =
    OriginalNative.tensorSymbol F (SeparableClosure F) ell hell (n + 1) (fun i => Additive.ofMul (a i)) :=
  retainedOriginalNormResidueCohomologyMap_finiteKummerIteratedCup F ell hell L n a d hpow

private theorem integralKummerLiftCompatibility (x : MilnorK F (n + 1)) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (fieldUnitsContinuousKummerIteratedCupLift F ell n hell.ne_zero x) =
    OriginalNative.normResidueIntegral F ell hell (n + 1) x :=
  retainedOriginalNormResidueCohomologyMap_kummerIteratedCupLift F ell hell n x

private theorem modularKummerLiftCompatibility (q : MilnorKRing.DegreeMod F (n + 1) ell) :
    retainedOriginalNormResidueCohomologyMap F ell (n + 1) (n + 1)
      (fieldUnitsContinuousKummerIteratedCupModLift F ell n hell.ne_zero q) =
    OriginalNative.normResidueMap F ell hell (n + 1) q :=
  retainedOriginalNormResidueCohomologyMap_kummerIteratedCupModLift F ell hell n q

private theorem nativeBijectivityTransfer :
    Function.Bijective (fieldUnitsContinuousKummerIteratedCupModLift F ell n hell.ne_zero) ↔
      Function.Bijective (OriginalNative.normResidueMap F ell hell (n + 1)) :=
  fieldUnitsContinuousKummerIteratedCupModLift_bijective_iff_originalNative F ell hell n

private theorem nativeDegreeOneOverRat :
    let h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    Function.Bijective (OriginalNative.normResidueMap ℚ 2 h2 1) := by
  intro h2
  exact (fieldUnitsContinuousKummerIteratedCupModLift_bijective_iff_originalNative ℚ 2 h2 0).mp
    (fieldUnitsContinuousKummerIteratedCupModLift_zero_bijective ℚ 2 h2.ne_zero)
