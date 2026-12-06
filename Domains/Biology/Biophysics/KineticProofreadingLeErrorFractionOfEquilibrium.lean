/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# No proofreading at equilibrium

This module defines the error fraction of scheme [4] and proves that it is at least
`kC / kD` when all eight rates are positive, the on-rates and reverse entry rates agree,
`lC / lD = kC / kD < 1`, and the backward rate satisfies the equilibrium constraint.
The proof cross-multiplies positive denominators and cancels terms using the ratio and
equilibrium identities, leaving a positive product.

Sources: J. J. Hopfield, "Kinetic proofreading: a new mechanism for reducing errors in
biosynthetic processes requiring high specificity", Proc. Natl. Acad. Sci. USA 71 (1974)
4135–4139, Eqs. [1]–[6]; Eqs. [9]–[10] for the driven scheme, which is not stated.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.KineticProofreadingWanted

/-- The error fraction of scheme [4] (Eq. [5]). -/
noncomputable def errorFraction (kC kD kOnC kOnD m' m lC lD l'C l'D W : ℝ) : ℝ :=
  (l'D * (kD + m') + m' * kOnD) * ((kC + m') * (W + lC) + kC * m) /
    (((kD + m') * (W + lD) + kD * m) * (l'C * (kC + m') + m' * kOnC))

/-- **No proofreading at equilibrium** (Hopfield 1974, Eq. [6]). Let `k' , k_C, k_D, m', l_C,
l_D, l', W > 0` with `k'_C = k'_D = k'`, `l'_C = l'_D = l'`, `l_C / l_D = k_C / k_D = f₀ < 1`
(the correct substrate `C` dissociates more slowly), and let `m` be fixed by the equilibrium
constraint `m'/m = l' k_C / (l_C k')`, that is `m = m' l_C k' / (l' k_C)`. Then the error
fraction of Eq. [5] is at least `f₀ = k_C / k_D`.

Source: Hopfield (1974), Eqs. [5]–[6]. -/
public theorem le_errorFraction_of_equilibrium (kOn kC kD m' lC lD l' W : ℝ) (hkOn : 0 < kOn)
    (hkC : 0 < kC) (hkD : 0 < kD) (hm' : 0 < m') (hlC : 0 < lC) (hlD : 0 < lD) (hl' : 0 < l')
    (hW : 0 < W) (hratio : lC / lD = kC / kD) (hf₀ : kC / kD < 1) :
    kC / kD ≤ errorFraction kC kD kOn kOn m' (m' * lC * kOn / (l' * kC)) lC lD l' l' W := by
  let m := m' * lC * kOn / (l' * kC)
  let A := l' * (kC + m') + m' * kOn
  let B := l' * (kD + m') + m' * kOn
  let c := (kC + m') * (W + lC) + kC * m
  let d := (kD + m') * (W + lD) + kD * m
  have hm : 0 < m := div_pos (mul_pos (mul_pos hm' hlC) hkOn) (mul_pos hl' hkC)
  have hA : 0 < A := add_pos (mul_pos hl' (add_pos hkC hm')) (mul_pos hm' hkOn)
  have hd : 0 < d :=
    add_pos (mul_pos (add_pos hkD hm') (add_pos hW hlD)) (mul_pos hkD hm)
  have hratio' : lC * kD = kC * lD :=
    (div_eq_div_iff (ne_of_gt hlD) (ne_of_gt hkD)).mp hratio
  have heq : kC * m * l' = m' * lC * kOn := by
    change kC * (m' * lC * kOn / (l' * kC)) * l' = m' * lC * kOn
    calc
      kC * (m' * lC * kOn / (l' * kC)) * l' =
          (m' * lC * kOn / (l' * kC)) * (l' * kC) := by ring
      _ = m' * lC * kOn := div_mul_cancel₀ _ (ne_of_gt (mul_pos hl' hkC))
  have hid : B * c * kD - kC * (d * A) =
      W * (kD - kC) * (l' * (kC + m') * (kD + m') + m' ^ 2 * kOn) := by
    dsimp [A, B, c, d]
    linear_combination
      (l' * (kC + m') + m' * kOn) * (kD + m') * hratio' +
        kD * (kD - kC) * heq
  have hgap : 0 < kD - kC := sub_pos.mpr ((div_lt_one hkD).mp hf₀)
  have hfactor : 0 < l' * (kC + m') * (kD + m') + m' ^ 2 * kOn :=
    add_pos (mul_pos (mul_pos hl' (add_pos hkC hm')) (add_pos hkD hm'))
      (mul_pos (sq_pos_of_pos hm') hkOn)
  change kC / kD ≤ B * c / (d * A)
  apply (div_le_div_iff₀ hkD (mul_pos hd hA)).mpr
  exact sub_nonneg.mp (hid.symm ▸ le_of_lt (mul_pos (mul_pos hW hgap) hfactor))

end WantedExt.Biology.Biophysics.KineticProofreadingWanted
