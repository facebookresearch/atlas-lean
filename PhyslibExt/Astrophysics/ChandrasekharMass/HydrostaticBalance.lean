/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hydrostatic balance of a regular index-three profile

A rescaled regular index-three Lane–Emden profile satisfies Newtonian hydrostatic
equilibrium.

## i. Overview

Let `θ` be a regular index-three profile
(`PhyslibExt.Astrophysics.WhiteDwarf.IsRegularProfile`) and
`a = PhyslibExt.Astrophysics.WhiteDwarf.lengthScale K G ρc`. In dimensional variables the
density is `ρ(r) = ρc θ(r/a)³` and the pressure is `P(r) = K ρc^(4/3) θ(r/a)⁴`, which is
`K ρ^(4/3)` on the nonnegative profile. At every interior radius `r = a b`, `0 < b < z`,
the pressure satisfies `P'(r) = -G m(r) ρ(r) / r²`, where `m(r)` is the enclosed mass
`PhyslibExt.Astrophysics.WhiteDwarf.enclosedMass θ a ρc b`. The Lane–Emden equation in flux
form and `IsRegularProfile.massIntegral` give the mass term.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.hydrostaticBalance` : hydrostatic equilibrium of the
  rescaled profile.

## iii. Table of contents

- A. The pressure gradient
- B. Hydrostatic balance

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), §4.1 and equation (3.37).
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure* (1939), Chapter IV.
-/

@[expose] public section

open PhyslibExt.Astrophysics.WhiteDwarf Real Set

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-! ## A. The pressure gradient -/

/-- Chain rule for the rescaled pressure `C θ(s/a)⁴`. -/
private lemma pressureDeriv {θ : ℝ → ℝ} {a r d C : ℝ} (ht : HasDerivAt θ d (r / a)) :
    HasDerivAt (fun s : ℝ => C * θ (s / a) ^ 4) (C * (4 * θ (r / a) ^ 3 * (d * (1 / a)))) r := by
  have hin : HasDerivAt (fun s : ℝ => s / a) (1 / a) r := (hasDerivAt_id r).div_const a
  have hcomp : HasDerivAt (fun s : ℝ => θ (s / a)) (d * (1 / a)) r :=
    HasDerivAt.comp (h := fun s : ℝ => s / a) r ht hin
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using (hcomp.fun_pow 4).const_mul C

/-! ## B. Hydrostatic balance -/

/-- **Hydrostatic balance of an index-three polytrope** (Chandrasekhar 1939, Chapter IV).
For a regular index-three profile `θ` with first zero `z`, positive `K`, `G`, `ρc` and
`a = lengthScale K G ρc`, the pressure `P(r) = K ρc^(4/3) θ(r/a)⁴` satisfies
`P'(a b) = -G m ρ / (a b)²` at every `b ∈ (0, z)`. Here `ρ = ρc θ(b)³` and `m` is the
enclosed mass `enclosedMass θ a ρc b`, the integral of the physical density. On the
nonnegative profile `P = K (ρc θ³)^(4/3)`. -/
theorem hydrostaticBalance {θ : ℝ → ℝ} {z K G ρc : ℝ} (h : IsRegularProfile θ z) (hK : 0 < K)
    (hG : 0 < G) (hρ : 0 < ρc) {b : ℝ} (hb : b ∈ Ioo 0 z) :
    let a := lengthScale K G ρc
    HasDerivAt (fun r => K * ρc ^ (4 / 3 : ℝ) * θ (r / a) ^ 4)
      (-G * enclosedMass θ a ρc b * (ρc * θ b ^ 3) / (a * b) ^ 2) (a * b) := by
  dsimp only
  let a := lengthScale K G ρc
  have ha : 0 < a := lengthScale_pos hK hG hρ
  have ht : HasDerivAt θ (derivWithin θ (Icc 0 z) b) b :=
    ((h.differentiableOn b (Ioo_subset_Icc_self hb)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hb.1 hb.2)
  have hw : a * b / a = b := mul_div_cancel_left₀ _ ha.ne'
  have ht' : HasDerivAt θ (derivWithin θ (Icc 0 z) b) (a * b / a) := by
    rw [hw]
    exact ht
  have hd := pressureDeriv (C := K * ρc ^ (4 / 3 : ℝ)) (a := a) (r := a * b) ht'
  have hscale : a ^ 2 = (K / (π * G)) * ρc ^ (-(2 / 3 : ℝ)) := by
    dsimp [a, lengthScale]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hρ.le]
    norm_num
  have hscale' : π * G * a ^ 2 * ρc ^ 2 = K * ρc ^ (4 / 3 : ℝ) := by
    have hm : ρc ^ (-(2 / 3 : ℝ)) * ρc ^ 2 = ρc ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hρ]
      norm_num
    rw [hscale, ← hm]
    field_simp
  change HasDerivAt _ _ (a * b)
  convert hd using 1
  change -G * enclosedMass θ a ρc b * (ρc * θ b ^ 3) / (a * b) ^ 2 =
    K * ρc ^ (4 / 3 : ℝ) * (4 * θ (a * b / a) ^ 3 * (derivWithin θ (Icc 0 z) b * (1 / a)))
  rw [hw, enclosedMass_eq_dimensionless θ ha, h.massIntegral (Ioo_subset_Icc_self hb), ← hscale']
  field_simp [ha.ne', hb.1.ne']

end PhyslibExt.Astrophysics.WhiteDwarf

end
