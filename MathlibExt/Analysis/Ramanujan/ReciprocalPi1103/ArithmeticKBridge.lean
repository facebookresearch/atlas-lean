/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Russell29K
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellKPullback

/-!
# Bridge to `Legendre14.RussellK`

`Legendre14.RussellK` is the same polynomial as `Guillera1103.Russell29K.Kpoly`, so it vanishes
on the real zero set of Guillera's `P`. Here it is evaluated at `S, U` and their iterates under
`D = P_v ∂_u - P_u ∂_v`.
-/

@[expose] public section

namespace Guillera1103.Russell29K

open PolyCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem RussellK_eq_Kpoly (S U S1 S2 S3 U1 U2 U3 : ℝ) :
    Legendre14.RussellK S U S1 S2 S3 U1 U2 U3 = Kpoly S U S1 S2 S3 U1 U2 U3 := by
  unfold Legendre14.RussellK Legendre14.RussellK0 Legendre14.RussellK1 Legendre14.RussellK2
    Legendre14.RussellK3 Legendre14.RussellK4 Legendre14.RussellK5 Legendre14.RussellK6
    Legendre14.RussellK7 Legendre14.RussellK8 Legendre14.RussellK9 Legendre14.RussellK10
    Legendre14.RussellK11 Legendre14.RussellK12 Kpoly
  ring

/-- `RussellK(S, U, DS, D²S, D³S, DU, D²U, D³U) = P · Q` on `ℝ²`. -/
private theorem RussellK_eq_P_mul_Q (u v : ℝ) :
    Legendre14.RussellK (Sf u v) (Uf u v) (Dop Sf u v) (Dop (Dop Sf) u v)
      (Dop (Dop (Dop Sf)) u v) (Dop Uf u v) (Dop (Dop Uf) u v) (Dop (Dop (Dop Uf)) u v) =
      P u v * Q u v := by
  rw [RussellK_eq_Kpoly]; exact Kexpr_eq_P_mul_Q u v

/-- **`RussellK ≡ 0 (mod P)`.** -/
theorem RussellK_vanishes_on_P (u v : ℝ) (h : P u v = 0) :
    Legendre14.RussellK (Sf u v) (Uf u v) (Dop Sf u v) (Dop (Dop Sf) u v)
      (Dop (Dop (Dop Sf)) u v) (Dop Uf u v) (Dop (Dop Uf) u v) (Dop (Dop (Dop Uf)) u v) = 0 := by
  rw [RussellK_eq_P_mul_Q, h, zero_mul]

/-- The same vanishing, with the list normal forms of the tangent iterates. -/
theorem RussellK_lists_vanish (u v : ℝ) (h : P u v = 0) :
    Legendre14.RussellK (evalM (flat Srows) u v) (evalM (flat Urows) u v)
      (evalM (flat S1rows) u v) (evalM (flat S2rows) u v) (evalM (flat S3rows) u v)
      (evalM (flat U1rows) u v) (evalM (flat U2rows) u v) (evalM (flat U3rows) u v) = 0 := by
  have := RussellK_vanishes_on_P u v h
  rwa [D3S, D2S, DS, D3U, D2U, DU, Sf_eq, Uf_eq] at this

end Guillera1103.Russell29K
