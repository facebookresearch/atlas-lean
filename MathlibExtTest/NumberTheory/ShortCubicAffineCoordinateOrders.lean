/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShortCubicAffineCoordinateOrders

#print axioms MathlibExt.NumberTheory.short_cubic_affine_coordinate_orders

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing in
/-- At the origin, $x$ has order $2$, $y$ has order $1$ and $y$ is the uniformizer. -/
example {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)] [DecidableEq K] (W : Affine K)
    [W.IsElliptic] [W.IsShortNF] (point : W.Equation 0 0) :
    ∃ prime : (XYIdeal W 0 (C 0)).IsPrime,
      @MathlibExt.NumberTheory.HasAffineCoordinateOrders W.CoordinateRing _ _ _ prime
        (XClass W 0) (YClass W 0) (YClass W 0) 2 1 := by
  simpa using MathlibExt.NumberTheory.short_cubic_affine_coordinate_orders W 0 0 point

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing in
/-- At a point $(0,b)$ with $b \ne 0$, $x$ has order $1$, $y$ has order $0$ and $x$ is the
uniformizer. -/
example {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)] [DecidableEq K] (W : Affine K)
    [W.IsElliptic] [W.IsShortNF] (b : K) (hb : b ≠ 0) (point : W.Equation 0 b) :
    ∃ prime : (XYIdeal W 0 (C b)).IsPrime,
      @MathlibExt.NumberTheory.HasAffineCoordinateOrders W.CoordinateRing _ _ _ prime
        (XClass W 0) (YClass W 0) (XClass W 0) 1 0 := by
  simpa [hb] using MathlibExt.NumberTheory.short_cubic_affine_coordinate_orders W 0 b point
