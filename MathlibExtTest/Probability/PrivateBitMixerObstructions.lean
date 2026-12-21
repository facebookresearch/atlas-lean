/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateBitMixerObstructions
import Mathlib.Tactic

/-! # One-parameter affine calibration of finitely many real pairs

Source: Mikhail Lavrov, *Lecture 20: Fourier–Motzkin Elimination*, Math 482: Linear Programming,
University of Illinois at Urbana-Champaign, March 13, 2020, §2.1 (pp. 1–2),
<https://misha.fish/archive/docs/482-spring-2020/lecture20.pdf>. -/

open MathlibExt.Probability.PrivateBitMixerObstructions
namespace PrivateBitMixerObstructionsTest
-- Two opposite pairs: the equal-weight combination of each is zero.
example : mix (1/4) (-1/4) (1/2)=0 ∧ mix (-1/4) (1/4) (1/2)=0 := by norm_num [mix]
end PrivateBitMixerObstructionsTest
