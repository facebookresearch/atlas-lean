/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicShutterJitterAlias
import Mathlib.Tactic

open InformationTheory Real Set

-- A positive fourth-harmonic reading can leave two distinct damping values.
example (D t : ℝ) (ang : t∈Ioo (0:ℝ) (π/2)) (di : D∈Ioc (0:ℝ) 1)
    (r : D*(sin (2*t)/(2*sin t))^2=5/16) (s : D^2*|sin (4*t)/(2*sin (2*t))|=3/32) :
    D=3/4 ∨ D=3/8 := by
  have fits := ((dyadic_shutter_jitter_alias (5/16) (3/32) D t (by norm_num) ang).mp
    ⟨di,r,s⟩).2.2.2
  rcases fits with h|⟨_,h⟩
  · left; convert h using 1; norm_num
  · right; convert h using 1; norm_num
