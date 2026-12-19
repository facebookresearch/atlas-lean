/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianRayCoordinatesModuloThirtyFive

import Mathlib

example : ∃ f : ZMod 4 × ZMod 4 × ZMod 48 → QuadraticAlgebra (ZMod 35) (-1) 0,
    Function.Injective f := by
  obtain ⟨f, hi, _⟩ := MetaMathlibExt.gaussian_ray_coordinates_modulo_thirty_five
  exact ⟨f, hi⟩
