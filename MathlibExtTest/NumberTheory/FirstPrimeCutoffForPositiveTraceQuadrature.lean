/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstPrimeCutoffForPositiveTraceQuadrature

import Mathlib

open MetaMathlibExt

example : ∃ v : Fin 4 → ℚ, 0 < v 3 :=
  ⟨_, (first_prime_cutoff_for_positive_trace_quadrature.2.1 3).2⟩
