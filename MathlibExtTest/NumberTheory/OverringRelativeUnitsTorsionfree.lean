/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverringRelativeUnitsTorsionfree

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

open MetaMathlibExt

example (T : Subalgebra ℤ ℚ) (q : Tˣ ⧸ (Units.map (algebraMap ℤ T).toMonoidHom).range)
    (h : q ^ 2 = 1) : q = 1 :=
  overring_relative_units_torsionfree ℤ ℚ T q 2 (by decide) h
