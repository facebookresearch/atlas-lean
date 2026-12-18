/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.RamifiedIdealsNegSix

example : ¬(Ideal.span ({2, Zsqrtd.sqrtd} : Set (ℤ√(-6)))).IsPrincipal :=
  Zsqrtd.factor_six_ramified_nonprincipal.2.2.2.1
