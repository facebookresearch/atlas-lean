/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinEulerProduct

open MetaMathlibExt.RankinEulerProduct

-- `F(1) = 1`.
example (a b : ℕ → ℂ) (N : ℕ) (σ : ℝ) : eulerTerm a b N σ 1 = 1 :=
  eulerTerm_one σ
