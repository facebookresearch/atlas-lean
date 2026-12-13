/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorialAbundancy

open MetaMathlibExt

example : ∃ m : ℕ, 0 < m ∧ 100 < m.abundancyIndex := exists_lt_abundancy_index 100
