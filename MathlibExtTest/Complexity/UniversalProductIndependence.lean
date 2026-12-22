/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniversalProductIndependence
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

open MvPolynomial

example {n : ℕ} (f g : BoolCube n → Bool) (i : Fin n)
    (hf : 0 < (multilinearExtension f).degreeOf i) (hg : 0 < (multilinearExtension g).degreeOf i) :
    ∃ p : Fin n → ℝ, (∀ j,
      p j∈Set.Ioo (0:ℝ) 1) ∧ eval p (multilinearExtension (fun x => f x && g x)) ≠
      eval p (multilinearExtension f)*eval p (multilinearExtension g) := by
  by_contra! none
  have sep := (universal_product_independence f g).1.mp (fun p h => none p h) i
  rcases sep with e|e <;> omega
