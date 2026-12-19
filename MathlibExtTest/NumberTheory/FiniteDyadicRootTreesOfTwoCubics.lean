/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteDyadicRootTreesOfTwoCubics

open MetaMathlibExt

example : {x : ZMod 256 | x^3-x^2-2*x-8=0}={84,86,87,212,214} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,H⟩ :=
    the_finite_dyadic_root_trees_of_two_cubics_with_the_same_reduction
  exact H
