/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommutingAdditivePolynomialsAndTheHayesCurveRelationOverEightElements

import Mathlib

open MetaMathlibExt

example (K : Type) [Field K] [Fintype K] [CharP K 2] (h : Fintype.card K = 8) :=
  commuting_additive_polynomials_and_the_hayes_curve_relation_over_eight_elements K h
