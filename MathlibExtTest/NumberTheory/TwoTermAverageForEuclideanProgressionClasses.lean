/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoTermAverageForEuclideanProgressionClasses

open MetaMathlibExt

example : (∑ n ∈ Finset.Icc 1 1000, Nat.card {u : (ZMod n)ˣ // u ^ 2 = 1}) = 4776 :=
  two_term_average_of_euclidean_progression_classes.2.2
