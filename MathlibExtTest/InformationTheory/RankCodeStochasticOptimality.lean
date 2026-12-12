/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RankCodeStochasticOptimality

open InformationTheory

-- The maximizing policy is not allowed to change with the cutoff or the competing encoder.
example (p : PMF (Fin 3)) (h : Antitone p) := rank_code_stochastic_optimality p h
