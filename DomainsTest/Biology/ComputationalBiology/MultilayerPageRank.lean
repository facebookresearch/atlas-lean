/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MultilayerPageRank

open WantedExt.Biology.MultilayerPageRankWanted

-- Ground values of the multilayer centrality vectors and matrices.
example : allOnesVec 2 3 (0, 0) = 1 := rfl

example : layerIndicator 2 3 0 (0, 0) = 1 := rfl

example : layerIndicator 2 3 0 (0, 1) = 0 := rfl

example : queryIndicator 2 3 0 {(0 : Fin 2)} (0, 0) = 1 := rfl

example (A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) :
    colBlockZero 2 3 A 0 = fun x y => if y.2 = 0 then A x y else 0 := rfl

example (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixSpectralRadius M = spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := rfl
