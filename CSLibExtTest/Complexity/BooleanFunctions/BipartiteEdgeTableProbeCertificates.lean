/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.BipartiteEdgeTableProbeCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.BipartiteEdgeTableProbeCertificates

open Biprobe Finset
example : sameSide ({0} : Finset (Fin 3))={{1,2}} := by decide
example : Bip ({{0,1},{0,2}} : Finset (Finset (Fin 3))) := by
  refine ⟨{0},?_⟩; decide
