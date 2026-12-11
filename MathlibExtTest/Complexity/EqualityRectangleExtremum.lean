/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.EqualityRectangleExtremum
public meta import MathlibExt.Complexity.EqualityRectangleExtremum

open EqualRectangle
#guard score (Finset.univ : Finset (Fin 3)) Finset.univ == 3
#guard score ({0}:Finset (Fin 3)) {0} == -1
#guard score ({0}:Finset (Fin 3)) {1,2} == 2
