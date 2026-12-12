/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CornerLabelCertificates
public meta import MathlibExt.Combinatorics.CornerLabelCertificates

open CornerLabels
#guard locate (4,7) (2,3) (true,false) == (2,7)
#guard locate (4,7) (2,3) (false,true) == (4,4)
#guard separated (0,0) (2,3) (2,1) (1,1)
#guard !(separated (0,0) (2,3) (1,1) (1,1))
#guard separated (-3,-1) (1,1) (-2,0) (3,3)
example : Fintype.card (Fin 2 → Bool × Bool) = 16 := by decide
