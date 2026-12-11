/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.UniformCliqueFirstMoment
public meta import MathlibExt.Complexity.UniformCliqueFirstMoment

import Mathlib.Data.Fintype.Basic
open CliqueMoment
private def s : Finset (Fin 3) := Finset.univ
#guard (graphs s).card == 8
#guard ((graphs s).filter (fun E => s.powersetCard 2 ⊆ E)).card == 1
example := incidence s 2
