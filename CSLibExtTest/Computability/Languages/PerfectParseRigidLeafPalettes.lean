/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PerfectParseRigidLeafPalettes
public meta import CSLibExt.Computability.Languages.PerfectParseRigidLeafPalettes

open RigidPalette
example : ¬Free (k:=1) 1 ((0,0) : Fin 1 × Fin 1) := fun h => h.2.2 rfl
