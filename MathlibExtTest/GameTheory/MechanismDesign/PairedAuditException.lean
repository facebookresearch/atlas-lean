/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PairedAuditException
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedAuditException

example : (cover (Equiv.refl (Fin 2)) (fun _ => 1 / 3) (fun _ => 1 / 6) 0).1=1 / 2 := by
  norm_num [cover]
