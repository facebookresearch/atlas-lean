/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AddressBitCertificateSubcubes
public meta import CSLibExt.Complexity.BooleanFunctions.AddressBitCertificateSubcubes

open AddressCert
private def x (_ : Fin 2) := false
#guard (cube x ∅).card == 4
#guard (cube x {0}).card == 2
#guard (cube x Finset.univ).card == 1
private def tab (y : Fin 2 → Bool) := y 0
example : Cert x tab {0} (cube x {0}) := by
  apply ((classify x tab).1 ..).2; refine ⟨fun _ h => h,?_⟩
  intro y h; simpa [cube,tab] using h
example : ¬Cert x tab ∅ Finset.univ := by
  intro c; have h := (((classify x tab).1 ..).1 c).2 (fun _ => true) (by simp [cube])
  contradiction
