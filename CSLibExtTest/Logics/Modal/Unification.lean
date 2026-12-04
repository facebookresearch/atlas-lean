/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Unification
import CSLibExt.Logics.Modal.UniversalModality

open Cslib.Modal
open Cslib.Modal.Hybrid

-- A variable can be replaced by a theorem of the nominal-free normal modal logic Ku.
example (a : ℕ) : Unifiable (Universal.Ku ℕ) (.atom a) := by
  apply (unifiable_atom_iff _ _).2
  exact ⟨_, (Universal.Ku.isNormal ℕ).k (.atom a) (.atom a)⟩

-- No assignment changes the named world. A two-world frame refutes global validity of a nominal.
example (i : ℕ) : ¬ Unifiable K.{0} (.nominal i) := by
  rw [unifiable_nominal_iff]
  intro h
  let M : Model Bool ℕ ℕ := ⟨⟨inferInstance, fun _ _ ↦ False, fun _ _ ↦ False⟩,
    fun _ _ ↦ False, fun _ ↦ true⟩
  exact Bool.noConfusion (h Bool M false)
