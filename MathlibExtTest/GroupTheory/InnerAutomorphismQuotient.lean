/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InnerAutomorphismQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace MathlibExt.GroupTheory

private abbrev C₃ := Multiplicative (ZMod 3)

-- In the cyclic group of order three, even the nonidentity generator is central.
example : Multiplicative.ofAdd (1 : ZMod 3) ∈ Subgroup.center C₃ := by
  rw [Subgroup.mem_center_iff]
  exact fun g ↦ mul_comm g _

example : (MulAut.conj (G := C₃)).ker = ⊤ := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
  apply DFunLike.ext
  intro x
  simp [MulAut.conj_apply, mul_comm g x]

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

-- Conjugating (1 2) by (0 1) sends 0 to 2, not to 0.
example : MulAut.conj swap01 swap12 0 = 2 := by decide

example : swap01 ∉ Subgroup.center (Equiv.Perm (Fin 3)) := by
  intro h
  have heq := (Subgroup.mem_center_iff.mp h swap12)
  have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) heq
  have hne : (swap12 * swap01) 0 ≠ (swap01 * swap12) 0 := by decide
  exact hne h0

-- The noncentral transposition's coset maps to the computed inner automorphism.
example : ∃ e : (Equiv.Perm (Fin 3) ⧸ Subgroup.center (Equiv.Perm (Fin 3))) ≃*
    (MulAut.conj (G := Equiv.Perm (Fin 3))).range,
    (e (QuotientGroup.mk swap01) : MulAut (Equiv.Perm (Fin 3))) swap12 0 = 2 := by
  obtain ⟨_, e, he⟩ := ker_conj_and_quotient_center_equiv_range_conj (Equiv.Perm (Fin 3))
  exact ⟨e, by rw [he]; decide⟩

end MathlibExt.GroupTheory
