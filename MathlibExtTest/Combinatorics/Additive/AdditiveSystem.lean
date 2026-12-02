/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.AdditiveSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.Additive

namespace MathlibExtTest.Combinatorics.Additive.AdditiveSystem

private theorem sum_single_nat {ι : Type*} (i : ι) (x : ℕ) :
    (Finsupp.single i x).sum (fun _ a => a) = x :=
  Finsupp.sum_single_index (h := fun _ a => a) rfl

private theorem sum_fin_one (a : Fin 1 →₀ ℕ) : a.sum (fun _ n => n) = a 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]

-- One unrestricted coordinate gives a unique representation.
example : IsAdditiveSystem (fun _ : Fin 1 => (Set.univ : Set ℕ)) := by
  refine (isAdditiveSystem_iff_existsUnique _).mpr ⟨inferInstance, fun _ => Set.mem_univ _,
    fun _ => ⟨1, Set.mem_univ _, Nat.one_ne_zero⟩, fun x => ?_⟩
  refine ⟨Finsupp.single 0 x, ⟨fun _ => Set.mem_univ _, sum_single_nat 0 x⟩, fun a ha => ?_⟩
  have hs := sum_fin_one a
  apply Finsupp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  simpa using hs.symm.trans ha.2

-- Distinct representatives do not suffice if some element cannot be represented.
example : ¬ IsAdditiveSystem (fun _ : Fin 1 => ({0, 2} : Set ℕ)) := by
  intro h
  obtain ⟨a, ha, _⟩ := ((isAdditiveSystem_iff_existsUnique _).mp h).2.2.2 1
  have hv : a 0 = 1 := (sum_fin_one a).symm.trans ha.2
  have hm := ha.1 0
  change a 0 ∈ ({0, 2} : Set ℕ) at hm
  norm_num [hv] at hm

-- Two unrestricted coordinates can represent 1 in two different ways.
example : ¬ IsAdditiveSystem (fun _ : Fin 2 => (Set.univ : Set ℕ)) := by
  intro h
  obtain ⟨a, _, hu⟩ := ((isAdditiveSystem_iff_existsUnique _).mp h).2.2.2 1
  have h₀ : Finsupp.single (0 : Fin 2) (1 : ℕ) = a :=
    hu _ ⟨fun _ => Set.mem_univ _, sum_single_nat 0 1⟩
  have h₁ : Finsupp.single (1 : Fin 2) (1 : ℕ) = a :=
    hu _ ⟨fun _ => Set.mem_univ _, sum_single_nat 1 1⟩
  have hzero := congrArg (fun b : Fin 2 →₀ ℕ => b 0) (h₀.trans h₁.symm)
  norm_num [Finsupp.single_apply] at hzero

-- A member consisting only of zero violates the nonzero-element requirement.
example : ¬ IsAdditiveSystem (fun _ : Fin 1 => ({0} : Set ℕ)) := by
  intro h
  obtain ⟨x, hx, hne⟩ := h.2.2.1 0
  exact hne (Set.mem_singleton_iff.mp hx)

-- The sets must contain zero, even when the index type is finite.
example : ¬ IsAdditiveSystem (fun _ : Fin 1 => Set.Ici (1 : ℕ)) := by
  intro h
  exact (by decide : ¬ (1 : ℕ) ≤ 0) (h.2.1 0)

end MathlibExtTest.Combinatorics.Additive.AdditiveSystem
