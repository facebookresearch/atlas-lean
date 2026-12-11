/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.WiedemannTower

/-!
# Tests for Wiedemann towers of binary fields

Height one is the field with four elements and height two the field with
sixteen; the inclusion of height zero into height one is injective but not
surjective. The two monomials at height one are `1` and the new generator, and
the unique binary coefficients assemble into a bijection onto height one.

Sources: Doug Wiedemann, *An Iterated Quadratic Extension of GF(2)*, Fibonacci Quarterly
(1988); Benjamin E. Diamond and Jim Posen, *Succinct Arguments over Towers of Binary Fields*,
EUROCRYPT (2025), IACR ePrint 2023/1784.
-/

namespace MathlibExtTest.ComputerScience.WiedemannTower

open _root_.WiedemannTower

example : Nat.card (Tower 0) = 2 := by
  have h := (binaryFields 0).2.1
  norm_num at h
  exact h

example : Nat.card (Tower 1) = 4 := by
  have h := (binaryFields 1).2.1
  norm_num at h
  exact h

example : Nat.card (Tower 2) = 16 := by
  have h := (binaryFields 2).2.1
  norm_num at h
  exact h

example : IsField (Tower 1) := (binaryFields 1).1

example : IsField (Tower 2) := (binaryFields 2).1

example : Fintype.card (Finset (Fin 1)) = 2 := by
  have h := (binaryFields 1).2.2.2.1
  rw [h]
  norm_num

example : Fintype.card (Finset (Fin 2)) = 4 := by
  have h := (binaryFields 2).2.2.2.1
  rw [h]
  norm_num

example : Function.Injective (inclusion 0) := (binaryFields 0).2.2.1

example : ¬ Function.Surjective (inclusion 0) := by
  intro hsurj
  have hfin : Finite (Tower 0) := inferInstanceAs (Finite (ZMod 2))
  have hle := @Nat.card_le_card_of_surjective (Tower 0) (Tower 1) hfin _ hsurj
  have h1 : Nat.card (Tower 1) = 4 := by
    have h := (binaryFields 1).2.1
    norm_num at h
    exact h
  have h0 : Nat.card (Tower 0) = 2 := by
    have h := (binaryFields 0).2.1
    norm_num at h
    exact h
  rw [h1, h0] at hle
  norm_num at hle

example : monomial 1 ∅ = 1 := Finset.prod_empty

example : monomial 1 {0} = generator 1 0 := Finset.prod_singleton _ _

example : generator 1 0 = (stage 1).previous := by
  change generator (0 + 1) (Fin.last 0) = (stage (0 + 1)).previous
  simp only [generator, Fin.lastCases_last]

example : ∃ b : Module.Basis (Finset (Fin 1)) (ZMod 2) (Tower 1),
    b ∅ = 1 ∧ b {0} = generator 1 0 := by
  obtain ⟨b, hb_vals, _⟩ := (binaryFields 1).2.2.2.2
  refine ⟨b, ?_, ?_⟩
  · rw [hb_vals ∅]
    exact Finset.prod_empty
  · rw [hb_vals {0}]
    exact Finset.prod_singleton _ _

example : ∃ b : Module.Basis (Finset (Fin 1)) (ZMod 2) (Tower 1),
    Function.Bijective (fun c : Finset (Fin 1) → ZMod 2 => ∑ S, c S • b S) := by
  obtain ⟨b, _, hb_uniq⟩ := (binaryFields 1).2.2.2.2
  refine ⟨b, (Function.bijective_iff_existsUnique _).mpr (fun x => ?_)⟩
  simpa [eq_comm] using hb_uniq x

example (x : Tower 2) : ∃ b : Module.Basis (Finset (Fin 2)) (ZMod 2) (Tower 2),
    ∃! c : Finset (Fin 2) → ZMod 2, x = ∑ S, c S • b S := by
  obtain ⟨b, _, hb_uniq⟩ := (binaryFields 2).2.2.2.2
  exact ⟨b, hb_uniq x⟩

end MathlibExtTest.ComputerScience.WiedemannTower
