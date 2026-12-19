/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

-- Use the insertion-sort equations for kernel evaluation of finite witness enumeration.
import all Mathlib.Data.List.Sort
import MathlibExt.Combinatorics.SimpleGraph.ModularHomReduction

open SimpleGraph SimpleGraph.ModularHom Finset

private abbrev path3 : SimpleGraph (Fin 3) := probe fun x y => decide (x.val + 1 = y.val)
private abbrev point := (⊥ : SimpleGraph (Fin 1))
private abbrev edge := (⊤ : SimpleGraph (Fin 2))
private def swapEnds (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 2 then 0 else 1

-- The path can be reduced at p=2, but not at p=3. Its center alone survives the swap.
-- The ordinary counts of maps from an edge (4 and 0) disagree despite their equal parities.
example : checkStep 2 path3 swapEnds = true ∧ terminal 2 path3 = false ∧
    terminal 3 path3 = true ∧ survivors 2 3 path3 = {1} ∧ survivors 3 3 path3 = univ ∧
    count edge path3 = 4 ∧ count edge point = 0 := by
  simp only [survivors, findStep, Finset.sort, Multiset.sort, List.mergeSort_eq_insertionSort]
  decide +kernel

example : Steps 2 1 path3 (path3.induce {x | swapEnds x = x}) :=
  checked_step (by decide) path3 swapEnds (by decide +kernel)

example : SameUpTo 2 2 path3 point :=
  (compareProfiles_spec ..).mp (by decide +kernel)

-- Three colors collapse to one modulo 2 and to no colors modulo 3. An empty source still
-- has exactly one map to the empty graph; a one-vertex source has none.
example : (survivors 2 3 (⊤ : SimpleGraph (Fin 3))).card = 1 ∧
    survivors 3 3 (⊤ : SimpleGraph (Fin 3)) = ∅ ∧
    count (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 0)) = 1 ∧
    count point (⊥ : SimpleGraph (Fin 0)) = 0 := by
  simp only [survivors, findStep, Finset.sort, Multiset.sort, List.mergeSort_eq_insertionSort]
  decide +kernel

-- A path and a claw on four vertices have the same point and edge counts. A three-vertex
-- path distinguishes them modulo five: its homomorphism count is the sum of squared degrees.
private abbrev path4 : SimpleGraph (Fin 4) := probe fun x y => decide (x.val + 1 = y.val)
private abbrev claw : SimpleGraph (Fin 4) := probe fun x _ => decide (x = 0)

example : terminal 5 path4 = true ∧ terminal 5 claw = true ∧ compareProfiles 5 2 path4 claw = true ∧
    count path3 path4 = 10 ∧ count path3 claw = 12 := by decide +kernel

example : ¬Nonempty (path4 ≃g claw) := by
  rintro ⟨e⟩
  have eq := Nat.card_congr ((Iso.refl : path3 ≃g path3).homCongr e)
  rw [← count_spec, ← count_spec] at eq
  exact (show count path3 path4 ≠ count path3 claw by decide +kernel) eq

example : ¬SameUpTo 5 3 path4 claw := by
  intro agree; have eq := agree 3 le_rfl path3
  rw [← count_spec, ← count_spec] at eq
  exact (show ¬count path3 path4 ≡ count path3 claw [MOD 5] by decide +kernel) eq

-- Different legal first reductions of K₄ can retain two vertices or none; the remaining
-- K₂ reduces again. Canonical means up to isomorphism, not that the fixed sets coincide.
private def swap01 (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else i
private def halfTurn (i : Fin 4) : Fin 4 := i + 2
example : checkStep 2 (⊤ : SimpleGraph (Fin 4)) swap01 = true ∧
    checkStep 2 (⊤ : SimpleGraph (Fin 4)) halfTurn = true ∧
    univ.filter (fun i => swap01 i = i) = {2, 3} ∧
    univ.filter (fun i => halfTurn i = i) = ∅ ∧ survivors 2 4 (⊤ : SimpleGraph (Fin 4)) = ∅ := by
  simp only [survivors, findStep, Finset.sort, Multiset.sort, List.mergeSort_eq_insertionSort]
  decide +kernel

-- The checker takes a prime modulus as a precondition, not as a runtime test. On K₂
-- the endpoint swap passes at 4 despite having order 2, and the reduction loses 2 mod 4.
example : Reduced 4 edge ∧ checkStep 4 edge (fun i ↦ i + 1) = true ∧
    terminal 4 edge = false ∧ count point edge = 2 ∧
    count point (⊥ : SimpleGraph (Fin 0)) = 0 := by
  refine ⟨?_, by decide +kernel⟩
  intro σ h
  have d := orderOf_dvd_natCard σ.toEquiv
  rw [h, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at d
  exact (by decide : ¬4 ∣ Nat.factorial 2) d
