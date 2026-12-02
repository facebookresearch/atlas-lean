/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-! # Tests for gluing locally integer polynomials on cofinite subsets of the integers -/

open MetaMathlibExt Polynomial

private def omitTwo : Set ℤ := ({2} : Set ℤ)ᶜ
private def omitZero : Set ℤ := ({0} : Set ℤ)ᶜ

-- The patches separately contain the nodes 0 and 2. Their intersection still
-- contains infinitely many even integers, although it misses both nodes.
example : (0 : ℤ) ∈ omitTwo ∧ (2 : ℤ) ∈ omitZero ∧
    (omitTwo ∩ omitZero ∩ {x | ∃ n : ℤ, x = 0 + (2 - 0) * n}).Infinite := by
  refine ⟨by simp [omitTwo], by simp [omitZero], ?_⟩
  let w (n : ℕ) : ℤ := 2 * (n + 2 : ℤ)
  have hw : Function.Injective w := by
    intro i j h
    dsimp only [w] at h
    omega
  refine (Set.infinite_range_of_injective hw).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨?_, ?_⟩, (n : ℤ) + 2, by simp [w]⟩
  · have : w n ≠ 2 := by dsimp only [w]; omega
    simpa [omitTwo] using this
  · have : w n ≠ 0 := by dsimp only [w]; omega
    simpa [omitZero] using this

-- The same concrete polynomial independently interpolates on each patch and on the union.
example : ∀ W ∈ ({omitTwo, omitZero, Set.univ} : Set (Set ℤ)),
    W.domRestrict (show ℤ → ℤ from fun z => z ^ 2 + 1) ∈ lipSubring W := by
  intro W _
  exact mem_lipSubring_iff.mpr fun _ => ⟨X ^ 2 + C 1, fun _ _ => by simp [Set.domRestrict]⟩

-- No polynomial can interpolate 0 at 0 and 1 at 2, even though each point alone can.
example : (Set.univ : Set ℤ).domRestrict (show ℤ → ℤ from fun z => if z = 2 then 1 else 0) ∉
    lipSubring (Set.univ : Set ℤ) := by
  intro h
  let a : (Set.univ : Set ℤ) := ⟨0, Set.mem_univ _⟩
  let b : (Set.univ : Set ℤ) := ⟨2, Set.mem_univ _⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp h {a, b}
  have ha : p.eval 0 = 0 := by simpa [a, Set.domRestrict] using hp a (by simp)
  have hb : p.eval 2 = 1 := by simpa [b, Set.domRestrict] using hp b (by simp)
  have hdiv := sub_dvd_eval_sub (2 : ℤ) 0 p
  rw [ha, hb] at hdiv
  norm_num at hdiv

-- A client can glue arbitrary data without assuming a single polynomial on either patch.
example (f : ℤ → ℤ) (h₂ : omitTwo.domRestrict f ∈ lipSubring omitTwo)
    (h₀ : omitZero.domRestrict f ∈ lipSubring omitZero) :
    (Set.univ : Set ℤ).domRestrict f ∈ lipSubring (Set.univ : Set ℤ) := by
  apply (lip_sheaf_cofinite_int Set.univ (by simp) f).mp
  intro a _
  by_cases ha : a = 2
  · exact ⟨omitZero, Set.subset_univ _, by simp [omitZero, ha], by simp [omitZero], h₀⟩
  · exact ⟨omitTwo, Set.subset_univ _, by simpa [omitTwo] using ha, by simp [omitTwo], h₂⟩
