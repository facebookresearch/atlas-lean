/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen
import Mathlib.Tactic.NormNum

/-!
# Tests for circuit coefficients and cofinite LIP gluing

The circuit on `{0, 2}` with values `0, 1` has top coefficient denominator `2`.
The gluing examples use two cofinite patches that omit distinct points.
-/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

example : ((interpolationPoly {0, 2} (fun z : ℤ => if z = 2 then 1 else 0)).coeff 1).den = 2 := by
  let f : ℤ → ℤ := fun z => if z = 2 then 1 else 0
  have hX : interpolationPoly {0, 2} f ∉ Polynomial.lifts (Int.castRingHom ℚ) := by
    intro h
    obtain ⟨p, hp⟩ := (mem_lifts _).mp h
    have h0 := eval_interpolationPoly (X := {0, 2}) f (x := 0) (by simp)
    have h2 := eval_interpolationPoly (X := {0, 2}) f (x := 2) (by simp)
    rw [← hp, eval_intCast_map] at h0 h2
    have hp0 : p.eval 0 = 0 := by simpa [f] using h0
    have hp2 : p.eval 2 = 1 := by exact_mod_cast (by simpa [f] using h2)
    have hdiv := Polynomial.sub_dvd_eval_sub (2 : ℤ) 0 p
    rw [hp0, hp2] at hdiv
    norm_num at hdiv
  have hmin : ∀ a ∈ ({0, 2} : Finset ℤ),
      interpolationPoly (({0, 2} : Finset ℤ).erase a) f ∈
        Polynomial.lifts (Int.castRingHom ℚ) := by
    have hs (a : ℤ) : interpolationPoly {a} f ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
      refine mem_lifts_of_degree_lt_of_eval_eq {a} _ (degree_interpolationPoly_lt _ _)
        (C (f a)) ?_
      intro x hx
      rw [eval_interpolationPoly f hx, eval_C, Finset.mem_singleton.mp hx]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simpa using hs 2
    · have he : ({0, 2} : Finset ℤ).erase 2 = {0} := by decide
      rw [he]
      exact hs 0
  have h := circuit_coeff_den f {0, 2} hX hmin
  have hdiv := h.2 2 (by simp) 0 (by simp)
  have hnat : ((interpolationPoly {0, 2} f).coeff 1).den ∣ 2 := by
    simpa using (Int.natCast_dvd_natCast.mp (by simpa using hdiv))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hnat with h1 | h2
  · have hne : ((interpolationPoly {0, 2} f).coeff 1).den ≠ 1 := by simpa using h.1
    exact (hne h1).elim
  · exact h2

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

end MathlibExtTest.Algebra.LocallyIntegerPolynomialCircuitCoeffDen
