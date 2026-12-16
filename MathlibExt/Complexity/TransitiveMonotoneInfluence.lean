/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Influence bound from monotonicity and symmetry.** Suppose that a monotone sign-valued
Boolean function is invariant under coordinate permutations acting transitively on its inputs'
positions. With $n$ input bits, each coordinate has influence at most $1/\sqrt n$ under the
uniform input law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §2.2, Proposition 2.22, p. 48. -/
theorem transitive_monotone_influence {n : ℕ} (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (mono : Monotone f)
    (trans : ∀ i j : Fin n, ∃ e : Equiv.Perm (Fin n), e i = j ∧ ∀ x, f (x ∘ e) = f x)
    (i : Fin n) : boolInfluence f i ≤ 1 / Real.sqrt n := by
  classical
  let a := boolFourierCoeff n f
  have eq (j : Fin n) : a {j} = a {i} := by
    obtain ⟨e,hi,inv⟩ := trans i j
    let E : BoolCube n ≃ BoolCube n := Equiv.arrowCongr e.symm (Equiv.refl Bool)
    have b := Fintype.expect_equiv E (fun x => f x * cubeVal (x j))
      (fun x => f x * cubeVal (x i)) (fun x => by
        change _ = f (x ∘ e) * cubeVal (x (e i)); rw [hi,inv])
    simpa only [a,boolFourierCoeff_eq_expect,cubeChi_singleton] using b
  have norm : ∑ S, a S ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have sq x : f x ^ 2 = 1 := by rcases sign x with h|h <;> simp [h]
    simp [sq]
  have bound : (n : ℝ) * (a {i})^2 ≤ 1 := by
    rw [← norm]; calc _ = ∑ j : Fin n, (a {j})^2 := by simp [eq]
                      _ = ∑ S ∈ univ.image (fun j : Fin n => ({j} : Finset (Fin n))), a S^2 := by
                        rw [sum_image]; intro j _ k _ e; simpa using e
                      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
                        (fun _ _ _ => sq_nonneg _)
  have hn : 0 < n := by have := i.isLt; omega
  have pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have sq := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  rw [boolInfluence_eq_boolFourierCoeff_of_monotone sign mono,le_div_iff₀ pos]
  change a {i} * Real.sqrt n ≤ 1
  have le : (a {i} * Real.sqrt n)^2 ≤ 1 := by rw [mul_pow,sq,mul_comm]; exact bound
  nlinarith [sq_nonneg (a {i} * Real.sqrt n - 1)]

end BooleanCube
