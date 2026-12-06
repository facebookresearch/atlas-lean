/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSix

/-!
# Tests for the maximum number of mutually unbiased bases in dimension six

Derives a positive maximum and excludes every larger family by restriction.
A two-member family repeating the standard basis fails mutual unbiasedness.

W. K. Wootters, B. D. Fields, Optimal state-determination by mutually unbiased measurements,
Ann. Physics 191 (1989) 363-381, https://doi.org/10.1016/0003-4916(89)90322-9;
Published Lean statement and solution interface for MutuallyUnbiasedBasesSix,
https://raw.githubusercontent.com/openai/math/main/lean/docs/266.md.
-/

namespace MathlibExtTest.QuantumInformation.MutuallyUnbiasedBasesSix

open MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSixWanted
open scoped InnerProductSpace

example : ∃ N, 0 < N ∧ IsMaxMUBNumberSix N ∧ ∀ M, N < M →
    ¬ ∃ F : Fin M → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      IsMUBFamily M F := by
  obtain ⟨N, hN⟩ := conjecture_holds
  have hpos : 0 < N := by
    by_contra h
    have hzero : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    apply hN.2
    refine ⟨fun _ ↦ EuclideanSpace.basisFun (Fin 6) ℂ, ?_⟩
    intro i j hij
    exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
  refine ⟨N, hpos, hN, ?_⟩
  rintro M hM ⟨F, hF⟩
  let e : Fin (N + 1) ↪ Fin M := Fin.castLEEmb hM
  apply hN.2
  refine ⟨F ∘ e, ?_⟩
  intro i j hij
  exact hF (e i) (e j) (fun he ↦ hij (e.injective he))

example : ¬ IsMUBFamily 2
    (fun _ ↦ EuclideanSpace.basisFun (Fin 6) ℂ) := by
  intro h
  have hp := h 0 1 (by decide) 0 0
  have hs : ⟪EuclideanSpace.basisFun (Fin 6) ℂ 0,
      EuclideanSpace.basisFun (Fin 6) ℂ 0⟫_ℂ = 1 :=
    inner_self_eq_one_of_norm_eq_one ((EuclideanSpace.basisFun (Fin 6) ℂ).norm_eq_one 0)
  rw [hs] at hp
  norm_num at hp

end MathlibExtTest.QuantumInformation.MutuallyUnbiasedBasesSix
