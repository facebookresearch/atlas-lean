/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareSymmetryOrbitsOfGaussianPrincipalParts

example :
    ∃ L : Set (AddSubgroup (ZMod 60 × ZMod 60)), ∃ ss : Finset (Finset L),
      (∀ H, H ∈ L ↔ IsAddCyclic H ∧ Nat.card H = 60) ∧
      (ss.filter (fun s => s.card = 2)).card = 12 ∧
      (ss.filter (fun s => s.card = 4)).card = 30 := by
  let fac (k : Fin 4) (p : ℕ) :=
    let e := (60 : ℕ).factorization p
    ![p ^ e + p ^ (e - 1),
      if p = 2 then (if e = 1 then 1 else 0) else if p % 4 = 1 then 2 else 0,
      if p = 2 then (if e = 1 then 3 else 4) else 2,
      if p = 2 then (if e = 1 then 1 else if e = 2 then 2 else 4) else 2] k
  let f (k : Fin 4) := ∏ p : ↥(60 : ℕ).primeFactors, fac k p.val
  have counts (k : Fin 4) : f k = ![144, 0, 16, 8] k := by
    change (∏ p : ↥(60 : ℕ).primeFactors, fac k p.val) = _
    rw [Finset.prod_coe_sort]
    dsimp only [fac]
    fin_cases k <;> decide +kernel
  obtain ⟨_, L, hL, _, _, _, _, _, _, ss, _, _, h₂, h₄⟩ :=
    MetaMathlibExt.square_symmetry_orbits_of_gaussian_principal_parts 60 (by decide)
  change (ss.filter (fun s => s.card = 2)).card * 2 = f 1 + f 2 + f 3 at h₂
  change (ss.filter (fun s => s.card = 4)).card * 4 + (f 1 + f 2 + f 3) = f 0 at h₄
  simp only [counts] at h₂ h₄
  change (ss.filter (fun s => s.card = 2)).card * 2 = 24 at h₂
  change (ss.filter (fun s => s.card = 4)).card * 4 + 24 = 144 at h₄
  exact ⟨L, ss, hL, by omega, by omega⟩
