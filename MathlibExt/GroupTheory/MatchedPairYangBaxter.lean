/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Group

/-!
# Braiding operators from a group factorization satisfy the braid relation

Let `G` be a group with a left action `λ` (`λ (a b) = λ a ∘ λ b`) and a right action `ρ`
(`ρ (a b) = ρ b ∘ ρ a`) of `G` on itself such that `a b = λ a b · ρ b a`. Then the map
`r (x, y) = (λ x y, ρ y x)` satisfies the set-theoretic Yang–Baxter (braid) relation
`r₁₂ r₂₃ r₁₂ = r₂₃ r₁₂ r₂₃`, written out on triples.

## Main declarations

* `yangBaxter_of_mul_eq_lam_mul_rho`
-/

@[expose] public section

/-- For actions `λ`, `ρ` of a group on itself with `a * b = λ a b * ρ b a`, the map
`(x, y) ↦ (λ x y, ρ y x)` satisfies the braid relation (stated on triples `(x, y, z)`). -/
theorem yangBaxter_of_mul_eq_lam_mul_rho {G : Type*} [Group G]
  (lam rho : G → G → G)
  (lam_hom : ∀ a b c, lam (a * b) c = lam a (lam b c))
  (rho_anti : ∀ a b c, rho (a * b) c = rho b (rho a c))
  (decomp : ∀ a b, a * b = lam a b * rho b a) :
  ∀ x y z : G,
    (lam (lam x y) (lam (rho y x) z),
     rho (lam (rho y x) z) (lam x y),
     rho z (rho y x)) =
    (lam x (lam y z),
     lam (rho (lam y z) x) (rho z y),
     rho (rho z y) (rho (lam y z) x)) := by
  intro x y z
  have comp1 : lam (lam x y) (lam (rho y x) z) = lam x (lam y z) := by
    have h1 : lam x y * rho y x = x * y := (decomp x y).symm
    calc lam (lam x y) (lam (rho y x) z)
        = lam (lam x y * rho y x) z := (lam_hom _ _ _).symm
      _ = lam (x * y) z := by rw [h1]
      _ = lam x (lam y z) := lam_hom _ _ _
  have comp3 : rho z (rho y x) = rho (rho z y) (rho (lam y z) x) := by
    have h1 : lam y z * rho z y = y * z := (decomp y z).symm
    calc rho z (rho y x)
        = rho (y * z) x := (rho_anti _ _ _).symm
      _ = rho (lam y z * rho z y) x := by rw [h1]
      _ = rho (rho z y) (rho (lam y z) x) := rho_anti _ _ _
  have prod_lhs :
      lam (lam x y) (lam (rho y x) z) * (rho (lam (rho y x) z) (lam x y) * rho z (rho y x)) =
        x * y * z := by
    have d1 : lam (lam x y) (lam (rho y x) z) * rho (lam (rho y x) z) (lam x y) =
        lam x y * lam (rho y x) z := (decomp _ _).symm
    have d2 : lam (rho y x) z * rho z (rho y x) = rho y x * z := (decomp _ _).symm
    have d3 : lam x y * rho y x = x * y := (decomp _ _).symm
    calc lam (lam x y) (lam (rho y x) z) * (rho (lam (rho y x) z) (lam x y) * rho z (rho y x))
        = (lam (lam x y) (lam (rho y x) z) * rho (lam (rho y x) z) (lam x y)) * rho z (rho y x) := by group
      _ = (lam x y * lam (rho y x) z) * rho z (rho y x) := by rw [d1]
      _ = lam x y * (lam (rho y x) z * rho z (rho y x)) := by group
      _ = lam x y * (rho y x * z) := by rw [d2]
      _ = (lam x y * rho y x) * z := by group
      _ = (x * y) * z := by rw [d3]
      _ = x * y * z := by group
  have prod_rhs :
      lam x (lam y z) * (lam (rho (lam y z) x) (rho z y) * rho (rho z y) (rho (lam y z) x)) =
        x * y * z := by
    have d1 : lam (rho (lam y z) x) (rho z y) * rho (rho z y) (rho (lam y z) x) =
        rho (lam y z) x * rho z y := (decomp _ _).symm
    have d2 : lam x (lam y z) * rho (lam y z) x = x * lam y z := (decomp _ _).symm
    have d3 : lam y z * rho z y = y * z := (decomp _ _).symm
    calc lam x (lam y z) * (lam (rho (lam y z) x) (rho z y) * rho (rho z y) (rho (lam y z) x))
        = lam x (lam y z) * (rho (lam y z) x * rho z y) := by rw [d1]
      _ = (lam x (lam y z) * rho (lam y z) x) * rho z y := by group
      _ = (x * lam y z) * rho z y := by rw [d2]
      _ = x * (lam y z * rho z y) := by group
      _ = x * (y * z) := by rw [d3]
      _ = x * y * z := by group
  have comp2 : rho (lam (rho y x) z) (lam x y) = lam (rho (lam y z) x) (rho z y) := by
    have h : lam x (lam y z) * (rho (lam (rho y x) z) (lam x y) * rho (rho z y) (rho (lam y z) x)) =
             lam x (lam y z) * (lam (rho (lam y z) x) (rho z y) * rho (rho z y) (rho (lam y z) x)) := by
      rw [comp1] at prod_lhs
      rw [comp3] at prod_lhs
      exact prod_lhs.trans prod_rhs.symm
    have h2 : rho (lam (rho y x) z) (lam x y) * rho (rho z y) (rho (lam y z) x) =
              lam (rho (lam y z) x) (rho z y) * rho (rho z y) (rho (lam y z) x) := by
      exact mul_left_cancel h
    exact mul_right_cancel h2
  exact Prod.ext comp1 (Prod.ext comp2 comp3)
