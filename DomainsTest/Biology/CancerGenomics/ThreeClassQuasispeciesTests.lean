/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ThreeClassQuasispecies

/-! # Exact equilibrium, degeneracy and spectral checks for the three-class field -/

open Matrix Polynomial Domains.Biology.CancerGenomics.ThreeClassQuasispecies

namespace DomainsTest.Biology.CancerGenomics.ThreeClassQuasispeciesTests

local notation "rates" => (![6, 3, 1] : Fin 3 → ℝ)
local notation "neutral" => (![6, 2, 2] : Fin 3 → ℝ)
local notation "tied" => (![2, 2, 1] : Fin 3 → ℝ)
local notation "Δ₃" => Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦
  (Convexity.StdSimplex.weights t : Fin 3 → ℝ))

-- A forward transition from class 0 cannot skip the middle class at an equilibrium.
private theorem hole_not_stationary : field rates (1/2) (2/3) ![1/2, 0, 1/2] ≠ 0 := by
  intro eqn
  have h := congrFun eqn 1
  norm_num [field, production, dotProduct, Fin.sum_univ_three] at h

-- With f₁ = f₂ there is still an interior equilibrium: (2,3,3) normalized by 8.
private theorem neutral_coexistence : interiorPoint neutral (1/2) (1/2) = ![1/4, 3/8, 3/8] ∧
    field neutral (1/2) (1/2) ![1/4, 3/8, 3/8] = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [interiorPoint, weights, field, production, dotProduct, Fin.sum_univ_three]

private theorem neutral_no_face :
    ¬ ∃ x ∈ Δ₃, field neutral (1/2) (1/2) x = 0 ∧ x 0 = 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [face_exists_iff neutral _ _ (by intro i; fin_cases i <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

-- With all three diagonal rates equal, the vertex remains, but no distinct face or interior.
private theorem triple_tie (x : Fin 3 → ℝ) :
    x ∈ Δ₃ ∧ field tied (1/2) (1/2) x = 0 ↔ x = ![0, 0, 1] := by
  rw [equilibrium_iff tied _ _ (by intro i; fin_cases i <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

private theorem triple_tie_tangent :
    (tangentMatrix tied (1/2) (1/2) ![0, 0, 1]).charpoly = X^2 := by
  rw [(vertex_charpolys tied (1/2) (1/2)).1]
  norm_num [pow_two]

-- The mass derivative need not vanish away from unit mass.
private theorem off_plane : ∑ i, field rates (1/2) (2/3) ![2, 0, 0] i = -12 := by
  rw [sum_field]
  norm_num [Fin.sum_univ_three, dotProduct]

-- The imported two-class model gives the same class-1 velocity and face coordinate.
private theorem face_bridge :
    field rates (1/2) (2/3) ![0, 1/4, 3/4] 1 = 1/8 ∧ facePoint rates (2/3) 1 = 1/2 := by
  convert And.intro (face_field_eq_masterField rates (1/2) (2/3) (by norm_num) (1/4))
    (facePoint_eq_masterEquilibrium rates (2/3) (by norm_num) (by norm_num)) using 2 <;>
    norm_num [MathlibExt.Biology.Dynamics.Quasispecies.masterField,
      MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium]

-- Direct substitution in the derivative at (0,1/2,1/2), without using its spectral theorem.
private theorem face_jacobian : jacobian rates (1/2) (2/3) ![0, 1/2, 1/2] =
    !![1, 0, 0; 0, -(3/2), -(1/2); -3, -(1/2), -(3/2)] := by
  rw [jacobian_eq]
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [production, vecMulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]

-- Both fractions printed in (9) at f₁=3, r=2/3, f₂=1 are -3/2; it is not a root.
private theorem printed_face_value_not_root :
    (3 * (1 - 3 * (2/3)) / (3 - 1) : ℝ) = -(3/2) ∧
    (2 * 3 * 1 * (2/3) - 3^2 * (2/3) - 1^2 : ℝ) / (3-1) = -(3/2) ∧
    ¬ (jacobian rates (1/2) (2/3) ![0, 1/2, 1/2]).charpoly.IsRoot (-(3/2)) := by
  rw [face_jacobian]
  norm_num [Polynomial.IsRoot, Matrix.eval_charpoly, det_fin_three, Matrix.scalar_apply]

private theorem face_actual_roots : (jacobian rates (1/2) (2/3) ![0, 1/2, 1/2]).charpoly =
    (X - 1) * (X + 1) * (X + 2) := by
  rw [face_jacobian]
  apply Polynomial.funext
  intro t
  norm_num [Matrix.eval_charpoly, det_fin_three, Matrix.scalar_apply]
  ring

-- Componentwise coexistence also holds here with f₁=f₂ and two distinct tangent roots.
private theorem neutral_interior_spectrum :
    (tangentMatrix neutral (1/2) (1/2) ![1/4, 3/8, 3/8]).charpoly = (X + 2) * (X + 1) ∧
    (jacobian neutral (1/2) (1/2) ![1/4, 3/8, 3/8]).charpoly = (X + 3) * ((X + 2) * (X + 1)) := by
  rw [← neutral_coexistence.1]
  have polys := interior_charpolys neutral (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at polys ⊢
  exact polys

end DomainsTest.Biology.CancerGenomics.ThreeClassQuasispeciesTests
