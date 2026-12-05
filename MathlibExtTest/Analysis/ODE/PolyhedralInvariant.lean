/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PolyhedralInvariant
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for forward invariance of polyhedra

Membership checks for `MathlibExt.Analysis.ODE.polyhedron` and
`MathlibExt.Analysis.ODE.solidSimplex` at boundary, interior and exterior points, and the
invariance, existence and uniqueness theorems for the linear decay `x' = -x` on `Fin 2 → ℝ`.
-/

@[expose] public section

open Set

namespace MathlibExtTest.Analysis.ODE.PolyhedralInvariant

open MathlibExt.Analysis.ODE

/-- **Two coordinate half-planes.** The coordinate functionals of `Fin 2 → ℝ`. -/
noncomputable def ℓ₂ : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun k => ContinuousLinearMap.proj k

/-- **Bounds of the two half-planes.** `x 0 ≤ 1` and `x 1 ≤ 2`. -/
noncomputable def c₂ : Fin 2 → ℝ := ![1, 2]

/-! ### Polyhedra -/

/-- A point on both bounding lines lies in the polyhedron. -/
example : ![1, 2] ∈ polyhedron ℓ₂ c₂ := by
  norm_num [polyhedron, ℓ₂, c₂, Fin.forall_fin_two]

/-- A point with `x 0 < 1` on the second bounding line lies in the polyhedron. -/
example : ![0, 2] ∈ polyhedron ℓ₂ c₂ := by
  norm_num [polyhedron, ℓ₂, c₂, Fin.forall_fin_two]

/-- A point violating only the second inequality is outside the polyhedron. -/
example : ![1, 3] ∉ polyhedron ℓ₂ c₂ := by
  norm_num [polyhedron, ℓ₂, c₂, Fin.forall_fin_two]

/-- A point violating only the first inequality is outside the polyhedron. -/
example : ![2, 0] ∉ polyhedron ℓ₂ c₂ := by
  norm_num [polyhedron, ℓ₂, c₂, Fin.forall_fin_two]

/-! ### The solid simplex -/

/-- A vertex with a zero coordinate and coordinate sum `1` lies in the solid simplex. -/
example : ![0, 1] ∈ solidSimplex (Fin 2) := by
  norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two]

/-- An interior point lies in the solid simplex. -/
example : ![1 / 2, 1 / 4] ∈ solidSimplex (Fin 2) := by
  norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two]

/-- A point with coordinate sum `1` and a negative coordinate is outside the solid simplex. -/
example : ![2, -1] ∉ solidSimplex (Fin 2) := by
  norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two]

/-- A point with nonnegative coordinates and coordinate sum `2` is outside the solid simplex. -/
example : ![1, 1] ∉ solidSimplex (Fin 2) := by
  norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two]

/-! ### Linear decay `x' = -x` -/

private theorem decay_lipschitz : LocallyLipschitz (fun x : Fin 2 → ℝ => -x) :=
  (LipschitzWith.id.neg).locallyLipschitz

private theorem decay_hbd : ∀ x ∈ solidSimplex (Fin 2), (∀ i, x i = 0 → 0 ≤ (-x) i) ∧
    (∑ i, x i = 1 → ∑ i, (-x) i ≤ 0) := by
  intro x _
  refine ⟨fun i hi => by simp [hi], fun h => ?_⟩
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, h]
  norm_num

private theorem decay_sol (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-t) • x₀) (-(Real.exp (-t) • x₀)) t := by
  have := ((hasDerivAt_id t).neg.exp).smul_const x₀
  simpa using this

/-- Under `x' = -x`, the solution `e^{-t} (1/2, 1/2)` stays in the solid simplex. -/
example {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) • ![(1 : ℝ) / 2, 1 / 2] ∈ solidSimplex (Fin 2) :=
  mem_solidSimplex_of_hasDerivAt decay_lipschitz decay_hbd (a := 0)
    (fun s _ => decay_sol ![1 / 2, 1 / 2] s)
    (by norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two]) ht

/-- `x' = -x` has a forward solution in the solid simplex from `(1/2, 1/2)`. -/
example : ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1 / 2, 1 / 2] ∧
    ∀ t, 0 ≤ t → x t ∈ solidSimplex (Fin 2) ∧ HasDerivAt x (-x t) t :=
  exists_forward_solution_solidSimplex decay_lipschitz decay_hbd 0
    (by norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two])

/-- Every forward solution of `x' = -x` from `(1/2, 1/2)` is `e^{-t} (1/2, 1/2)`. -/
example {x : ℝ → Fin 2 → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (-x t) t)
    (h₀ : x 0 = ![1 / 2, 1 / 2]) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (-t) • ![(1 : ℝ) / 2, 1 / 2] :=
  eqOn_Ici_of_solidSimplex decay_lipschitz decay_hbd hx (fun s _ => decay_sol _ s)
    (by rw [h₀]; norm_num [solidSimplex, Fin.forall_fin_two, Fin.sum_univ_two])
    (by rw [h₀]; simp) ht

/-- Under `x' = -x`, the solution `e^{-t} (1, 2)` stays in the polyhedron `x 0 ≤ 1`, `x 1 ≤ 2`. -/
example {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) • ![(1 : ℝ), 2] ∈ polyhedron ℓ₂ c₂ := by
  refine mem_polyhedron_of_hasDerivAt decay_lipschitz ?_ (a := 0)
    (fun s _ => decay_sol ![1, 2] s) ?_ ht
  · intro x _ k hk
    fin_cases k <;> simp_all [ℓ₂, c₂]
  · norm_num [polyhedron, ℓ₂, c₂, Fin.forall_fin_two]

end MathlibExtTest.Analysis.ODE.PolyhedralInvariant
