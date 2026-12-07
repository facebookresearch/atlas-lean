/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Local well-posedness of the discretized `p`-adic coral-calcification model

For prime `p`, `α > 0`, positive `d`, `η`, `σ` and `β < 0`, the discretized diffusion
matrix `L ^ α` of `-D̄ ^ α` on the `p ^ m` balls has positive off-diagonal entries and
zero row sums, and the system `u̇ = L ^ α u + F`, `v̇ = d * L ^ α v + G`, `ẇ = H`
admits, for any initial data at any time `t₀`, a local `C ^ 1` solution on some
`(t₀ - δ, t₀ + δ)` with `δ > 0`, unique on that interval.

This module declares the ultrametric ball distance `ballDist`, the diffusion prefactor
`diffPrefactor`, the coupling coefficients `couplCoeff`, the diffusion matrix
`diffMatrix`, the reaction terms `reactF`, `reactG` and `reactH`, the trajectory type
`Traj` and the solution predicate `IsSolution`, and proves local well-posedness
`existsUnique_solution`: the off-diagonal positivity from the positivity of the
prefactor and of the `p`-adic absolute value on nonzero differences, the zero row sums
by splitting off the diagonal, and existence and uniqueness by packing the system into
a smooth vector field on a finite-dimensional space and applying the Picard–Lindelöf
theorem, with uniqueness on each side of `t₀` from the Gronwall estimate on the
compact hull of the two trajectories.

Sources: Angela Fuquen-Tibatá, Yuriria Cortés-Poza, J. Rogelio Pérez-Buendía,
"A p-adic reaction-diffusion model of branching coral growth and calcification
dynamics", Journal of Mathematical Biology 92 (2026), 27,
https://doi.org/10.1007/s00285-025-02340-8; arXiv:2512.00755, Section 2
(Vladimirov operator), Section 3 (biochemical `p`-adic model and
nondimensionalization), Section 4 (discretization), appendix proposition on local
well-posedness, https://doi.org/10.48550/arXiv.2512.00755.
-/

@[expose] public section

namespace WantedExt.Biology.CoralCalcificationWanted

open Matrix

/-- Ultrametric distance between the centers of balls `i` and `j` in the partition of
`ℤ_p` into `p ^ m` balls: the `p`-adic absolute value `|i - j|_p` of the difference of
the representatives in `G_m`. -/
noncomputable def ballDist (p m : ℕ) (i j : Fin (p ^ m)) : ℝ :=
  padicNorm p ((i.val : ℤ) - (j.val : ℤ))

/-- Prefactor `(p ^ α - 1) / (1 - p ^ (-α - 1))` of the discretized diffusion matrix,
in the sign convention of the matrix of `-D̄ ^ α`, whose off-diagonal entries are positive
for prime `p` and `α > 0`. -/
noncomputable def diffPrefactor (p : ℕ) (α : ℝ) : ℝ :=
  ((p : ℝ) ^ α - 1) / (1 - (p : ℝ) ^ (-α - 1))

/-- Diffusive coupling between distinct balls `i ≠ j`: the prefactor times
`p ^ (-m) / |i - j|_p ^ (α + 1)`. -/
noncomputable def couplCoeff (p m : ℕ) (α : ℝ) (i j : Fin (p ^ m)) : ℝ :=
  diffPrefactor p α * (((p : ℝ) ^ m)⁻¹ / ballDist p m i j ^ (α + 1))

/-- Discretized diffusion matrix `L ^ α` on the `p ^ m` balls: off-diagonal entries are
the couplings, and each diagonal entry is the negated sum of its row's off-diagonal
entries, so rows sum to zero. -/
noncomputable def diffMatrix (p m : ℕ) (α : ℝ) : Matrix (Fin (p ^ m)) (Fin (p ^ m)) ℝ :=
  fun i j =>
    if i = j then -∑ k ∈ Finset.univ \ {i}, couplCoeff p m α i k
    else couplCoeff p m α i j

/-- Carbonate reaction term `f(u, v) = -u * (u - v + σ - β)`, evaluated ball by ball. -/
def reactF (σ β u v : ℝ) : ℝ := -u * (u - v + σ - β)

/-- Calcium reaction term `g(u, v) = -η * v * (v - u + β) ^ 2`, evaluated ball by ball. -/
def reactG (η β u v : ℝ) : ℝ := -η * v * (v - u + β) ^ 2

/-- Calcium-carbonate reaction term `h(u, v) = η * v * (v - u + β) ^ 2`, evaluated
ball by ball. -/
def reactH (η β u v : ℝ) : ℝ := η * v * (v - u + β) ^ 2

/-- Time-dependent carbonate, calcium and calcium-carbonate concentrations on the
`p ^ m` balls: the state `(u, v, w)` of the discretized model. -/
abbrev Traj (p m : ℕ) :=
  (ℝ → Fin (p ^ m) → ℝ) × (ℝ → Fin (p ^ m) → ℝ) × (ℝ → Fin (p ^ m) → ℝ)

/-- The discretized coral-calcification system holds on `s`: `u̇ = L ^ α u + F`,
`v̇ = d * L ^ α v + G` and `ẇ = H` with the reaction terms evaluated ball by ball,
and every component is `C ^ 1`. -/
def IsSolution (p m : ℕ) (α d η β σ : ℝ) (u v w : ℝ → Fin (p ^ m) → ℝ) (s : Set ℝ) :
    Prop :=
  (∀ t ∈ s, ∀ i, HasDerivAt (fun t => u t i)
    ((diffMatrix p m α *ᵥ u t) i + reactF σ β (u t i) (v t i)) t) ∧
  (∀ t ∈ s, ∀ i, HasDerivAt (fun t => v t i)
    (d * (diffMatrix p m α *ᵥ v t) i + reactG η β (u t i) (v t i)) t) ∧
  (∀ t ∈ s, ∀ i, HasDerivAt (fun t => w t i) (reactH η β (u t i) (v t i)) t) ∧
  (∀ i, ContDiffOn ℝ 1 (fun t => u t i) s) ∧
  (∀ i, ContDiffOn ℝ 1 (fun t => v t i) s) ∧
  ∀ i, ContDiffOn ℝ 1 (fun t => w t i) s

/-- Packed vector field of the discretized system on the state space
`(Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ)`: the `u` component is
`L ^ α u + F`, the `v` component is `d * L ^ α v + G` and the `w` component is `H`,
with the reaction terms evaluated ball by ball. -/
private noncomputable def vecField (p m : ℕ) (α d η β σ : ℝ)
    (x : (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ)) :
    (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) :=
  ((fun i => (diffMatrix p m α *ᵥ x.1) i + reactF σ β (x.1 i) (x.2.1 i)),
    (fun i => d * (diffMatrix p m α *ᵥ x.2.1) i + reactG η β (x.1 i) (x.2.1 i)),
    (fun i => reactH η β (x.1 i) (x.2.1 i)))

/-- The packed vector field is smooth: each component is a sum of a matrix-vector
product, rewritten as a finite sum of coordinate projections, and a polynomial
reaction term in the coordinate projections. -/
private theorem contDiff_vecField (p m : ℕ) (α d η β σ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (vecField p m α d η β σ) := by
  have hU : ContDiff ℝ n
      (fun x : (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) =>
        fun i => (diffMatrix p m α *ᵥ x.1) i + reactF σ β (x.1 i) (x.2.1 i)) := by
    rw [contDiff_pi]
    intro i
    simp only [Matrix.mulVec_apply_eq_sum, reactF]
    refine ContDiff.add (ContDiff.sum fun j _ => ?_) ?_ <;> fun_prop
  have hV : ContDiff ℝ n
      (fun x : (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) =>
        fun i => d * (diffMatrix p m α *ᵥ x.2.1) i + reactG η β (x.1 i) (x.2.1 i)) := by
    rw [contDiff_pi]
    intro i
    simp only [Matrix.mulVec_apply_eq_sum, reactG]
    refine ContDiff.add (ContDiff.mul contDiff_const (ContDiff.sum fun j _ => ?_)) ?_ <;>
      fun_prop
  have hW : ContDiff ℝ n
      (fun x : (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) =>
        fun i => reactH η β (x.1 i) (x.2.1 i)) := by
    rw [contDiff_pi]
    intro i
    simp only [reactH]
    fun_prop
  exact hU.prodMk (hV.prodMk hW)

/-- Each coordinate of matrix-vector multiplication is continuous. -/
private theorem continuous_mulVec_apply (p m : ℕ) (α : ℝ) (i : Fin (p ^ m)) :
    Continuous fun y : Fin (p ^ m) → ℝ => (diffMatrix p m α *ᵥ y) i := by
  simp only [Matrix.mulVec_apply_eq_sum]
  refine continuous_finsetSum _ fun j _ => ?_
  exact Continuous.mul continuous_const (continuous_apply j)

/-- A curve on an open interval with a continuous derivative function is `C ^ 1`. -/
private theorem contDiffOn_one_of_hasDerivAt {a b : ℝ} {c g : ℝ → ℝ}
    (h : ∀ t ∈ Set.Ioo a b, HasDerivAt c (g t) t)
    (hg : ContinuousOn g (Set.Ioo a b)) :
    ContDiffOn ℝ 1 c (Set.Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun t ht => (h t ht).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun t ht =>
    (h t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn.uniqueDiffWithinAt ht)

/-- A solution of the discretized system packs to an integral curve of the packed
vector field. -/
private theorem packed_hasDerivAt (p m : ℕ) (α d η β σ : ℝ)
    (u v w : ℝ → Fin (p ^ m) → ℝ) (s : Set ℝ)
    (hsol : IsSolution p m α d η β σ u v w s) (t : ℝ) (ht : t ∈ s) :
    HasDerivAt (fun t => (u t, v t, w t))
      (vecField p m α d η β σ (u t, v t, w t)) t := by
  obtain ⟨hu, hv, hw, -, -, -⟩ := hsol
  exact (hasDerivAt_pi.mpr fun i => hu t ht i).prodMk
    ((hasDerivAt_pi.mpr fun i => hv t ht i).prodMk (hasDerivAt_pi.mpr fun i => hw t ht i))

/-- Uniqueness for the packed system on an open interval: two integral curves of the
smooth packed field with the same value at `t₀` agree at every point of the interval.
On each side of `t₀`, both curves lie over the compact segment in a common closed
ball, on which the field is Lipschitz, so the Gronwall estimate applies. -/
private theorem packed_eq_of_mem_Ioo (p m : ℕ) (α d η β σ t₀ δ : ℝ) (hδ : 0 < δ)
    (f g : ℝ → (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ) × (Fin (p ^ m) → ℝ))
    (hf : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt f (vecField p m α d η β σ (f t)) t)
    (hg : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt g (vecField p m α d η β σ (g t)) t)
    (heq : f t₀ = g t₀) {tstar : ℝ} (htstar : tstar ∈ Set.Ioo (t₀ - δ) (t₀ + δ)) :
    f tstar = g tstar := by
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  rcases le_total t₀ tstar with hle | hle
  · have hsub : Set.Icc t₀ tstar ⊆ Set.Ioo (t₀ - δ) (t₀ + δ) := by
      intro t ht
      exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, htstar.2]⟩
    have hfC : ContinuousOn f (Set.Icc t₀ tstar) :=
      HasDerivAt.continuousOn fun t ht => hf t (hsub ht)
    have hgC : ContinuousOn g (Set.Icc t₀ tstar) :=
      HasDerivAt.continuousOn fun t ht => hg t (hsub ht)
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfC
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hgC
    obtain ⟨K, hK⟩ := (contDiff_vecField p m α d η β σ (n := 1)).contDiffOn
      (s := Metric.closedBall 0 (max C₁ C₂)) |>.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall 0 _) (isCompact_closedBall 0 _)
    have heqOn := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => vecField p m α d η β σ)
      (s := fun _ => Metric.closedBall 0 (max C₁ C₂))
      (fun _ _ => hK) hfC
      (fun t ht => (hf t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr
        ((hC₁ t (Set.Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
      hgC
      (fun t ht => (hg t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr
        ((hC₂ t (Set.Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
      heq
    exact heqOn ⟨hle, le_rfl⟩
  · have hsub : Set.Icc tstar t₀ ⊆ Set.Ioo (t₀ - δ) (t₀ + δ) := by
      intro t ht
      exact ⟨by linarith [ht.1, htstar.1], by linarith [ht.2, ht₀.2]⟩
    have hfC : ContinuousOn f (Set.Icc tstar t₀) :=
      HasDerivAt.continuousOn fun t ht => hf t (hsub ht)
    have hgC : ContinuousOn g (Set.Icc tstar t₀) :=
      HasDerivAt.continuousOn fun t ht => hg t (hsub ht)
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfC
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hgC
    obtain ⟨K, hK⟩ := (contDiff_vecField p m α d η β σ (n := 1)).contDiffOn
      (s := Metric.closedBall 0 (max C₁ C₂)) |>.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall 0 _) (isCompact_closedBall 0 _)
    have heqOn := ODE_solution_unique_of_mem_Icc_left
      (v := fun _ => vecField p m α d η β σ)
      (s := fun _ => Metric.closedBall 0 (max C₁ C₂))
      (fun _ _ => hK) hfC
      (fun t ht => (hf t (hsub (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr
        ((hC₁ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)))
      hgC
      (fun t ht => (hg t (hsub (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr
        ((hC₂ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_right _ _)))
      heq
    exact heqOn ⟨le_rfl, hle⟩

/-- **Local well-posedness of the discretized `p`-adic coral-calcification model.**
For prime `p`, `α > 0`, positive `d`, `η`, `σ` and `β < 0`, the matrix `L ^ α` of
`-D̄ ^ α` on the `p ^ m` balls has positive off-diagonal entries and zero row sums,
and the system `u̇ = L ^ α u + F`, `v̇ = d * L ^ α v + G`, `ẇ = H` admits, for any
initial data at any time `t₀`, a local `C ^ 1` solution on some `(t₀ - δ, t₀ + δ)`
with `δ > 0`, unique on that interval: any two solutions on `(t₀ - δ, t₀ + δ)`
with the same initial data agree at every time in `(t₀ - δ, t₀ + δ)`. Here
`L ^ α` is the matrix of the negated restricted operator `-D̄ ^ α`. The source's
appendix writes the discretized system (41)–(42) without the factor `d` and, in
matrix form, with the opposite sign.

Sources: Angela Fuquen-Tibatá, Yuriria Cortés-Poza, J. Rogelio Pérez-Buendía,
"A p-adic reaction-diffusion model of branching coral growth and calcification
dynamics", Journal of Mathematical Biology 92 (2026), 27,
https://doi.org/10.1007/s00285-025-02340-8; arXiv:2512.00755, Section 2
(Vladimirov operator), Section 3 (biochemical `p`-adic model and
nondimensionalization), Section 4 (discretization), appendix proposition on local
well-posedness, https://doi.org/10.48550/arXiv.2512.00755. -/
public theorem existsUnique_solution (p m : ℕ) (α d η β σ : ℝ)
    (hp : p.Prime) (hα : 0 < α) (hd : 0 < d) (hη : 0 < η) (hσ : 0 < σ) (hβ : β < 0)
    (t₀ : ℝ) (u₀ v₀ w₀ : Fin (p ^ m) → ℝ) :
    (∀ i j, i ≠ j → 0 < diffMatrix p m α i j) ∧
    (∀ i, ∑ j, diffMatrix p m α i j = 0) ∧
    ∃ δ > 0, ∃ z : Traj p m,
      (IsSolution p m α d η β σ z.1 z.2.1 z.2.2 (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        z.1 t₀ = u₀ ∧ z.2.1 t₀ = v₀ ∧ z.2.2 t₀ = w₀) ∧
      ∀ z' : Traj p m,
        IsSolution p m α d η β σ z'.1 z'.2.1 z'.2.2 (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        z'.1 t₀ = u₀ → z'.2.1 t₀ = v₀ → z'.2.2 t₀ = w₀ →
        Set.EqOn z'.1 z.1 (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn z'.2.1 z.2.1 (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn z'.2.2 z.2.2 (Set.Ioo (t₀ - δ) (t₀ + δ))
    := by
  have : Fact p.Prime := Fact.mk hp
  have _ := hd
  have _ := hη
  have _ := hσ
  have _ := hβ
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hnum : (0 : ℝ) < (p : ℝ) ^ α - 1 := by
      have h := Real.one_lt_rpow hp1 hα
      linarith
    have hden : (0 : ℝ) < 1 - (p : ℝ) ^ (-α - 1) := by
      have h := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -α - 1 < 0)
      linarith
    have hpref : (0 : ℝ) < diffPrefactor p α := by
      simp only [diffPrefactor]
      exact div_pos hnum hden
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpm : (0 : ℝ) < ((p : ℝ) ^ m)⁻¹ := inv_pos.mpr (pow_pos hppos m)
    have hval : (i.val : ℤ) ≠ (j.val : ℤ) := fun h => hij (Fin.ext (by exact_mod_cast h))
    have hq : (((i.val : ℤ) - (j.val : ℤ)) : ℚ) ≠ 0 :=
      mod_cast sub_ne_zero.mpr hval
    have hdist0 : (0 : ℚ) < padicNorm p (((i.val : ℤ) - (j.val : ℤ)) : ℚ) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hq))
    have hdist : (0 : ℝ) < ballDist p m i j := by
      simp only [ballDist]
      exact_mod_cast hdist0
    have hrpow : (0 : ℝ) < ballDist p m i j ^ (α + 1) :=
      Real.rpow_pos_of_pos hdist _
    have hdiv : (0 : ℝ) < ((p : ℝ) ^ m)⁻¹ / ballDist p m i j ^ (α + 1) :=
      div_pos hpm hrpow
    have hcoup : (0 : ℝ) < couplCoeff p m α i j := by
      simp only [couplCoeff]
      exact mul_pos hpref hdiv
    have hdm : diffMatrix p m α i j = couplCoeff p m α i j := by
      simp only [diffMatrix, ite_eq_right hij]
    rw [hdm]
    exact hcoup
  · intro i
    have hsplit : ∑ x ∈ Finset.univ \ {i}, diffMatrix p m α i x
        + ∑ x ∈ ({i} : Finset (Fin (p ^ m))), diffMatrix p m α i x
        = ∑ x ∈ Finset.univ, diffMatrix p m α i x :=
      Finset.sum_sdiff (Finset.subset_univ _)
    have hdiag : diffMatrix p m α i i
        = -∑ k ∈ Finset.univ \ {i}, couplCoeff p m α i k := by
      simp only [diffMatrix, ite_true]
    have hoff : ∑ x ∈ Finset.univ \ {i}, diffMatrix p m α i x
        = ∑ k ∈ Finset.univ \ {i}, couplCoeff p m α i k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
      have hne : i ≠ j := fun h => hj.2 h.symm
      simp only [diffMatrix, ite_eq_right hne]
    rw [← hsplit, Finset.sum_singleton, hoff, hdiag, add_neg_cancel]
  · obtain ⟨γ, hγ0, ε, hε, hγ⟩ :=
      ((contDiff_vecField p m α d η β σ (n := 1)).contDiffAt
        (x := (u₀, v₀, w₀))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
        t₀
    have hU : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), ∀ i,
        HasDerivAt (fun t => (γ t).1 i)
          ((vecField p m α d η β σ (γ t)).1 i) t := by
      intro t ht i
      have h1 : HasDerivAt (fun t => (γ t).1)
          ((vecField p m α d η β σ (γ t)).1) t := (hγ t ht).fst
      exact hasDerivAt_pi.mp h1 i
    have hV : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), ∀ i,
        HasDerivAt (fun t => (γ t).2.1 i)
          ((vecField p m α d η β σ (γ t)).2.1 i) t := by
      intro t ht i
      have h2 : HasDerivAt (fun t => (γ t).2.1)
          ((vecField p m α d η β σ (γ t)).2.1) t := (hγ t ht).snd.fst
      exact hasDerivAt_pi.mp h2 i
    have hW : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), ∀ i,
        HasDerivAt (fun t => (γ t).2.2 i)
          ((vecField p m α d η β σ (γ t)).2.2 i) t := by
      intro t ht i
      have h3 : HasDerivAt (fun t => (γ t).2.2)
          ((vecField p m α d η β σ (γ t)).2.2) t := (hγ t ht).snd.snd
      exact hasDerivAt_pi.mp h3 i
    have hγC : ContinuousOn γ (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      HasDerivAt.continuousOn hγ
    have huC : ContinuousOn (fun t => (γ t).1) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      continuous_fst.comp_continuousOn hγC
    have hvC : ContinuousOn (fun t => (γ t).2.1) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn hγC
    have huCi : ∀ i, ContinuousOn (fun t => (γ t).1 i) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      fun i => (continuous_apply i).comp_continuousOn huC
    have hvCi : ∀ i, ContinuousOn (fun t => (γ t).2.1 i) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      fun i => (continuous_apply i).comp_continuousOn hvC
    have hmuC : ∀ i, ContinuousOn (fun t => (diffMatrix p m α *ᵥ (γ t).1) i)
        (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      fun i => (continuous_mulVec_apply p m α i).comp_continuousOn huC
    have hmvC : ∀ i, ContinuousOn (fun t => (diffMatrix p m α *ᵥ (γ t).2.1) i)
        (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      fun i => (continuous_mulVec_apply p m α i).comp_continuousOn hvC
    have hguC : ∀ i, ContinuousOn
        (fun t => (diffMatrix p m α *ᵥ (γ t).1) i + reactF σ β ((γ t).1 i) ((γ t).2.1 i))
        (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
      intro i
      refine ContinuousOn.add (hmuC i) ?_
      have hrc : Continuous fun q : ℝ × ℝ => reactF σ β q.1 q.2 := by
        simp only [reactF]
        fun_prop
      exact hrc.comp_continuousOn ((huCi i).prodMk (hvCi i))
    have hgvC : ∀ i, ContinuousOn
        (fun t => d * (diffMatrix p m α *ᵥ (γ t).2.1) i
          + reactG η β ((γ t).1 i) ((γ t).2.1 i))
        (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
      intro i
      refine ContinuousOn.add (ContinuousOn.mul continuousOn_const (hmvC i)) ?_
      have hrc : Continuous fun q : ℝ × ℝ => reactG η β q.1 q.2 := by
        simp only [reactG]
        fun_prop
      exact hrc.comp_continuousOn ((huCi i).prodMk (hvCi i))
    have hgwC : ∀ i, ContinuousOn
        (fun t => reactH η β ((γ t).1 i) ((γ t).2.1 i))
        (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
      intro i
      have hrc : Continuous fun q : ℝ × ℝ => reactH η β q.1 q.2 := by
        simp only [reactH]
        fun_prop
      exact hrc.comp_continuousOn ((huCi i).prodMk (hvCi i))
    refine ⟨ε, hε, (fun t => (γ t).1, fun t => (γ t).2.1, fun t => (γ t).2.2),
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact fun t ht i => hU t ht i
    · exact fun t ht i => hV t ht i
    · exact fun t ht i => hW t ht i
    · intro i
      exact contDiffOn_one_of_hasDerivAt
        (c := fun t => (γ t).1 i)
        (g := fun t => (diffMatrix p m α *ᵥ (γ t).1) i
          + reactF σ β ((γ t).1 i) ((γ t).2.1 i))
        (fun t ht => hU t ht i) (hguC i)
    · intro i
      exact contDiffOn_one_of_hasDerivAt
        (c := fun t => (γ t).2.1 i)
        (g := fun t => d * (diffMatrix p m α *ᵥ (γ t).2.1) i
          + reactG η β ((γ t).1 i) ((γ t).2.1 i))
        (fun t ht => hV t ht i) (hgvC i)
    · intro i
      exact contDiffOn_one_of_hasDerivAt (c := fun t => (γ t).2.2 i)
        (g := fun t => reactH η β ((γ t).1 i) ((γ t).2.1 i))
        (fun t ht => hW t ht i) (hgwC i)
    · exact congrArg Prod.fst hγ0
    · exact congrArg (fun x => x.2.1) hγ0
    · exact congrArg (fun x => x.2.2) hγ0
    · intro z' hsol' hu0 hv0 hw0
      have hf' : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt (fun t => (z'.1 t, z'.2.1 t, z'.2.2 t))
            (vecField p m α d η β σ (z'.1 t, z'.2.1 t, z'.2.2 t)) t :=
        fun t ht => packed_hasDerivAt p m α d η β σ z'.1 z'.2.1 z'.2.2 _ hsol' t ht
      have heq0 : (fun t => (z'.1 t, z'.2.1 t, z'.2.2 t)) t₀ = γ t₀ := by
        simp only [hu0, hv0, hw0, hγ0]
      have hall : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
          (z'.1 t, z'.2.1 t, z'.2.2 t) = γ t :=
        fun t ht => packed_eq_of_mem_Ioo p m α d η β σ t₀ ε hε _ _ hf' hγ heq0 ht
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        exact congrArg Prod.fst (hall t ht)
      · intro t ht
        exact congrArg (fun x => x.2.1) (hall t ht)
      · intro t ht
        exact congrArg (fun x => x.2.2) (hall t ht)

end WantedExt.Biology.CoralCalcificationWanted
