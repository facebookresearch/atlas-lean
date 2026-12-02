/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# The logarithmic barrier for a linear program

The model is `min cᵀx` on `Ax = b, x ≥ 0`; the barrier is minimized over the positive feasible
points. The central-path equations furnish a certificate of strict minimization without requiring
full row rank. For `μ > 0`, under strict primal and dual feasibility, the barrier attains its
minimum on a compact sublevel set. Stationarity on the constraint kernel produces a dual
multiplier; full row rank makes it unique.
-/

open Matrix
open scoped BigOperators

namespace MathlibExt.Analysis.LPBarrier

variable {ι κ : Type*} [Fintype κ]

/-- The positive feasible points of the equality-constrained linear program: `Ax = b` and `x > 0`
coordinatewise. -/
def positiveFeasible (A : Matrix ι κ ℝ) (b : ι → ℝ) : Set (κ → ℝ) :=
  {x | A *ᵥ x = b ∧ ∀ j, 0 < x j}

/-- A point is in the barrier domain exactly when it satisfies the equality constraint and all
coordinates are strictly positive. -/
theorem mem_positiveFeasible_iff {A : Matrix ι κ ℝ} {b : ι → ℝ} {x : κ → ℝ} :
    x ∈ positiveFeasible A b ↔ A *ᵥ x = b ∧ ∀ j, 0 < x j :=
  Iff.rfl

/-- The objective `cᵀx - μ ∑ j, log (x j)` of the logarithmic-barrier subproblem. It uses Mathlib's
total real logarithm; the minimization domain is `positiveFeasible A b`. -/
noncomputable def objective (c : κ → ℝ) (μ : ℝ) (x : κ → ℝ) : ℝ :=
  c ⬝ᵥ x - μ * ∑ j, Real.log (x j)

/-- Evaluate the barrier objective as its linear term minus the parameter times the sum of
coordinate logarithms. -/
theorem objective_eq (c : κ → ℝ) (μ : ℝ) (x : κ → ℝ) :
    objective c μ x = c ⬝ᵥ x - μ * ∑ j, Real.log (x j) :=
  rfl

variable [Fintype ι]

/-- Suppose `Ax = Az = b` and every coordinate of `x` and `z` is strictly positive. Given dual
stationarity `Aᵀy + s = c` and complementarity `xⱼsⱼ = μ`, the objective gap is the sum of the
scalar gaps `t - 1 - log t` at `t = zⱼ/xⱼ`, scaled by `μ`. The identity does not require `μ > 0`. -/
theorem objective_sub_eq_sum_of_certificate {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x z s : κ → ℝ} {y : ι → ℝ}
    (hx : x ∈ positiveFeasible A b) (hz : z ∈ positiveFeasible A b)
    (hdual : Aᵀ *ᵥ y + s = c) (hcomp : ∀ j, x j * s j = μ) :
    objective c μ z - objective c μ x = μ * ∑ j,
      (z j / x j - 1 - Real.log (z j / x j)) := by
  obtain ⟨hxEq, hxPos⟩ := mem_positiveFeasible_iff.mp hx
  obtain ⟨hzEq, hzPos⟩ := mem_positiveFeasible_iff.mp hz
  have hlinear : c ⬝ᵥ (z - x) = μ * ∑ j, (z j / x j - 1) := by
    rw [← hdual, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ y) (z - x),
      Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_sub, hzEq, hxEq, sub_self,
      dotProduct_zero, zero_add, Finset.mul_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    change s j * (z j - x j) = μ * (z j / x j - 1)
    rw [← hcomp j]
    field_simp [ne_of_gt (hxPos j)]
  have hlog : (∑ j, Real.log (z j)) - (∑ j, Real.log (x j)) =
      ∑ j, Real.log (z j / x j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (Real.log_div (ne_of_gt (hzPos j)) (ne_of_gt (hxPos j))).symm
  calc
    _ = c ⬝ᵥ (z - x) - μ * ((∑ j, Real.log (z j)) - (∑ j, Real.log (x j))) := by
      simp only [objective_eq, dotProduct_sub]
      ring
    _ = _ := by
      simp only [hlinear, hlog, Finset.sum_sub_distrib, mul_sub]

/-- At a positive parameter, the barrier objective is strictly smaller at a primal point satisfying
stationarity and complementarity than at any other positive feasible point. -/
theorem objective_lt_of_certificate {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x z s : κ → ℝ} {y : ι → ℝ}
    (hμ : 0 < μ) (hx : x ∈ positiveFeasible A b) (hz : z ∈ positiveFeasible A b)
    (hdual : Aᵀ *ᵥ y + s = c) (hcomp : ∀ j, x j * s j = μ) (hne : z ≠ x) :
    objective c μ x < objective c μ z := by
  have hxPos := (mem_positiveFeasible_iff.mp hx).2
  have hzPos := (mem_positiveFeasible_iff.mp hz).2
  have hratio (j : κ) : 0 < z j / x j := div_pos (hzPos j) (hxPos j)
  have hcoord : ∃ j, z j ≠ x j := by
    by_contra h
    apply hne
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hcoord
  have hi' : z i / x i ≠ 1 := by
    intro h
    apply hi
    simpa only [one_mul] using (div_eq_iff (ne_of_gt (hxPos i))).mp h
  have hsum : 0 < ∑ j, (z j / x j - 1 - Real.log (z j / x j)) :=
    Finset.sum_pos' (fun j _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hratio j)))
      ⟨i, Finset.mem_univ i, sub_pos.mpr (Real.log_lt_sub_one_of_pos (hratio i) hi')⟩
  apply sub_pos.mp
  rw [objective_sub_eq_sum_of_certificate hx hz hdual hcomp]
  exact mul_pos hμ hsum

/-- At a positive parameter, the certified point `x` minimizes the barrier on the positive
feasible set. Any positive feasible minimizer equals `x`. This does not assert existence of a
central-path certificate. -/
theorem isMinOn_and_eq_of_certificate {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x s : κ → ℝ} {y : ι → ℝ}
    (hμ : 0 < μ) (hx : x ∈ positiveFeasible A b)
    (hdual : Aᵀ *ᵥ y + s = c) (hcomp : ∀ j, x j * s j = μ) :
    IsMinOn (objective c μ) (positiveFeasible A b) x ∧
      ∀ z ∈ positiveFeasible A b, IsMinOn (objective c μ) (positiveFeasible A b) z → z = x := by
  refine ⟨isMinOn_iff.mpr ?_, ?_⟩
  · intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · exact (objective_lt_of_certificate hμ hx hz hdual hcomp hzx).le
  · intro z hz hm
    by_contra hzx
    have hlt := objective_lt_of_certificate hμ hx hz hdual hcomp hzx
    exact hlt.not_ge (isMinOn_iff.mp hm x hx)

-- A tangent bound for the logarithm gives a linear lower bound on the scalar barrier.
private theorem scalar_barrier_bound {μ s t : ℝ} (hμ : 0 < μ) (hs : 0 < s) (ht : 0 < t) :
    (s / 2) * t + μ * (1 - Real.log (2 * μ / s)) ≤ s * t - μ * Real.log t := by
  let u := 2 * μ / s
  have hu : 0 < u := div_pos (mul_pos two_pos hμ) hs
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht hu)
  rw [Real.log_div ht.ne' hu.ne'] at hlog
  have hu' : s * u = 2 * μ := by
    dsimp [u]
    field_simp [hs.ne']
  have hfrac : μ * (t / u) = (s / 2) * t := by
    field_simp [hu.ne']
    nlinarith only [hu']
  have hx := mul_le_mul_of_nonneg_left hlog hμ.le
  rw [mul_sub, mul_sub, hfrac, mul_one] at hx
  change (s / 2) * t + μ * (1 - Real.log u) ≤ _
  linarith only [hx]

-- A strict dual witness bounds every coordinate of a primal barrier sublevel away from both
-- zero and infinity. Full row rank is not needed for this compactness step.
private theorem exists_barrier_minimizer {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) {x₀ s : κ → ℝ} {y : ι → ℝ} (hx₀ : x₀ ∈ positiveFeasible A b)
    (hs : ∀ j, 0 < s j) (hd : Aᵀ *ᵥ y + s = c) :
    ∃ x ∈ positiveFeasible A b, IsMinOn (objective c μ) (positiveFeasible A b) x := by
  classical
  let β (j : κ) := μ * (1 - Real.log (2 * μ / s j))
  let φ (j : κ) (t : ℝ) := s j * t - μ * Real.log t - β j
  have hφ (j : κ) {t : ℝ} (ht : 0 < t) : (s j / 2) * t ≤ φ j t := by
    apply le_sub_iff_add_le.mpr
    exact scalar_barrier_bound hμ (hs j) ht
  have hsplit (x : κ → ℝ) (hx : A *ᵥ x = b) :
      objective c μ x = y ⬝ᵥ b + ∑ j, β j + ∑ j, φ j (x j) := by
    rw [objective_eq, ← hd, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ y) x,
      Matrix.dotProduct_transpose_mulVec, hx]
    simp only [φ, dotProduct, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  let T := ∑ j, φ j (x₀ j)
  let lo (j : κ) := Real.exp (-(T + β j) / μ)
  let hi (j : κ) := 2 * T / s j
  let K := Set.Icc lo hi ∩ {x : κ → ℝ | A *ᵥ x = b}
  have hsub {x : κ → ℝ} (hx : x ∈ positiveFeasible A b)
      (hlevel : objective c μ x ≤ objective c μ x₀) : x ∈ K := by
    obtain ⟨hAx, hpos⟩ := mem_positiveFeasible_iff.mp hx
    have hsum : ∑ j, φ j (x j) ≤ T := by
      rw [hsplit x hAx, hsplit x₀ (mem_positiveFeasible_iff.mp hx₀).1] at hlevel
      exact le_of_add_le_add_left hlevel
    have hg (j : κ) : φ j (x j) ≤ T := by
      refine (Finset.single_le_sum (f := fun k ↦ φ k (x k)) (fun k _ ↦ ?_)
        (Finset.mem_univ j)).trans hsum
      exact (mul_nonneg (div_nonneg (hs k).le zero_le_two) (hpos k).le).trans (hφ k (hpos k))
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, hAx⟩
    · apply (Real.le_log_iff_exp_le (hpos j)).mp
      apply (div_le_iff₀ hμ).mpr
      have hh := hg j
      dsimp only [φ] at hh
      nlinarith only [hh, mul_nonneg (hs j).le (hpos j).le]
    · apply (le_div_iff₀ (hs j)).mpr
      have hh := (hφ j (hpos j)).trans (hg j)
      linarith only [hh]
  have hKsub {x : κ → ℝ} (hx : x ∈ K) : x ∈ positiveFeasible A b :=
    mem_positiveFeasible_iff.mpr ⟨hx.2, fun j ↦ (Real.exp_pos _).trans_le (hx.1.1 j)⟩
  have hA : Continuous (fun x : κ → ℝ ↦ A *ᵥ x) := by
    apply continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
  have hcompact : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hA continuous_const)
  have hcont : ContinuousOn (objective c μ) K := by
    change ContinuousOn (fun x : κ → ℝ ↦ (∑ j, c j * x j) - μ * ∑ j, Real.log (x j)) K
    apply ContinuousOn.sub
    · exact (continuous_finsetSum _ (fun j _ ↦ continuous_const.mul
        (continuous_apply j))).continuousOn
    · apply continuousOn_const.mul
      refine continuousOn_finsetSum _ (fun j _ ↦ (continuous_apply j).continuousOn.log ?_)
      intro x hx
      exact ((mem_positiveFeasible_iff.mp (hKsub hx)).2 j).ne'
  have hK₀ := hsub hx₀ le_rfl
  obtain ⟨x, hx, hm⟩ := hcompact.exists_isMinOn ⟨x₀, hK₀⟩ hcont
  refine ⟨x, hKsub hx, isMinOn_iff.mpr (fun z hz ↦ ?_)⟩
  by_cases q : objective c μ z ≤ objective c μ x₀
  · exact isMinOn_iff.mp hm z (hsub hz q)
  · exact (isMinOn_iff.mp hm x₀ hK₀).trans (le_of_not_ge q)

-- Stationarity along the feasible lines gives a covector annihilating the constraint kernel.
omit [Fintype ι] in
private theorem barrier_annihilates_kernel {A : Matrix ι κ ℝ} {b : ι → ℝ} {c : κ → ℝ}
    {μ : ℝ} {x : κ → ℝ} (hx : x ∈ positiveFeasible A b)
    (hm : IsMinOn (objective c μ) (positiveFeasible A b) x)
    (w : κ → ℝ) (hw : A *ᵥ w = 0) : (c - (fun j ↦ μ / x j)) ⬝ᵥ w = 0 := by
  obtain ⟨hAx, hpos⟩ := mem_positiveFeasible_iff.mp hx
  let p (t : ℝ) : κ → ℝ := x + t • w
  let f (t : ℝ) := objective c μ (p t)
  have hp0 : p 0 = x := by simp [p]
  have hline (t : ℝ) : A *ᵥ p t = b := by
    rw [show p t = x + t • w from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, hAx, hw,
      smul_zero, add_zero]
  have hneigh : ∀ᶠ t in nhds (0 : ℝ), ∀ j, 0 < p t j := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun t : ℝ ↦ p t j) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hzero : 0 < p 0 j := hp0 ▸ hpos j
    exact (hc.continuousAt.eventually (lt_mem_nhds hzero))
  have hlocal : IsLocalMin f 0 := by
    filter_upwards [hneigh] with t ht
    change objective c μ (p 0) ≤ objective c μ (p t)
    rw [hp0]
    exact isMinOn_iff.mp hm _ (mem_positiveFeasible_iff.mpr ⟨hline t, ht⟩)
  let g (j : κ) (t : ℝ) := c j * p t j - μ * Real.log (p t j)
  have heq : f = fun t ↦ ∑ j, g j t := by
    funext t
    simp only [f, objective_eq, dotProduct, g, Finset.sum_sub_distrib, Finset.mul_sum]
  have hg (j : κ) : HasDerivAt (g j) ((c j - μ / x j) * w j) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ p t j) (w j) 0 := by
      simpa only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_add, id_eq] using
        (hasDerivAt_const (0 : ℝ) (x j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (w j))
    have hlog := hp.log (show p 0 j ≠ 0 by rw [hp0]; exact (hpos j).ne')
    rw [hp0] at hlog
    convert (hp.const_mul (c j)).sub (hlog.const_mul μ) using 1
    ring
  have hderiv : HasDerivAt f ((c - (fun j ↦ μ / x j)) ⬝ᵥ w) 0 := by
    rw [heq]
    exact HasDerivAt.fun_sum (fun j _ ↦ hg j)
  exact hlocal.hasDerivAt_eq_zero hderiv

-- Every dual of a finite coordinate space is represented by its values on the unit vectors.
private theorem dual_apply_eq_dotProduct {τ : Type*} [Fintype τ] [DecidableEq τ]
    (l : Module.Dual ℝ (τ → ℝ)) (w : τ → ℝ) :
    l w = (fun j ↦ l (Pi.single j 1)) ⬝ᵥ w := by
  calc
    l w = l (∑ j, Pi.single j (w j)) := by rw [LinearMap.sum_single_apply]
    _ = ∑ j, l (Pi.single j (w j)) := map_sum l _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (Pi.single j (w j) : τ → ℝ) = w j • Pi.single j 1 := by
        ext k
        by_cases hk : k = j <;> simp [hk]
      rw [he, map_smul, smul_eq_mul, mul_comm]

-- The annihilator of the kernel of the constraint map is its transpose range.
private theorem exists_stationarity_multiplier {A : Matrix ι κ ℝ} {a : κ → ℝ}
    (ha : ∀ w : κ → ℝ, A *ᵥ w = 0 → a ⬝ᵥ w = 0) : ∃ y : ι → ℝ, Aᵀ *ᵥ y = a := by
  classical
  let l : Module.Dual ℝ (κ → ℝ) :=
    { toFun := fun w ↦ a ⬝ᵥ w
      map_add' := fun u v ↦ dotProduct_add _ _ _
      map_smul' := fun s w ↦ dotProduct_smul s a w }
  have hdual : l ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    exact (Submodule.mem_dualAnnihilator l).mpr (fun w hw ↦
      ha w (LinearMap.mem_ker.mp hw))
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hdual
  obtain ⟨d, hd⟩ := LinearMap.mem_range.mp hdual
  let y (i : ι) := d (Pi.single i 1)
  have he (w : κ → ℝ) : w ⬝ᵥ (Aᵀ *ᵥ y) = a ⬝ᵥ w := by
    rw [Matrix.dotProduct_transpose_mulVec, ← dual_apply_eq_dotProduct d (A *ᵥ w)]
    exact DFunLike.congr_fun hd w
  refine ⟨y, funext (fun j ↦ ?_)⟩
  simpa only [dotProduct_comm (Pi.single j (1 : ℝ)), dotProduct_single_one] using
    he (Pi.single j 1)

private theorem transpose_mulVec_injective_of_full_row_rank {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : A.rank = m) : Function.Injective Aᵀ.mulVec := by
  have hA : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
  intro y z hyz
  funext i
  obtain ⟨w, hw⟩ := hA (Pi.single i 1)
  have h := congrArg (fun v ↦ w ⬝ᵥ v) hyz
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec, hw,
    dotProduct_single_one, dotProduct_single_one] at h
  exact h

/-- `(x, y, s)` satisfies the central-path equations with parameter `ν` for the linear program
`min cᵀx, Ax = b, x ≥ 0` and its dual `max bᵀy, Aᵀy + s = c, s ≥ 0`: `x ∘ s = ν 1`, `Ax = b`,
`Aᵀy + s = c`, `x > 0`, `s > 0`. The predicate is just these equations and inequalities. Under the
standing assumptions and for `ν > 0` there is exactly one solution, the point of the central path
with parameter `ν`; without them there may be none, or (when `A` has deficient row rank) many
choices of `y`. -/
def IsCentralPathPoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (ν : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  (∀ i, x i * s i = ν) ∧ A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = c ∧ (∀ i, 0 < x i) ∧ ∀ i, 0 < s i

/-- Standing assumptions for the central path: `A` has full row rank and
both programs have strictly feasible solutions. -/
def StandingAssumptions {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    Prop :=
  A.rank = m ∧ (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = b) ∧
    ∃ (y : Fin m → ℝ) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ Aᵀ *ᵥ y + s = c

/-- For a strictly feasible primal and dual linear program with full row rank and a positive
barrier parameter, the positive feasible set has a unique minimizer of the logarithmic barrier.
It is the primal component of the unique solution of the central-path equations, whose slack is
`μ / x j` in coordinate `j`. -/
theorem existsUnique_centralPath {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (h : StandingAssumptions A b c) (μ : ℝ) (hμ : 0 < μ) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ),
      x ∈ positiveFeasible A b ∧
      IsMinOn (objective c μ) (positiveFeasible A b) x ∧
      (∀ z ∈ positiveFeasible A b, IsMinOn (objective c μ) (positiveFeasible A b) z → z = x) ∧
      IsCentralPathPoint A b c μ x y s ∧
      (∀ x' y' s', IsCentralPathPoint A b c μ x' y' s' → x' = x ∧ y' = y ∧ s' = s) ∧
      ∀ j, s j = μ / x j := by
  obtain ⟨hA, ⟨x₀, hx₀pos, hx₀eq⟩, ⟨y₀, s₀, hs₀pos, hs₀eq⟩⟩ := h
  obtain ⟨x, hx, hmin⟩ := exists_barrier_minimizer hμ
    (mem_positiveFeasible_iff.mpr ⟨hx₀eq, hx₀pos⟩) hs₀pos hs₀eq
  obtain ⟨hxeq, hxpos⟩ := mem_positiveFeasible_iff.mp hx
  let s (j : Fin n) := μ / x j
  have hspos (j : Fin n) : 0 < s j := div_pos hμ (hxpos j)
  have hcomp (j : Fin n) : x j * s j = μ := by
    change x j * (μ / x j) = μ
    field_simp [(hxpos j).ne']
  obtain ⟨y, hy⟩ := exists_stationarity_multiplier (A := A) (a := c - s)
    (fun w hw ↦ barrier_annihilates_kernel hx hmin w hw)
  have hdual : Aᵀ *ᵥ y + s = c := by rw [hy, sub_add_cancel]
  have hcert := isMinOn_and_eq_of_certificate hμ hx hdual hcomp
  refine ⟨x, y, s, hx, hmin, hcert.2, ⟨hcomp, hxeq, hdual, hxpos, hspos⟩, ?_, fun _ ↦ rfl⟩
  intro x' y' s' hp
  obtain ⟨hc', heq', hd', hp', _⟩ := hp
  have hf' : x' ∈ positiveFeasible A b := mem_positiveFeasible_iff.mpr ⟨heq', hp'⟩
  have hxx : x' = x := hcert.2 x' hf' (isMinOn_and_eq_of_certificate hμ hf' hd' hc').1
  subst x'
  have hss : s' = s := funext fun j ↦ (eq_div_iff (hxpos j).ne').mpr (by
    simpa only [mul_comm (s' j)] using hc' j)
  subst s'
  have hyy : y' = y :=
    transpose_mulVec_injective_of_full_row_rank hA (add_right_cancel (hd'.trans hdual.symm))
  exact ⟨rfl, hyy, rfl⟩

end MathlibExt.Analysis.LPBarrier
