/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Dynamics.Logistic
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Density games

In a density game (Novak, Chatterjee and Nowak 2013) the payoffs of a matrix game set the
carrying capacities of logistically growing phenotypes, instead of their reproductive rates.
With abundances `x_i ≥ 0` of the strategies `i : ι`, total abundance `x_T = ∑_j x_j`,
frequencies `y_j = x_j / x_T`, growth rates `r_i > 0` and a payoff matrix `A = (a_ij)` with
`a_ij > 0`, the dynamics is

  `ẋ_i = r_i x_i (1 - x_T / K_i)`,   `K_i = ∑_j a_ij y_j`

(`field`, `carryingCapacity`). The vector field is defined on all of `ι → ℝ`, with Lean's
convention `x / 0 = 0`; states are compared in the sup norm, and solutions are
`MathlibExt.Analysis.ODE.IsForwardSolution`s of `field r A`. The replicator equation of `A` is
`MathlibExt.Biology.Dynamics.Replicator.IsSolution` for the fitness `y ↦ A y`, and
`MathlibExt.Biology.Dynamics.Replicator.IsRestPoint` gives its rest points.

## Main results

* `equilibria_and_stability`: let `ι` be nonempty, `r_i > 0` and `a_ij > 0`. Then
  1. the frequency map `x ↦ x / x_T` is a bijection from the non-trivial equilibria
     (`x ≥ 0`, `x ≠ 0`) onto the rest points of the replicator equation in the simplex; at
     each non-trivial equilibrium every strategy present has `K_i = x_T`; and the equilibria
     are the same for all positive growth rates;
  2. if `a_ii > a_ji` for every `j ≠ i`, the monomorphic equilibrium `E_i = a_ii e_i` is
     asymptotically stable: every state near `E_i` is the initial state of a forward solution,
     those starting in the nonnegative orthant stay in it, `E_i` is Lyapunov stable, it attracts
     every forward solution that starts near it, and it is even locally exponentially stable;
  3. the origin is an equilibrium and is unstable, already for solutions that stay in the
     nonnegative orthant.

For 2, with `r_j > 0` and `a_ij > 0`, the rows other than row `i` of the Jacobian matrix of the
density game at `E_i` (`monomorphicJacobian`) vanish off the diagonal, and its diagonal entries
are `-r_i` and `-r_j (a_ii / a_ji - 1)` for `j ≠ i`; so it is Hurwitz exactly when `a_ii > a_ji`
for all `j ≠ i` (`isHurwitz_monomorphicJacobian_iff`: listing `i` first makes the matrix upper
triangular, and `Matrix.IsUpperTriangular.isHurwitz_iff` applies), and Lyapunov's indirect method
(`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`, with
existence of solutions from
`MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt`) applies.
When moreover `a_ii > a_ji` for all `j ≠ i`, each coordinate of a forward solution starting near
`E_i` solves a scalar linear equation with a coefficient that is continuous in time, so it stays
nonnegative if it starts nonnegative. For 3, the logistic solutions `s(t) e_k` along an axis start
arbitrarily close to the origin and tend to `a_kk e_k`.

## References

* S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, J. Theor. Biol. 334 (2013), 26–34,
  https://doi.org/10.1016/j.jtbi.2013.05.029, Section 2, Eqs. (2)–(4) and Theorem 1.
-/

@[expose] public section

open Filter Topology Matrix
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Dynamics.Replicator
  (IsRestPoint meanFitness isRestPoint_iff_eq_meanFitness_on_support)

namespace Domains.Biology.Ecology.DensityGame

variable {ι : Type*} [Fintype ι]

-- The total abundance `x_T = ∑ j, x j` of the abundance vector `x`.
def totalAbundance (x : ι → ℝ) : ℝ :=
  ∑ j, x j

-- The strategy frequencies `y_j = x_j / x_T`; all of them are `0` when `x_T = 0`.
noncomputable def frequency (x : ι → ℝ) : ι → ℝ :=
  fun j => x j / totalAbundance x

/-- **Carrying capacities of a density game.** For a payoff matrix `A = (a_ij)` and an abundance
vector `x : ι → ℝ`, the carrying capacity of strategy `i` is `K_i(x) = ∑_j a_ij y_j`, where
`y_j = x_j / x_T` and `x_T = ∑_j x_j` (so `K = A *ᵥ y` for `y = frequency x`), with Lean's
convention `x / 0 = 0` in `y_j`. For nonnegative nonzero `x`, the `y_j` are the strategy
frequencies and `K_i(x)` is the payoff of strategy `i` against the population.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, J. Theor. Biol. 334 (2013),
26–34, Eq. (2b). -/
noncomputable def carryingCapacity (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  A *ᵥ frequency x

/-- **Density game.** The vector field of the density game with growth rates `r : ι → ℝ` and
payoff matrix `A = (a_ij)`: for an abundance vector `x : ι → ℝ`,
`field r A x i = r_i x_i (1 - x_T / K_i(x))`, where `x_T = ∑_j x_j` is the total abundance and
`K_i(x) = ∑_j a_ij (x_j / x_T)` is the carrying capacity of strategy `i` (`carryingCapacity`).
The model has `r_i > 0`, `a_ij > 0` and `x` in the nonnegative orthant; the definition accepts
any real inputs, with Lean's convention `x / 0 = 0` for the quotients.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, J. Theor. Biol. 334 (2013),
26–34, Eqs. (2a)–(2b). -/
noncomputable def field (r : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => r i * x i * (1 - totalAbundance x / carryingCapacity A x i)

/-! ### Elementary identities -/

-- `K_i(x) = (A x)_i / x_T` for every `x`.
theorem carryingCapacity_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    carryingCapacity A x i = (A *ᵥ x) i / totalAbundance x := by
  simp only [carryingCapacity, frequency, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

-- The field without frequencies, `r_i x_i (1 - x_T² / (A x)_i)`, for every `x`.
theorem field_apply (r : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    field r A x i = r i * x i * (1 - totalAbundance x ^ 2 / (A *ᵥ x) i) := by
  simp only [field, carryingCapacity_apply, div_div_eq_mul_div, sq]

-- A nonnegative nonzero state has positive total abundance.
theorem totalAbundance_pos {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hx0 : x ≠ 0) :
    0 < totalAbundance x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  exact Finset.sum_pos' (fun k _ => hx k) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hx j) hj.symm⟩

-- A positive matrix maps a nonnegative nonzero vector to a positive vector.
private theorem mulVec_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) {x : ι → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hx0 : x ≠ 0) (i : ι) : 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hx k))
    ⟨j, Finset.mem_univ j, mul_pos (hA i j) (lt_of_le_of_ne (hx j) hj.symm)⟩

/-! ### Equilibria and replicator rest points -/

-- Whether `x` is an equilibrium does not depend on the (nonzero) growth rates.
theorem field_eq_zero_iff_of_ne_zero {r r' : ι → ℝ} (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0)
    (A : Matrix ι ι ℝ) (x : ι → ℝ) : field r' A x = 0 ↔ field r A x = 0 := by
  simp only [funext_iff, field, Pi.zero_apply, mul_assoc, mul_eq_zero, hr, hr', false_or]

-- For `r_i > 0` and `a_ij > 0`, at a nonnegative nonzero state the field vanishes iff every
-- present strategy has carrying capacity equal to the total abundance.
theorem field_eq_zero_iff {r : ι → ℝ} {A : Matrix ι ι ℝ} (hr : ∀ i, 0 < r i)
    (hA : ∀ i j, 0 < A i j) {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hx0 : x ≠ 0) :
    field r A x = 0 ↔ ∀ i, x i ≠ 0 → carryingCapacity A x i = totalAbundance x := by
  have hT := totalAbundance_pos hx hx0
  have hK : ∀ i, 0 < carryingCapacity A x i := fun i => by
    rw [carryingCapacity_apply]
    exact div_pos (mulVec_pos hA hx hx0 i) hT
  constructor
  · intro h i hi
    have hi' := congrFun h i
    simp only [field, Pi.zero_apply, mul_eq_zero, (hr i).ne', hi, false_or, or_false,
      sub_eq_zero] at hi'
    rw [eq_div_iff (hK i).ne', one_mul] at hi'
    exact hi'
  · intro h
    funext i
    by_cases hi : x i = 0
    · simp [field, hi]
    · simp [field, h i hi, div_self hT.ne']

-- The frequencies of a nonnegative nonzero state lie in the simplex.
theorem frequency_mem_simplex {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hx0 : x ≠ 0) :
    (∀ j, 0 ≤ frequency x j) ∧ ∑ j, frequency x j = 1 := by
  have hT := totalAbundance_pos hx hx0
  refine ⟨fun j => div_nonneg (hx j) hT.le, ?_⟩
  simp only [frequency, ← Finset.sum_div]
  exact div_self hT.ne'

-- A state is its total abundance times its frequencies (when `x_T ≠ 0`).
theorem totalAbundance_smul_frequency {x : ι → ℝ} (hT : totalAbundance x ≠ 0) :
    totalAbundance x • frequency x = x := by
  funext j
  simp [frequency, mul_div_cancel₀ _ hT]

-- Scaling `y` with `∑ y = 1` by `c` gives total abundance `c`, and frequencies `y` if `c ≠ 0`.
theorem totalAbundance_smul {y : ι → ℝ} (hy : ∑ j, y j = 1) (c : ℝ) :
    totalAbundance (c • y) = c := by
  simp [totalAbundance, ← Finset.mul_sum, hy]

theorem frequency_smul {y : ι → ℝ} (hy : ∑ j, y j = 1) {c : ℝ} (hc : c ≠ 0) :
    frequency (c • y) = y := by
  funext j
  simp [frequency, totalAbundance_smul hy, mul_div_cancel_left₀ _ hc]

-- If every strategy present in `y` has payoff `c` and `∑ y = 1`, the mean payoff is `c`.
private theorem meanFitness_eq_of_forall {A : Matrix ι ι ℝ} {y : ι → ℝ} {c : ℝ}
    (h : ∀ i, y i ≠ 0 → (A *ᵥ y) i = c) (hy : ∑ j, y j = 1) :
    meanFitness (fun z => A *ᵥ z) y = c := by
  calc meanFitness (fun z => A *ᵥ z) y = ∑ i, y i * c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : y i = 0
        · simp [hi]
        · dsimp only
          rw [h i hi]
    _ = c := by rw [← Finset.sum_mul, hy, one_mul]

-- For `r_i > 0` and `a_ij > 0`, the frequency map is a bijection from the non-trivial equilibria
-- onto the replicator rest points in the simplex.
theorem bijOn_frequency {r : ι → ℝ} {A : Matrix ι ι ℝ} (hr : ∀ i, 0 < r i)
    (hA : ∀ i j, 0 < A i j) :
    Set.BijOn frequency {x | (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧ field r A x = 0}
      {y | ((∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1) ∧ IsRestPoint (fun z => A *ᵥ z) y} := by
  refine ⟨?_, ?_, ?_⟩
  · -- maps to
    rintro x ⟨hx, hx0, hF⟩
    have hK := (field_eq_zero_iff hr hA hx hx0).1 hF
    have hT := totalAbundance_pos hx hx0
    have hsimp := frequency_mem_simplex hx hx0
    have hpay : ∀ i, frequency x i ≠ 0 → (A *ᵥ frequency x) i = totalAbundance x := by
      intro i hi
      have hxi : x i ≠ 0 := fun h => hi (by simp [frequency, h])
      exact hK i hxi
    refine ⟨hsimp, isRestPoint_iff_eq_meanFitness_on_support.2 fun i hi => ?_⟩
    rw [meanFitness_eq_of_forall hpay hsimp.2]
    exact hpay i hi
  · -- injective
    rintro x ⟨hx, hx0, hF⟩ x' ⟨hx', hx0', hF'⟩ hxx'
    have hT := totalAbundance_pos hx hx0
    have hT' := totalAbundance_pos hx' hx0'
    obtain ⟨i, hi⟩ : ∃ i, frequency x i ≠ 0 := by
      by_contra h
      push Not at h
      have := (frequency_mem_simplex hx hx0).2
      simp [h] at this
    have hxi : x i ≠ 0 := fun h => hi (by simp [frequency, h])
    have hxi' : x' i ≠ 0 := fun h => hi (by rw [hxx']; simp [frequency, h])
    have h1 := (field_eq_zero_iff hr hA hx hx0).1 hF i hxi
    have h2 := (field_eq_zero_iff hr hA hx' hx0').1 hF' i hxi'
    have hTT : totalAbundance x = totalAbundance x' := by
      rw [← h1, ← h2, carryingCapacity, carryingCapacity, hxx']
    rw [← totalAbundance_smul_frequency hT.ne', ← totalAbundance_smul_frequency hT'.ne', hTT,
      hxx']
  · -- surjective
    rintro y ⟨⟨hy, hy1⟩, hrest⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy1
    set c := meanFitness (fun z => A *ᵥ z) y with hc
    have hc0 : 0 < c := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
      exact Finset.sum_pos' (fun k _ => mul_nonneg (hy k) (mulVec_pos hA hy hy0 k).le)
        ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (hy j) hj.symm) (mulVec_pos hA hy hy0 j)⟩
    have hfreq := frequency_smul hy1 hc0.ne'
    have hxnn : ∀ j, 0 ≤ (c • y) j := fun j => mul_nonneg hc0.le (hy j)
    have hx0 : c • y ≠ 0 := smul_ne_zero hc0.ne' hy0
    refine ⟨c • y, ⟨hxnn, hx0, (field_eq_zero_iff hr hA hxnn hx0).2 fun i hi => ?_⟩, hfreq⟩
    have hyi : y i ≠ 0 := fun h => hi (by simp [h])
    rw [carryingCapacity, hfreq, totalAbundance_smul hy1]
    exact isRestPoint_iff_eq_meanFitness_on_support.1 hrest i hyi

/-! ### The monomorphic equilibria -/

-- The field as an explicit function of the coordinates.
private theorem field_eq_fun (r : ι → ℝ) (A : Matrix ι ι ℝ) :
    field r A = fun x k => r k * x k * (1 - (∑ j, x j) ^ 2 / ∑ j, A k j * x j) := by
  funext x k
  rw [field_apply]
  rfl

section Monomorphic

variable [DecidableEq ι]

-- `x_T(c e_i) = c`.
theorem totalAbundance_single (i : ι) (c : ℝ) : totalAbundance (Pi.single i c : ι → ℝ) = c := by
  simp [totalAbundance]

-- `E_i = a_ii e_i` is an equilibrium when `a_ii ≠ 0`.
theorem field_single_self {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι} (hAii : A i i ≠ 0) :
    field r A (Pi.single i (A i i)) = 0 := by
  funext k
  rw [field_apply, totalAbundance_single, Pi.zero_apply]
  by_cases hk : k = i
  · subst hk
    simp [sq, hAii]
  · simp [hk]

-- The Jacobian matrix of the density game at `E_i = a_ii e_i`: row `i` is
-- `l ↦ -r_i (2 - a_il / a_ii)`, and every other row `k` vanishes off the diagonal and has the
-- diagonal entry `-r_k (a_ii / a_ki - 1)`.
noncomputable def monomorphicJacobian (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) : Matrix ι ι ℝ :=
  Matrix.of fun k l =>
    if k = i then -(r i * (2 - A i l / A i i))
    else if l = k then -(r k * (A i i / A k i - 1)) else 0

-- The density game is `C¹` near `E_i` when no `a_ki` vanishes.
theorem contDiffAt_field_single {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι}
    (hA : ∀ k, A k i ≠ 0) : ContDiffAt ℝ 1 (field r A) (Pi.single i (A i i)) := by
  rw [field_eq_fun]
  refine contDiffAt_pi.2 fun k => ?_
  have hL : ∑ j, A k j * (Pi.single i (A i i) : ι → ℝ) j ≠ 0 := by
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_ne_zero (hA k) (hA i)
  fun_prop (disch := exact hL)

-- The derivative of the density game at `E_i` is the matrix `monomorphicJacobian r A i`, when no
-- `a_ki` vanishes.
theorem hasFDerivAt_field_single {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι}
    (hA : ∀ k, A k i ≠ 0) :
    HasFDerivAt (field r A)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (monomorphicJacobian r A i)))
      (Pi.single i (A i i)) := by
  set E : ι → ℝ := Pi.single i (A i i) with hE
  rw [field_eq_fun, hasFDerivAt_pi']
  intro k
  have hS : HasFDerivAt (fun x : ι → ℝ => ∑ j, x j)
      (∑ j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) E :=
    HasFDerivAt.fun_sum fun j _ => hasFDerivAt_apply j E
  have hL : HasFDerivAt (fun x : ι → ℝ => ∑ j, A k j * x j)
      (∑ j, A k j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) E :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j E).const_mul (A k j)
  have hSE : ∑ j, E j = A i i := by simp [hE]
  have hLE : ∑ j, A k j * E j = A k i * A i i := by
    simp only [hE, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hLne : ∑ j, A k j * E j ≠ 0 := by
    rw [hLE]
    exact mul_ne_zero (hA k) (hA i)
  have hq := (hS.pow 2).fun_mul ((hasFDerivAt_inv hLne).comp E hL)
  have hf := ((hasFDerivAt_apply k E).const_mul (r k)).fun_mul (hq.const_sub 1)
  convert hf using 1
  · funext x
    simp only [div_eq_mul_inv, Function.comp_apply]
  · ext v
    have hinv : ((fun x : ℝ => x⁻¹) ∘ fun x : ι → ℝ => ∑ j, A k j * x j) E =
        (A k i * A i i)⁻¹ := by
      rw [Function.comp_apply, hLE]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, ContinuousLinearMap.proj_apply, add_apply, smul_apply, neg_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      hSE, hLE, hinv, mulVec, dotProduct, monomorphicJacobian, of_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    have hAii := hA i
    rcases eq_or_ne k i with rfl | hk
    · have hsum : ∑ l, -(r k * (2 - A k l / A k k)) * v l =
          (-2 * r k) * ∑ l, v l + (r k / A k k) * ∑ l, A k l * v l := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        field_simp
        ring
      simp only [ite_true, hsum, hE, Pi.single_eq_same]
      field_simp
      ring
    · simp only [hk, ite_false, hE, Pi.single_eq_of_ne hk, mul_zero, zero_mul, zero_add,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul]
      field_simp
      ring

-- The rank that lists `i` first: `0` for `i` and `e k + 1` for `k ≠ i`, with
-- `e = Fintype.equivFin ι`.
private noncomputable def rankFirst (i k : ι) : ℕ :=
  if k = i then 0 else (Fintype.equivFin ι k : ℕ) + 1

private theorem rankFirst_injective (i : ι) : Function.Injective (rankFirst i) := by
  intro a b h
  unfold rankFirst at h
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · simp [ha, hb] at h
  · simp [ha, hb] at h
  · simp only [ha, hb, ite_false, add_left_inj] at h
    exact (Fintype.equivFin ι).injective (Fin.ext h)

-- The linear order on `ι` that lists `i` first.
private noncomputable abbrev orderFirst (i : ι) : LinearOrder ι :=
  LinearOrder.lift' (rankFirst i) (rankFirst_injective i)

-- For the order that lists `i` first, `monomorphicJacobian r A i` is upper triangular: its rows
-- other than row `i` vanish off the diagonal.
private theorem isUpperTriangular_monomorphicJacobian (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) :
    letI := orderFirst i
    (monomorphicJacobian r A i).IsUpperTriangular := by
  let := orderFirst i
  intro k l hlk
  have hk : k ≠ i := by
    rintro rfl
    change rankFirst k l < rankFirst k k at hlk
    simp [rankFirst] at hlk
  have hlk' : l ≠ k := ne_of_lt hlk
  simp [monomorphicJacobian, hk, hlk']

-- For `r_k > 0` and `a_kl > 0`, the Jacobian at `E_i` is Hurwitz iff `a_ji < a_ii` for every
-- `j ≠ i`.
theorem isHurwitz_monomorphicJacobian_iff {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι}
    (hr : ∀ k, 0 < r k) (hA : ∀ k l, 0 < A k l) :
    (monomorphicJacobian r A i).IsHurwitz ↔ ∀ j, j ≠ i → A j i < A i i := by
  let := orderFirst i
  rw [(isUpperTriangular_monomorphicJacobian r A i).isHurwitz_iff]
  refine ⟨fun h j hj => ?_, fun h k => ?_⟩
  · have hj' := h j
    simp only [monomorphicJacobian, of_apply, hj, ite_false, ite_true] at hj'
    have h1 : 1 < A i i / A j i := by nlinarith [hr j]
    exact (one_lt_div (hA j i)).1 h1
  · rcases eq_or_ne k i with rfl | hk
    · simp only [monomorphicJacobian, of_apply, ite_true, div_self (hA k k).ne']
      linarith [hr k]
    · simp only [monomorphicJacobian, of_apply, hk, ite_false, ite_true]
      have h1 : 1 < A i i / A k i := (one_lt_div (hA k i)).2 (h k hk)
      nlinarith [hr k]

-- For `r_k > 0`, `a_kl > 0` and `a_ii > a_ji` (`j ≠ i`), forward solutions that start in the
-- nonnegative orthant near `E_i` stay in it: each coordinate solves `u' = c(t) u` with `c`
-- continuous along the solution, which stays where no `(A x)_k` vanishes.
theorem nonneg_of_nonneg_near_single {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι} (hr : ∀ k, 0 < r k)
    (hA : ∀ k l, 0 < A k l) (hinv : ∀ j, j ≠ i → A j i < A i i) :
    ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x →
      ‖x 0 - Pi.single i (A i i)‖ < δ → (∀ j, 0 ≤ x 0 j) → ∀ t, 0 ≤ t → ∀ j, 0 ≤ x t j := by
  set E : ι → ℝ := Pi.single i (A i i) with hE
  have hexp : IsLocallyExponentiallyStable (field r A) E :=
    LinearizedStability.globalSolution_decay_of_hasFDerivAt (field_single_self (hA i i).ne')
      (hasFDerivAt_field_single fun k => (hA k i).ne')
      ((isHurwitz_monomorphicJacobian_iff hr hA).2 hinv)
  obtain ⟨r₀, C, α, hr₀, hC, hα, hdec⟩ := hexp
  -- A ball around `E` on which no `(A y)_k` vanishes.
  have hU : ∀ᶠ y in 𝓝 E, ∀ k, (A *ᵥ y) k ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    have hcont : Continuous fun y : ι → ℝ => (A *ᵥ y) k :=
      (continuous_apply k).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    refine hcont.continuousAt.eventually_ne ?_
    simpa [hE] using mul_ne_zero (hA k i).ne' (hA i i).ne'
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min r₀ (ρ / (C + 1)), lt_min hr₀ (by positivity), fun x hx hx0 hnn t ht j => ?_⟩
  -- The solution stays in the ball.
  have hin : ∀ s, 0 ≤ s → ∀ k, (A *ᵥ x s) k ≠ 0 := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := hdec x hx (hx0.trans_le (min_le_left _ _)) s hs
    have h2 : ‖x 0 - E‖ < ρ / (C + 1) := hx0.trans_le (min_le_right _ _)
    have hexp1 : Real.exp (-(α * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : (C + 1) * ‖x 0 - E‖ < ρ := by
      rw [lt_div_iff₀ (by linarith)] at h2
      linarith
    calc ‖x s - E‖ ≤ C * Real.exp (-(α * s)) * ‖x 0 - E‖ := h1
      _ ≤ C * 1 * ‖x 0 - E‖ := by gcongr
      _ < ρ := by nlinarith [norm_nonneg (x 0 - E)]
  -- Each coordinate solves a scalar linear equation with a continuous coefficient.
  set c : ℝ → ℝ := fun s => r j * (1 - (∑ l, x s l) ^ 2 / (A *ᵥ x s) j) with hc
  have hcont : ContinuousOn c (Set.Ici 0) := by
    intro s hs
    have hden : (A *ᵥ x s) j ≠ 0 := hin s hs j
    simp only [mulVec, dotProduct] at hden
    have hg : ContinuousAt (fun y : ι → ℝ => r j * (1 - (∑ l, y l) ^ 2 / ∑ m, A j m * y m))
        (x s) := by
      fun_prop (disch := exact hden)
    exact (hg.comp (hx s hs).continuousAt).continuousWithinAt
  have hder : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u => x u j) (c s * x s j) s := by
    intro s hs
    have h := hasDerivAt_pi.1 (hx s hs) j
    rw [field_apply] at h
    convert h using 1
    simp only [hc, totalAbundance]
    ring
  have hzero := fun s (hs : s ∈ Set.Ici (0 : ℝ)) (hxs : x s j = 0) =>
    MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ici hcont hder hs hxs
  rcases (hnn j).eq_or_lt with h0 | h0
  · exact (hzero 0 Set.self_mem_Ici h0.symm t ht).ge
  · by_contra hneg
    push Not at hneg
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Set.Icc 0 t, x s j = 0 :=
      intermediate_value_Icc' ht (fun u hu => (hder u hu.1).continuousAt.continuousWithinAt)
        ⟨hneg.le, h0.le⟩
    exact h0.ne' (hzero s hs.1 hs0 0 Set.self_mem_Ici)

-- Part 2: for `r_k > 0`, `a_kl > 0` and `a_ii > a_ji` (`j ≠ i`), `E_i` is an equilibrium, every
-- nearby state starts a forward solution, nearby forward solutions starting in the nonnegative
-- orthant stay in it, and `E_i` is Lyapunov stable, locally attracting and locally exponentially
-- stable.
theorem monomorphic_stability {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι} (hr : ∀ k, 0 < r k)
    (hA : ∀ k l, 0 < A k l) (hinv : ∀ j, j ≠ i → A j i < A i i) :
    field r A (Pi.single i (A i i)) = 0 ∧
      (∃ δ > 0, ∀ x₀ : ι → ℝ, ‖x₀ - Pi.single i (A i i)‖ < δ →
        ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsForwardSolution (field r A) x) ∧
      (∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x →
        ‖x 0 - Pi.single i (A i i)‖ < δ → (∀ j, 0 ≤ x 0 j) → ∀ t, 0 ≤ t → ∀ j, 0 ≤ x t j) ∧
      IsLyapunovStable (field r A) (Pi.single i (A i i)) ∧
      (∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x →
        ‖x 0 - Pi.single i (A i i)‖ < δ → Tendsto x atTop (𝓝 (Pi.single i (A i i)))) ∧
      IsLocallyExponentiallyStable (field r A) (Pi.single i (A i i)) := by
  have hA0 : ∀ k, A k i ≠ 0 := fun k => (hA k i).ne'
  have h0 := field_single_self (r := r) (hA i i).ne'
  have hJ := hasFDerivAt_field_single (r := r) hA0
  have hH := (isHurwitz_monomorphicJacobian_iff hr hA).2 hinv
  have hexp : IsLocallyExponentiallyStable (field r A) (Pi.single i (A i i)) :=
    LinearizedStability.globalSolution_decay_of_hasFDerivAt h0 hJ hH
  obtain ⟨δ, _C, _α, hδ, -, -, hex⟩ := LinearizedStability.exists_solution_and_decay_of_contDiffAt
    h0 hJ hH (contDiffAt_field_single hA0)
  refine ⟨h0, ⟨δ, hδ, fun x₀ hx₀ => (hex x₀ hx₀).1⟩, nonneg_of_nonneg_near_single hr hA hinv,
    hexp.isLyapunovStable, ?_, hexp⟩
  obtain ⟨ρ, C, α, hρ, -, hα, hdec⟩ := hexp
  refine ⟨ρ, hρ, fun x hx hx0 => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht => hdec x hx hx0 t ht) ?_
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
  simpa using (hlim.const_mul C).mul_const ‖x 0 - Pi.single i (A i i)‖

end Monomorphic

/-! ### The origin -/

-- The origin is an equilibrium.
theorem field_zero (r : ι → ℝ) (A : Matrix ι ι ℝ) : field r A 0 = 0 := by
  funext k
  simp [field]

-- Part 3: for `ι` nonempty, `r_k > 0` and `a_kl > 0`, forward solutions that start arbitrarily
-- close to the origin and stay in the nonnegative orthant reach a fixed distance from it: the
-- logistic solutions `s(t) e_k` along an axis.
theorem exists_escape_zero [Nonempty ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    (hr : ∀ k, 0 < r k) (hA : ∀ k l, 0 < A k l) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x ∧
      (∀ t, 0 ≤ t → ∀ j, 0 ≤ x t j) ∧ ‖x 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t‖ := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ι›
  have ha : 0 < A k k := hA k k
  refine ⟨A k k / 2, half_pos ha, fun δ hδ => ?_⟩
  set c := min δ (A k k) / 2 with hc
  have hc0 : 0 < c := half_pos (lt_min hδ ha)
  have hcδ : c < δ := by
    have := min_le_left δ (A k k)
    linarith
  set s := MathlibExt.Biology.Dynamics.Logistic.logistic (r k) (A k k) c with hs
  have hden : ∀ t, 0 ≤ t → 0 < A k k + c * (Real.exp (r k * t) - 1) := fun t ht =>
    MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos ha hc0
      (Or.inl (mul_nonneg (hr k).le ht))
  have hspos : ∀ t, 0 ≤ t → 0 < s t := fun t ht =>
    div_pos (by positivity) (hden t ht)
  refine ⟨fun t => Pi.single k (s t), fun t ht => ?_, fun t ht j => ?_, ?_, ?_⟩
  · have hsd := MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic (r := r k)
      (K := A k k) (x₀ := c) (t := t) ha.ne' (hden t ht).ne'
    have hmv : ∀ j, (A *ᵥ Pi.single k (s t)) j = A j k * s t := fun j => by simp
    rw [hasDerivAt_pi]
    intro j
    rw [field_apply, totalAbundance_single, hmv]
    rcases eq_or_ne j k with rfl | hj
    · simp only [Pi.single_eq_same]
      convert hsd using 1
      have := (hspos t ht).ne'
      field_simp
      rfl
    · simp only [Pi.single_eq_of_ne hj, mul_zero, zero_mul]
      exact hasDerivAt_const t 0
  · rcases eq_or_ne j k with rfl | hj
    · simpa using (hspos t ht).le
    · simp [Pi.single_eq_of_ne hj]
  · rw [Pi.norm_single, hs, MathlibExt.Biology.Dynamics.Logistic.logistic_zero c ha.ne',
      Real.norm_of_nonneg hc0.le]
    exact hcδ
  · have hlim := MathlibExt.Biology.Dynamics.Logistic.tendsto_logistic_atTop (K := A k k)
      (hr k) hc0
    obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (lt_mem_nhds (half_lt_self ha))).and
      (eventually_ge_atTop 0)).exists
    refine ⟨t, ht0, ?_⟩
    rw [Pi.norm_single, Real.norm_of_nonneg (hspos t ht0).le]
    exact ht.le

-- For `ι` nonempty, `r_k > 0` and `a_kl > 0`, the origin is not Lyapunov stable.
theorem not_isLyapunovStable_zero [Nonempty ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    (hr : ∀ k, 0 < r k) (hA : ∀ k l, 0 < A k l) : ¬ IsLyapunovStable (field r A) 0 := by
  obtain ⟨ε, hε, h⟩ := exists_escape_zero hr hA
  refine not_isLyapunovStable_of_escape hε fun δ hδ => ?_
  obtain ⟨x, hx, -, hx0, t, ht, hxt⟩ := h δ hδ
  exact ⟨x, hx, by simpa using hx0, t, ht, by simpa using hxt⟩

/-! ### The theorem -/

/-- **Density-game equilibria, monomorphic stability and the unstable origin.** Let `ι` be a
nonempty finite set of strategies, `r_i > 0` the growth rates and `A = (a_ij)` a payoff matrix
with `a_ij > 0`, and consider the density game `ẋ_i = r_i x_i (1 - x_T / K_i)` with
`x_T = ∑_j x_j` and `K_i = ∑_j a_ij x_j / x_T` (`field r A`, defined with Lean's convention
`x / 0 = 0`; states carry the sup norm).

1. The frequency map `x ↦ x / x_T` (`frequency`) is a bijection from the non-trivial equilibria
   (`x_j ≥ 0` for all `j`, `x ≠ 0` and `field r A x = 0`) onto the rest points of the replicator
   equation `ẏ_i = y_i ((A y)_i - ∑_j y_j (A y)_j)` in the simplex (`y_j ≥ 0`, `∑_j y_j = 1`
   and `IsRestPoint (fun z => A *ᵥ z) y`). At every non-trivial equilibrium each strategy
   present (`x_i ≠ 0`) has carrying capacity `K_i = x_T`. For any other growth rates `r'_i > 0`,
   `field r' A x = 0` iff `field r A x = 0`, for every `x`.
2. If `a_ii > a_ji` for every `j ≠ i`, the monomorphic equilibrium `E_i = a_ii e_i`
   (`Pi.single i (A i i)`) is asymptotically stable: `field r A E_i = 0`; for some `δ > 0`,
   every state within `δ` of `E_i` is the initial state `x 0` of a forward solution `x`
   (`IsForwardSolution`: `x` has derivative `field r A (x t)` at every time `t ≥ 0`); for some
   `δ > 0`, every forward solution with `x 0` in the nonnegative orthant and within `δ` of `E_i`
   stays in the nonnegative orthant; `E_i` is Lyapunov stable (`IsLyapunovStable`); for some
   `δ > 0`, every forward solution with `x 0` within `δ` of `E_i` tends to `E_i`; and `E_i` is
   locally exponentially stable (`IsLocallyExponentiallyStable`).
3. The origin is an equilibrium (`field r A 0 = 0`) and is not Lyapunov stable. More precisely,
   there is `ε > 0` such that for every `δ > 0` some forward solution with `x t j ≥ 0` for all
   `t ≥ 0` and all `j` has `‖x 0‖ < δ` and `ε ≤ ‖x t‖` for some `t ≥ 0`.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, J. Theor. Biol. 334 (2013),
26–34, Section 2, Eqs. (2)–(4) and Theorem 1 (i)–(ii), and Section 1, main result 1 (the unstable
trivial equilibrium); the forward solutions from states near `E_i`, the invariance of the
nonnegative orthant there, the local exponential stability of `E_i` and the escaping logistic
solutions along an axis are derived here. -/
theorem equilibria_and_stability [Nonempty ι] [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    (hr : ∀ i, 0 < r i) (hA : ∀ i j, 0 < A i j) :
    (Set.BijOn frequency {x | (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧ field r A x = 0}
        {y | ((∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1) ∧ IsRestPoint (fun z => A *ᵥ z) y} ∧
      (∀ x : ι → ℝ, (∀ j, 0 ≤ x j) → x ≠ 0 → field r A x = 0 →
        ∀ i, x i ≠ 0 → carryingCapacity A x i = totalAbundance x) ∧
      ∀ r' : ι → ℝ, (∀ i, 0 < r' i) → ∀ x, field r' A x = 0 ↔ field r A x = 0) ∧
    (∀ i, (∀ j, j ≠ i → A j i < A i i) →
      field r A (Pi.single i (A i i)) = 0 ∧
      (∃ δ > 0, ∀ x₀ : ι → ℝ, ‖x₀ - Pi.single i (A i i)‖ < δ →
        ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsForwardSolution (field r A) x) ∧
      (∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x →
        ‖x 0 - Pi.single i (A i i)‖ < δ → (∀ j, 0 ≤ x 0 j) → ∀ t, 0 ≤ t → ∀ j, 0 ≤ x t j) ∧
      IsLyapunovStable (field r A) (Pi.single i (A i i)) ∧
      (∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x →
        ‖x 0 - Pi.single i (A i i)‖ < δ → Tendsto x atTop (𝓝 (Pi.single i (A i i)))) ∧
      IsLocallyExponentiallyStable (field r A) (Pi.single i (A i i))) ∧
    field r A 0 = 0 ∧ ¬ IsLyapunovStable (field r A) 0 ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → ι → ℝ, IsForwardSolution (field r A) x ∧
        (∀ t, 0 ≤ t → ∀ j, 0 ≤ x t j) ∧ ‖x 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t‖ :=
  ⟨⟨bijOn_frequency hr hA, fun _ hx hx0 hF => (field_eq_zero_iff hr hA hx hx0).1 hF,
      fun _ hr' => field_eq_zero_iff_of_ne_zero (fun i => (hr i).ne') (fun i => (hr' i).ne') A⟩,
    fun _ hinv => monomorphic_stability hr hA hinv, field_zero r A,
    not_isLyapunovStable_zero hr hA, exists_escape_zero hr hA⟩

end Domains.Biology.Ecology.DensityGame
