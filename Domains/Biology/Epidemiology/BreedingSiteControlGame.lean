/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Repressilator
public import MathlibExt.Algebra.Polynomial.CubicHopf
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hopf oscillations from imitation dynamics of household breeding-site control

Rahman, Kottegoda and Stolerman couple the stage-structured mosquito model of Dumont and Thuilliez
with imitation dynamics of the households that remove breeding sites. With aquatic mosquitoes
`L_v`, adult mosquitoes `A_v` and the fraction `w ∈ [0, 1]` of households performing breeding-site
control, the model is

  `L_v' = r b A_v (1 - L_v / K_v(w)) - (νL + μL) L_v`,   `K_v(w) = Kmax - w (Kmax - Kmin)`,
  `A_v' = νL L_v - μA A_v`,
  `w' = k w (1 - w) (-rc + rd m A_v)`,

where `r` is the sex ratio, `b` the egg-laying rate, `νL` the aquatic-to-adult transition rate,
`μL` and `μA` the aquatic and adult death rates, control lowers the aquatic carrying capacity from
`Kmax` to `Kmin`, `rc` is the perceived cost of control, `rd m A_v` the perceived risk of not
controlling and `k` the imitation rate. `vectorField p` is this right-hand side, on states
`x : Fin 3 → ℝ` with `x 0 = L_v`, `x 1 = A_v` and `x 2 = w`. The basic offspring number is
`N = νL r b / ((νL + μL) μA)` (`offspringNumber`) and `α = m νL / μA` (`alpha`).

**Stability.** The source calls an equilibrium locally asymptotically stable when every eigenvalue
of the linearization there has negative real part, and unstable when some eigenvalue has positive
real part (Section 3.1); these are `IsLinearlyStable` and `IsLinearlyUnstable`. At a linearly
stable equilibrium where `K_v(w) ≠ 0`, every solution defined on `[0, ∞)` that starts close enough
to it converges to it exponentially, by Lyapunov's indirect method
(`IsLinearlyStable.exists_decay`).

**The Hopf bifurcation.** By `hopf_oscillations`, for `N ≠ 1` the Routh–Hurwitz quantity
`a₂ a₁ - a₀` of the characteristic polynomial `λ³ + a₂ λ² + a₁ λ + a₀` at the partial-engagement
equilibrium `E05` has the sign of `f(rc / rd)`, `f(x) = x² - B x + C`. For `N > 1`, when `rc / rd`
is a simple root of `f` (which needs `B² > 4 C`), the linearization at `E05` has the simple pure
imaginary pair `±iω`, `ω = √(r b νL (1 - 1/N))`, and the eigenvalue `-a₂ < 0`, and an eigenvalue
curve through `iω` crosses the imaginary axis with nonzero speed as the imitation rate `k`, or the
cost `rc`, varies (`MathlibExt.CubicHopf`). The classical local Hopf theorem, taken as the
hypothesis `HopfBifurcationTheorem 3`, then gives periodic solutions near `E05`, with periods near
`2π / ω`, along which both the adult mosquito population and the control level vary.

## Main result

* `hopf_oscillations`: the boundary equilibria `E01`–`E04` and their stability, existence and
  uniqueness of the partial-engagement equilibrium `E05`, the sign of the Routh–Hurwitz quantity,
  the stability of `E05`, the Hopf conditions in the imitation rate and in the cost of control,
  and, assuming `HopfBifurcationTheorem 3`, the periodic solutions near the Hopf points.

## References

* M. R. Rahman, C. Kottegoda and L. M. Stolerman, *Oscillatory regimes in a game-theoretic model
  for mosquito population dynamics under breeding site control*, Mathematical Biosciences 402
  (2026), 109831; preprint arXiv:2601.05222 (Propositions 1 and 2, Theorems 2–4,
  Eqs. (8)–(9)).
* Y. Dumont and J. Thuilliez, *Human behaviors: a threat to mosquito control?*, Mathematical
  Biosciences 281 (2016) 9–23 (the stage-structured mosquito model).
* C. T. Bauch, *Imitation dynamics predict vaccinating behaviour*, Proc. R. Soc. B 272 (2005)
  1669–1675 (the imitation dynamics).
* E. Hopf (1942) and J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its Applications*,
  Springer (1976) (the Hopf theorem stated as `HopfBifurcationTheorem`).
-/

@[expose] public section

open Filter Polynomial Real Set
open scoped Topology ContDiff

namespace Domains.Biology.Epidemiology.BreedingSiteControlGame

open MathlibExt.Biology.Dynamics.Repressilator (linCharpoly HopfBifurcationTheorem)

/-! ### The model -/

/-- **Parameters of the breeding-site control game.** `r` is the sex ratio (the proportion of
females), `b` the egg-laying rate, `νL` the rate of transition from the aquatic stage to adulthood,
`μL` and `μA` the death rates of aquatic and adult mosquitoes, `Kmax` and `Kmin` the aquatic
carrying capacities without and under full control, `k` the imitation rate, `rc` the perceived
cost of control, `rd` the perceived risk of mosquito-borne infection and `m` the sensitivity of
households to mosquito abundance. -/
structure Params where
  r : ℝ  -- the sex ratio
  b : ℝ  -- the egg-laying rate
  νL : ℝ  -- the transition rate from the aquatic stage to adulthood
  μL : ℝ  -- the death rate of aquatic mosquitoes
  μA : ℝ  -- the death rate of adult mosquitoes
  Kmax : ℝ  -- the aquatic carrying capacity without control
  Kmin : ℝ  -- the aquatic carrying capacity under full control
  k : ℝ  -- the imitation rate
  rc : ℝ  -- the perceived cost of control
  rd : ℝ  -- the perceived risk of mosquito-borne infection
  m : ℝ  -- the sensitivity of households to mosquito abundance

/-- **Admissible parameters of the breeding-site control game.** Every rate, cost and
sensitivity is positive (`r, b, νL, μL, μA, k, rc, rd, m > 0`) and control lowers a positive
carrying capacity: `0 < Kmin < Kmax`. -/
structure Params.Admissible (p : Params) : Prop where
  r_pos : 0 < p.r
  b_pos : 0 < p.b
  νL_pos : 0 < p.νL
  μL_pos : 0 < p.μL
  μA_pos : 0 < p.μA
  Kmin_pos : 0 < p.Kmin
  Kmin_lt_Kmax : p.Kmin < p.Kmax
  k_pos : 0 < p.k
  rc_pos : 0 < p.rc
  rd_pos : 0 < p.rd
  m_pos : 0 < p.m

/-- **Carrying capacity under breeding-site control.** `K_v(w) = Kmax - w (Kmax - Kmin)`, which is
`Kmax` without control (`w = 0`) and `Kmin` under full control (`w = 1`). -/
def carryingCapacity (p : Params) (w : ℝ) : ℝ := p.Kmax - w * (p.Kmax - p.Kmin)

/-- **Vector field of the breeding-site control game.** The right-hand side of
`L_v' = r b A_v (1 - L_v / K_v(w)) - (νL + μL) L_v`, `A_v' = νL L_v - μA A_v`,
`w' = k w (1 - w) (-rc + rd m A_v)`, at the state `x` with `x 0 = L_v`, `x 1 = A_v` and `x 2 = w`.
With the convention that division by `0` gives `0`, the quotient `L_v / K_v(w)` is `0` where
`K_v(w) = 0`. -/
noncomputable def vectorField (p : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.r * p.b * x 1 * (1 - x 0 / carryingCapacity p (x 2)) - (p.νL + p.μL) * x 0,
    p.νL * x 0 - p.μA * x 1,
    p.k * x 2 * (1 - x 2) * (-p.rc + p.rd * p.m * x 1)]

/-- **Basic offspring number of the mosquito population.** `N = νL r b / ((νL + μL) μA)`. -/
noncomputable def offspringNumber (p : Params) : ℝ := p.νL * p.r * p.b / ((p.νL + p.μL) * p.μA)

/-- **Risk factor of the breeding-site control game.** `α = m νL / μA`. -/
noncomputable def alpha (p : Params) : ℝ := p.m * p.νL / p.μA

/-- **States `E03` and `E04` of the breeding-site control game.** For a carrying capacity `K` and
a control level `w`, the state `(K (1 - 1/N), (νL / μA) K (1 - 1/N), w)`. The source's `E03`
(no control) is `mosquitoEquilibrium p p.Kmax 0` and its `E04` (full control) is
`mosquitoEquilibrium p p.Kmin 1`. -/
noncomputable def mosquitoEquilibrium (p : Params) (K w : ℝ) : Fin 3 → ℝ :=
  ![K * (1 - 1 / offspringNumber p), p.νL / p.μA * (K * (1 - 1 / offspringNumber p)), w]

/-- **The partial-engagement state `E05` of the breeding-site control game.** The state
`(μA rc / (rd m νL), rc / (rd m), (Kmax - μA rc / (rd m νL (1 - 1/N))) / (Kmax - Kmin))`. With the
convention that division by `0` gives `0`, the quotient `μA rc / (rd m νL (1 - 1/N))` is `0` when
`N = 1`. -/
noncomputable def interiorEquilibrium (p : Params) : Fin 3 → ℝ :=
  ![p.μA * p.rc / (p.rd * p.m * p.νL), p.rc / (p.rd * p.m),
    (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL * (1 - 1 / offspringNumber p))) /
      (p.Kmax - p.Kmin)]

/-- **Linear coefficient `B` of the stability quadratic of the breeding-site control game.**
`B = α (1 - 1/N) (Kmax + Kmin)`. -/
noncomputable def quadraticB (p : Params) : ℝ :=
  alpha p * (1 - 1 / offspringNumber p) * (p.Kmax + p.Kmin)

/-- **Constant coefficient `C` of the stability quadratic of the breeding-site control game.**
`C = α² (1 - 1/N)² Kmax Kmin + Q α (Kmax - Kmin) (1 - 1/N)`, where
`Q = (μA² + r b νL) / (k μA rd)`. -/
noncomputable def quadraticC (p : Params) : ℝ :=
  alpha p ^ 2 * (1 - 1 / offspringNumber p) ^ 2 * p.Kmax * p.Kmin +
    (p.μA ^ 2 + p.r * p.b * p.νL) / (p.k * p.μA * p.rd) * alpha p * (p.Kmax - p.Kmin) *
      (1 - 1 / offspringNumber p)

/-- **Linear stability of a state of the breeding-site control game.** Every eigenvalue of the
linearization of `vectorField p` at `x`, that is every complex root of the characteristic
polynomial `linCharpoly (vectorField p) x` of the matrix of its derivative, has negative real part.
The source calls an equilibrium with this property locally asymptotically stable (Section 3.1). -/
def IsLinearlyStable (p : Params) (x : Fin 3 → ℝ) : Prop :=
  ∀ z : ℂ, (linCharpoly (vectorField p) x).IsRoot z → z.re < 0

/-- **Linear instability of a state of the breeding-site control game.** Some eigenvalue of the
linearization of `vectorField p` at `x`, a complex root of `linCharpoly (vectorField p) x`, has
positive real part. The source calls an equilibrium with this property unstable (Section 3.1). -/
def IsLinearlyUnstable (p : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ z : ℂ, (linCharpoly (vectorField p) x).IsRoot z ∧ 0 < z.re

/-! ### Elementary facts -/

-- The admissibility hypotheses, unpacked for `positivity` and `linarith`.
lemma Params.Admissible.facts {p : Params} (hp : p.Admissible) :
    0 < p.r ∧ 0 < p.b ∧ 0 < p.νL ∧ 0 < p.μL ∧ 0 < p.μA ∧ 0 < p.Kmin ∧ p.Kmin < p.Kmax ∧
      0 < p.k ∧ 0 < p.rc ∧ 0 < p.rd ∧ 0 < p.m :=
  ⟨hp.r_pos, hp.b_pos, hp.νL_pos, hp.μL_pos, hp.μA_pos, hp.Kmin_pos, hp.Kmin_lt_Kmax, hp.k_pos,
    hp.rc_pos, hp.rd_pos, hp.m_pos⟩

-- `N > 0`.
lemma offspringNumber_pos {p : Params} (hp : p.Admissible) : 0 < offspringNumber p := by
  obtain ⟨hr, hb, hνL, hμL, hμA, -⟩ := hp.facts
  unfold offspringNumber
  positivity

-- `0 < 1 - 1/N` iff `1 < N`.
lemma one_sub_inv_pos_iff {p : Params} (hp : p.Admissible) :
    0 < 1 - 1 / offspringNumber p ↔ 1 < offspringNumber p := by
  have hN := offspringNumber_pos hp
  rw [sub_pos, div_lt_one hN]

lemma alpha_pos {p : Params} (hp : p.Admissible) : 0 < alpha p := by
  obtain ⟨-, -, hνL, -, hμA, -, -, -, -, -, hm⟩ := hp.facts
  unfold alpha
  positivity

/-! ### The linearization -/

/-- **Jacobian matrix of the breeding-site control game.** At the state `x = (L_v, A_v, w)`, the
matrix with rows `(-(r b A_v) / K_v(w) - (νL + μL), r b (1 - L_v / K_v(w)),
-(r b A_v L_v (Kmax - Kmin)) / K_v(w)²)`, `(νL, -μA, 0)` and
`(0, k w (1 - w) rd m, k (1 - 2 w) (-rc + rd m A_v))`. Where `K_v(w) ≠ 0` it is the matrix of the
derivative of `vectorField p` at `x` (`hasFDerivAt_vectorField`). -/
noncomputable def jacobian (p : Params) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p.r * p.b * x 1) / carryingCapacity p (x 2) - (p.νL + p.μL),
      p.r * p.b * (1 - x 0 / carryingCapacity p (x 2)),
      -(p.r * p.b * x 1 * x 0 * (p.Kmax - p.Kmin)) / carryingCapacity p (x 2) ^ 2;
    p.νL, -p.μA, 0;
    0, p.k * x 2 * (1 - x 2) * (p.rd * p.m), p.k * (1 - 2 * x 2) * (-p.rc + p.rd * p.m * x 1)]

-- The derivative of `vectorField p` at a state where `K_v(x 2) ≠ 0`.
theorem hasFDerivAt_vectorField (p : Params) {x : Fin 3 → ℝ}
    (hK : carryingCapacity p (x 2) ≠ 0) :
    HasFDerivAt (vectorField p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p x)))
      x := by
  have hπ : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hKd : HasDerivAt (carryingCapacity p) (-(p.Kmax - p.Kmin)) (x 2) :=
    (hasDerivAt_mul_const (p.Kmax - p.Kmin)).const_sub p.Kmax
  have hKi := (hKd.inv hK).comp_hasFDerivAt x (hπ 2)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := (((hπ 1).const_mul (p.r * p.b)).fun_mul
      (((hπ 0).fun_mul hKi).const_sub 1)).fun_sub ((hπ 0).const_mul (p.νL + p.μL))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField, div_eq_mul_inv]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      field_simp
      ring
  · have h := ((hπ 0).const_mul p.νL).fun_sub ((hπ 1).const_mul p.μA)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have h := ((((hπ 2).const_mul p.k).fun_mul ((hπ 2).const_sub 1)).fun_mul
      (((hπ 1).const_mul (p.rd * p.m)).const_add (-p.rc)))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

lemma linCharpoly_vectorField (p : Params) {x : Fin 3 → ℝ} (hK : carryingCapacity p (x 2) ≠ 0) :
    linCharpoly (vectorField p) x = (jacobian p x).charpoly.map Complex.ofRealHom := by
  rw [linCharpoly, (hasFDerivAt_vectorField p hK).fderiv, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin']

-- The characteristic polynomial of a `3 × 3` matrix with zero entries `(1, 2)` and `(2, 0)`.
private lemma charpoly_of_shape (M : Matrix (Fin 3) (Fin 3) ℝ) (h12 : M 1 2 = 0) (h20 : M 2 0 = 0) :
    M.charpoly = (X - C (M 2 2)) * ((X - C (M 0 0)) * (X - C (M 1 1)) - C (M 0 1) * C (M 1 0)) -
      C (M 0 2) * C (M 1 0) * C (M 2 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [h12, h20]
  ring

-- The eigenvalues of the linearization at a state where `K_v(x 2) ≠ 0`.
lemma isRoot_linCharpoly_iff (p : Params) {x : Fin 3 → ℝ} (hK : carryingCapacity p (x 2) ≠ 0)
    (z : ℂ) :
    (linCharpoly (vectorField p) x).IsRoot z ↔
      (z - (jacobian p x 2 2 : ℂ)) * ((z - (jacobian p x 0 0 : ℂ)) * (z - (jacobian p x 1 1 : ℂ)) -
        (jacobian p x 0 1 : ℂ) * (jacobian p x 1 0 : ℂ)) -
        (jacobian p x 0 2 : ℂ) * (jacobian p x 1 0 : ℂ) * (jacobian p x 2 1 : ℂ) = 0 := by
  rw [linCharpoly_vectorField p hK, charpoly_of_shape _ (by simp [jacobian]) (by simp [jacobian])]
  simp [IsRoot]


-- The equilibrium equations, component by component.
lemma vectorField_eq_zero_iff (p : Params) (x : Fin 3 → ℝ) :
    vectorField p x = 0 ↔
      p.r * p.b * x 1 * (1 - x 0 / carryingCapacity p (x 2)) - (p.νL + p.μL) * x 0 = 0 ∧
      p.νL * x 0 - p.μA * x 1 = 0 ∧ p.k * x 2 * (1 - x 2) * (-p.rc + p.rd * p.m * x 1) = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    exacts [h0, h1, h2]

-- `b = N (νL + μL) μA / (νL r)`: eliminating `b` leaves identities in `N` and free parameters.
lemma b_eq {p : Params} (hp : p.Admissible) :
    p.b = offspringNumber p * (p.νL + p.μL) * p.μA / (p.νL * p.r) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, -⟩ := hp.facts
  unfold offspringNumber
  field_simp

/-! ### Equilibria -/

-- On `w ≤ 1` the carrying capacity is at least `Kmin > 0`.
lemma carryingCapacity_pos {p : Params} (hp : p.Admissible) {w : ℝ} (hw : w ≤ 1) :
    0 < carryingCapacity p w := by
  obtain ⟨-, -, -, -, -, hKmin, hKlt, -⟩ := hp.facts
  unfold carryingCapacity
  nlinarith

lemma vectorField_E01 (p : Params) : vectorField p ![0, 0, 0] = 0 := by
  rw [vectorField_eq_zero_iff]
  simp

lemma vectorField_E02 (p : Params) : vectorField p ![0, 0, 1] = 0 := by
  rw [vectorField_eq_zero_iff]
  simp

-- `E03` and `E04` are equilibria.
lemma vectorField_mosquitoEquilibrium {p : Params} (hp : p.Admissible) {K w : ℝ}
    (hK : carryingCapacity p w = K) (hK0 : K ≠ 0) (hw : w * (1 - w) = 0) :
    vectorField p (mosquitoEquilibrium p K w) = 0 := by
  obtain ⟨hr, hb, hνL, hμL, hμA, -⟩ := hp.facts
  have hN := (offspringNumber_pos hp).ne'
  rw [vectorField_eq_zero_iff]
  simp only [mosquitoEquilibrium, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hK]
  refine ⟨?_, ?_, ?_⟩
  · rw [b_eq hp]
    field_simp
    ring
  · field_simp
    ring
  · linear_combination (p.k * (-p.rc + p.rd * p.m *
      (p.νL / p.μA * (K * (1 - 1 / offspringNumber p)))) * hw)

-- The mosquito components of `E03` and `E04` are positive iff `N > 1`.
lemma mosquitoEquilibrium_pos_iff {p : Params} (hp : p.Admissible) {K w : ℝ} (hK : 0 < K) :
    (0 < mosquitoEquilibrium p K w 0 ∧ 0 < mosquitoEquilibrium p K w 1) ↔
      1 < offspringNumber p := by
  obtain ⟨-, -, hνL, -, hμA, -⟩ := hp.facts
  simp only [mosquitoEquilibrium, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← one_sub_inv_pos_iff hp]
  constructor
  · rintro ⟨h0, -⟩
    exact pos_of_mul_pos_right h0 hK.le
  · intro h
    exact ⟨by positivity, by positivity⟩

-- `K_v(w⋆) = L⋆ / (1 - 1/N)` at the partial-engagement equilibrium.
lemma carryingCapacity_interiorEquilibrium {p : Params} (hp : p.Admissible) :
    carryingCapacity p (interiorEquilibrium p 2) =
      p.μA * p.rc / (p.rd * p.m * p.νL * (1 - 1 / offspringNumber p)) := by
  obtain ⟨-, -, -, -, -, -, hKlt, -⟩ := hp.facts
  have hK : p.Kmax - p.Kmin ≠ 0 := by linarith
  simp only [carryingCapacity, interiorEquilibrium, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  field_simp
  ring

-- `E05` is an equilibrium when `N > 1`.
lemma vectorField_interiorEquilibrium {p : Params} (hp : p.Admissible)
    (hN : 1 < offspringNumber p) : vectorField p (interiorEquilibrium p) = 0 := by
  obtain ⟨hr, hb, hνL, hμL, hμA, -, -, -, hrc, hrd, hm⟩ := hp.facts
  have hs := (one_sub_inv_pos_iff hp).2 hN
  have hN0 := (offspringNumber_pos hp).ne'
  rw [vectorField_eq_zero_iff, carryingCapacity_interiorEquilibrium hp]
  simp only [interiorEquilibrium, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · have hs' : 1 - 1 / offspringNumber p ≠ 0 := hs.ne'
    rw [b_eq hp]
    field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

-- Every equilibrium with `0 < w < 1` is `E05`.
lemma eq_interiorEquilibrium {p : Params} (hp : p.Admissible) {y : Fin 3 → ℝ}
    (hy : vectorField p y = 0) (hw0 : 0 < y 2) (hw1 : y 2 < 1) :
    y = interiorEquilibrium p := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hp.facts
  obtain ⟨h0, h1, h2⟩ := (vectorField_eq_zero_iff p y).1 hy
  have hK := carryingCapacity_pos hp hw1.le
  have hA : y 1 = p.rc / (p.rd * p.m) := by
    have hne : p.k * y 2 * (1 - y 2) ≠ 0 := by
      have : 0 < 1 - y 2 := by linarith
      positivity
    have := (mul_eq_zero.1 h2).resolve_left hne
    field_simp
    linarith
  have hL : y 0 = p.μA * p.rc / (p.rd * p.m * p.νL) := by
    rw [hA] at h1
    field_simp at h1 ⊢
    linarith
  have hLpos : 0 < y 0 := by rw [hL]; positivity
  have hApos : 0 < y 1 := by rw [hA]; positivity
  -- `1 - L / K = 1 / N`
  have hN0 := (offspringNumber_pos hp).ne'
  have hratio : y 0 / carryingCapacity p (y 2) = 1 - 1 / offspringNumber p := by
    have hb_eq := b_eq hp
    have e1 : p.r * p.b * y 1 * (1 - y 0 / carryingCapacity p (y 2)) = (p.νL + p.μL) * y 0 := by
      linarith
    rw [hb_eq, hL, hA] at e1
    rw [hL]
    field_simp at e1 ⊢
    linear_combination (-1 : ℝ) * e1
  have hs : 1 - 1 / offspringNumber p ≠ 0 := by
    rw [← hratio]
    positivity
  have hK' : carryingCapacity p (y 2) = y 0 / (1 - 1 / offspringNumber p) := by
    rw [← hratio]
    field_simp
  funext i
  fin_cases i
  · exact hL
  · exact hA
  · change y 2 = (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL * (1 - 1 / offspringNumber p))) /
      (p.Kmax - p.Kmin)
    have hKd : p.Kmax - p.Kmin ≠ 0 := by linarith
    rw [eq_div_iff hKd]
    have e : p.μA * p.rc / (p.rd * p.m * p.νL * (1 - 1 / offspringNumber p)) =
        y 0 / (1 - 1 / offspringNumber p) := by
      rw [hL]
      field_simp
    rw [e, ← hK']
    simp only [carryingCapacity]
    ring


/-! ### Linear stability of the boundary equilibria -/

-- Both roots of a monic real quadratic with positive coefficients have negative real part.
private lemma re_neg_of_quadratic {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {z : ℂ}
    (hz : z ^ 2 + (β : ℂ) * z + (γ : ℂ) = 0) : z.re < 0 := by
  have h := (Polynomial.isHurwitz_monicQuadratic_iff β γ).2 ⟨hβ, hγ⟩
  exact h z (by simpa using hz)

-- A monic real quadratic with negative constant term has a positive real root.
private lemma exists_pos_root_of_quadratic (β : ℝ) {γ : ℝ} (hγ : γ < 0) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 + β * t + γ = 0 := by
  have hD : 0 ≤ β ^ 2 - 4 * γ := by nlinarith [sq_nonneg β]
  refine ⟨(-β + √(β ^ 2 - 4 * γ)) / 2, ?_, ?_⟩
  · have h2 : |β| < √(β ^ 2 - 4 * γ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [le_abs_self β]
  · have h : √(β ^ 2 - 4 * γ) ^ 2 = β ^ 2 - 4 * γ := Real.sq_sqrt hD
    linear_combination h / 4

-- At a state with `w (1 - w) = 0` the eigenvalues are `J₂₂` and the roots of the mosquito block.
lemma isRoot_linCharpoly_iff_of_boundary (p : Params) {x : Fin 3 → ℝ}
    (hK : carryingCapacity p (x 2) ≠ 0) (hw : x 2 * (1 - x 2) = 0) (z : ℂ) :
    (linCharpoly (vectorField p) x).IsRoot z ↔
      z = (jacobian p x 2 2 : ℂ) ∨
        z ^ 2 + ((-(jacobian p x 0 0 + jacobian p x 1 1) : ℝ) : ℂ) * z +
          ((jacobian p x 0 0 * jacobian p x 1 1 - jacobian p x 0 1 * jacobian p x 1 0 : ℝ) : ℂ) =
          0 := by
  have h21 : jacobian p x 2 1 = 0 := by
    change p.k * x 2 * (1 - x 2) * (p.rd * p.m) = 0
    linear_combination (p.k * (p.rd * p.m)) * hw
  rw [isRoot_linCharpoly_iff p hK, h21]
  push_cast
  constructor
  · intro h
    have h' : (z - (jacobian p x 2 2 : ℂ)) * (z ^ 2 + -((jacobian p x 0 0 : ℂ) +
        (jacobian p x 1 1 : ℂ)) * z + ((jacobian p x 0 0 : ℂ) * (jacobian p x 1 1 : ℂ) -
        (jacobian p x 0 1 : ℂ) * (jacobian p x 1 0 : ℂ))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr h1
  · rintro (h1 | h1)
    · rw [h1]
      ring
    · linear_combination (z - (jacobian p x 2 2 : ℂ)) * h1

lemma isLinearlyStable_of_boundary (p : Params) {x : Fin 3 → ℝ}
    (hK : carryingCapacity p (x 2) ≠ 0) (hw : x 2 * (1 - x 2) = 0) (h22 : jacobian p x 2 2 < 0)
    (hβ : 0 < -(jacobian p x 0 0 + jacobian p x 1 1))
    (hγ : 0 < jacobian p x 0 0 * jacobian p x 1 1 - jacobian p x 0 1 * jacobian p x 1 0) :
    IsLinearlyStable p x := by
  intro z hz
  rcases (isRoot_linCharpoly_iff_of_boundary p hK hw z).1 hz with h | h
  · rw [h, Complex.ofReal_re]
    exact h22
  · exact re_neg_of_quadratic hβ hγ h

lemma isLinearlyUnstable_of_boundary_of_pos (p : Params) {x : Fin 3 → ℝ}
    (hK : carryingCapacity p (x 2) ≠ 0) (hw : x 2 * (1 - x 2) = 0) (h22 : 0 < jacobian p x 2 2) :
    IsLinearlyUnstable p x :=
  ⟨_, (isRoot_linCharpoly_iff_of_boundary p hK hw _).2 (Or.inl rfl), by
    rw [Complex.ofReal_re]; exact h22⟩

lemma isLinearlyUnstable_of_boundary_of_neg (p : Params) {x : Fin 3 → ℝ}
    (hK : carryingCapacity p (x 2) ≠ 0) (hw : x 2 * (1 - x 2) = 0)
    (hγ : jacobian p x 0 0 * jacobian p x 1 1 - jacobian p x 0 1 * jacobian p x 1 0 < 0) :
    IsLinearlyUnstable p x := by
  obtain ⟨t, ht, hroot⟩ := exists_pos_root_of_quadratic (-(jacobian p x 0 0 + jacobian p x 1 1)) hγ
  refine ⟨(t : ℂ), (isRoot_linCharpoly_iff_of_boundary p hK hw _).2 (Or.inr ?_), by
    rw [Complex.ofReal_re]; exact ht⟩
  exact_mod_cast hroot

lemma offspringNumber_lt_one_iff {p : Params} (hp : p.Admissible) :
    offspringNumber p < 1 ↔ p.νL * p.r * p.b < (p.νL + p.μL) * p.μA := by
  obtain ⟨-, -, hνL, hμL, hμA, -⟩ := hp.facts
  rw [offspringNumber, div_lt_one (by positivity)]

lemma one_lt_offspringNumber_iff {p : Params} (hp : p.Admissible) :
    1 < offspringNumber p ↔ (p.νL + p.μL) * p.μA < p.νL * p.r * p.b := by
  obtain ⟨-, -, hνL, hμL, hμA, -⟩ := hp.facts
  rw [offspringNumber, one_lt_div (by positivity)]

-- The mosquito block at the mosquito-free states `(0, 0, w)`.
lemma jacobian_mosquitoFree (p : Params) (w : ℝ) :
    jacobian p ![0, 0, w] 0 0 = -(p.νL + p.μL) ∧ jacobian p ![0, 0, w] 0 1 = p.r * p.b ∧
      jacobian p ![0, 0, w] 1 0 = p.νL ∧ jacobian p ![0, 0, w] 1 1 = -p.μA ∧
      jacobian p ![0, 0, w] 2 2 = p.k * (1 - 2 * w) * (-p.rc) := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩ <;> simp [jacobian]

-- `E01` is linearly stable for `N < 1`.
lemma isLinearlyStable_E01 {p : Params} (hp : p.Admissible) (hN : offspringNumber p < 1) :
    IsLinearlyStable p ![0, 0, 0] := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, -⟩ := hp.facts
  obtain ⟨h00, h01, h10, h11, h22⟩ := jacobian_mosquitoFree p 0
  have hK : carryingCapacity p ((![0, 0, 0] : Fin 3 → ℝ) 2) ≠ 0 :=
    (carryingCapacity_pos hp (by simp)).ne'
  have hlt := (offspringNumber_lt_one_iff hp).1 hN
  refine isLinearlyStable_of_boundary p hK (by simp) ?_ ?_ ?_
  · rw [h22]; nlinarith
  · rw [h00, h11]; linarith
  · rw [h00, h01, h10, h11]; nlinarith

-- `E01` is linearly unstable for `N > 1`.
lemma isLinearlyUnstable_E01 {p : Params} (hp : p.Admissible) (hN : 1 < offspringNumber p) :
    IsLinearlyUnstable p ![0, 0, 0] := by
  obtain ⟨h00, h01, h10, h11, -⟩ := jacobian_mosquitoFree p 0
  have hK : carryingCapacity p ((![0, 0, 0] : Fin 3 → ℝ) 2) ≠ 0 :=
    (carryingCapacity_pos hp (by simp)).ne'
  have hgt := (one_lt_offspringNumber_iff hp).1 hN
  refine isLinearlyUnstable_of_boundary_of_neg p hK (by simp) ?_
  rw [h00, h01, h10, h11]
  nlinarith

-- `E02` is always linearly unstable.
lemma isLinearlyUnstable_E02 {p : Params} (hp : p.Admissible) :
    IsLinearlyUnstable p ![0, 0, 1] := by
  obtain ⟨-, -, -, -, -, -, -, hk, hrc, -⟩ := hp.facts
  obtain ⟨-, -, -, -, h22⟩ := jacobian_mosquitoFree p 1
  have hK : carryingCapacity p ((![0, 0, 1] : Fin 3 → ℝ) 2) ≠ 0 :=
    (carryingCapacity_pos hp (by simp)).ne'
  refine isLinearlyUnstable_of_boundary_of_pos p hK (by simp) ?_
  rw [h22]
  nlinarith

-- The mosquito block at `E03` and `E04` (`K = K_v(w) ≠ 0`).
lemma jacobian_mosquitoEquilibrium {p : Params} (hp : p.Admissible) {K w : ℝ}
    (hK : carryingCapacity p w = K) (hK0 : K ≠ 0) :
    jacobian p (mosquitoEquilibrium p K w) 2 2 =
        p.k * (1 - 2 * w) * (-p.rc + p.rd * (alpha p * K * (1 - 1 / offspringNumber p))) ∧
      -(jacobian p (mosquitoEquilibrium p K w) 0 0 + jacobian p (mosquitoEquilibrium p K w) 1 1) =
        p.r * p.b * p.νL * (1 - 1 / offspringNumber p) / p.μA + (p.νL + p.μL + p.μA) ∧
      jacobian p (mosquitoEquilibrium p K w) 0 0 * jacobian p (mosquitoEquilibrium p K w) 1 1 -
          jacobian p (mosquitoEquilibrium p K w) 0 1 * jacobian p (mosquitoEquilibrium p K w) 1 0 =
        p.r * p.b * p.νL * (1 - 1 / offspringNumber p) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, -⟩ := hp.facts
  have hN := (offspringNumber_pos hp).ne'
  have e0 : (mosquitoEquilibrium p K w) 0 = K * (1 - 1 / offspringNumber p) := rfl
  have e1 : (mosquitoEquilibrium p K w) 1 = p.νL / p.μA * (K * (1 - 1 / offspringNumber p)) := rfl
  have e2 : (mosquitoEquilibrium p K w) 2 = w := rfl
  refine ⟨?_, ?_, ?_⟩
  · change p.k * (1 - 2 * (mosquitoEquilibrium p K w) 2) *
      (-p.rc + p.rd * p.m * (mosquitoEquilibrium p K w) 1) = _
    rw [e1, e2, alpha]
    field_simp
  · change -((-(p.r * p.b * (mosquitoEquilibrium p K w) 1) /
      carryingCapacity p ((mosquitoEquilibrium p K w) 2) - (p.νL + p.μL)) + -p.μA) = _
    rw [e1, e2, hK]
    field_simp
    ring
  · change (-(p.r * p.b * (mosquitoEquilibrium p K w) 1) /
      carryingCapacity p ((mosquitoEquilibrium p K w) 2) - (p.νL + p.μL)) * -p.μA -
      p.r * p.b * (1 - (mosquitoEquilibrium p K w) 0 /
        carryingCapacity p ((mosquitoEquilibrium p K w) 2)) * p.νL = _
    rw [e0, e1, e2, hK, b_eq hp]
    field_simp
    ring

lemma mosquitoEquilibrium_block_pos {p : Params} (hp : p.Admissible)
    (hN : 1 < offspringNumber p) :
    0 < p.r * p.b * p.νL * (1 - 1 / offspringNumber p) / p.μA + (p.νL + p.μL + p.μA) ∧
      0 < p.r * p.b * p.νL * (1 - 1 / offspringNumber p) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, -⟩ := hp.facts
  have hs := (one_sub_inv_pos_iff hp).2 hN
  exact ⟨by positivity, by positivity⟩

-- `E03` (`K = Kmax`, `w = 0`) and `E04` (`K = Kmin`, `w = 1`): the sign of `J₂₂` decides.
lemma isLinearlyStable_E03 {p : Params} (hp : p.Admissible) (hN : 1 < offspringNumber p)
    (hx : alpha p * p.Kmax * (1 - 1 / offspringNumber p) < p.rc / p.rd) :
    IsLinearlyStable p (mosquitoEquilibrium p p.Kmax 0) := by
  obtain ⟨-, -, -, -, -, hKmin, hKlt, hk, -, hrd, -⟩ := hp.facts
  have hK : carryingCapacity p 0 = p.Kmax := by simp [carryingCapacity]
  obtain ⟨h22, hβ, hγ⟩ := jacobian_mosquitoEquilibrium hp hK (by linarith)
  obtain ⟨hβ', hγ'⟩ := mosquitoEquilibrium_block_pos hp hN
  refine isLinearlyStable_of_boundary p (by change carryingCapacity p 0 ≠ 0; rw [hK]; linarith)
    (by change (0 : ℝ) * (1 - 0) = 0; ring) ?_ (hβ ▸ hβ') (hγ ▸ hγ')
  rw [h22]
  rw [lt_div_iff₀ hrd] at hx
  nlinarith

lemma isLinearlyUnstable_E03 {p : Params} (hp : p.Admissible)
    (hx : p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p)) :
    IsLinearlyUnstable p (mosquitoEquilibrium p p.Kmax 0) := by
  obtain ⟨-, -, -, -, -, hKmin, hKlt, hk, -, hrd, -⟩ := hp.facts
  have hK : carryingCapacity p 0 = p.Kmax := by simp [carryingCapacity]
  obtain ⟨h22, -, -⟩ := jacobian_mosquitoEquilibrium hp hK (by linarith)
  refine isLinearlyUnstable_of_boundary_of_pos p
    (by change carryingCapacity p 0 ≠ 0; rw [hK]; linarith)
    (by change (0 : ℝ) * (1 - 0) = 0; ring) ?_
  rw [h22]
  rw [div_lt_iff₀ hrd] at hx
  nlinarith

lemma isLinearlyStable_E04 {p : Params} (hp : p.Admissible) (hN : 1 < offspringNumber p)
    (hx : p.rc / p.rd < alpha p * p.Kmin * (1 - 1 / offspringNumber p)) :
    IsLinearlyStable p (mosquitoEquilibrium p p.Kmin 1) := by
  obtain ⟨-, -, -, -, -, hKmin, hKlt, hk, -, hrd, -⟩ := hp.facts
  have hK : carryingCapacity p 1 = p.Kmin := by simp [carryingCapacity]
  obtain ⟨h22, hβ, hγ⟩ := jacobian_mosquitoEquilibrium hp hK hKmin.ne'
  obtain ⟨hβ', hγ'⟩ := mosquitoEquilibrium_block_pos hp hN
  refine isLinearlyStable_of_boundary p (by change carryingCapacity p 1 ≠ 0; rw [hK]; linarith)
    (by change (1 : ℝ) * (1 - 1) = 0; ring) ?_ (hβ ▸ hβ') (hγ ▸ hγ')
  rw [h22]
  rw [div_lt_iff₀ hrd] at hx
  nlinarith

lemma isLinearlyUnstable_E04 {p : Params} (hp : p.Admissible)
    (hx : alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd) :
    IsLinearlyUnstable p (mosquitoEquilibrium p p.Kmin 1) := by
  obtain ⟨-, -, -, -, -, hKmin, hKlt, hk, -, hrd, -⟩ := hp.facts
  have hK : carryingCapacity p 1 = p.Kmin := by simp [carryingCapacity]
  obtain ⟨h22, -, -⟩ := jacobian_mosquitoEquilibrium hp hK hKmin.ne'
  refine isLinearlyUnstable_of_boundary_of_pos p
    (by change carryingCapacity p 1 ≠ 0; rw [hK]; linarith)
    (by change (1 : ℝ) * (1 - 1) = 0; ring) ?_
  rw [h22]
  rw [lt_div_iff₀ hrd] at hx
  nlinarith


/-! ### The partial-engagement equilibrium -/

-- The coefficients of the characteristic polynomial `λ³ + a₂ λ² + a₁ λ + a₀` at `E05`, with the
-- source's `P = k r b rd μA / (m (Kmax - Kmin))`.
private noncomputable def charA2 (p : Params) : ℝ :=
  p.r * p.b * p.νL * (1 - 1 / offspringNumber p) / p.μA + (p.νL + p.μL + p.μA)

private noncomputable def charA1 (p : Params) : ℝ := p.r * p.b * p.νL * (1 - 1 / offspringNumber p)

private noncomputable def charP (p : Params) : ℝ :=
  p.k * p.r * p.b * p.rd * p.μA / (p.m * (p.Kmax - p.Kmin))

private noncomputable def charA0 (p : Params) : ℝ :=
  charP p * ((alpha p * (1 - 1 / offspringNumber p) * p.Kmax - p.rc / p.rd) *
    (-(alpha p * (1 - 1 / offspringNumber p) * p.Kmin) + p.rc / p.rd))

private lemma charP_pos {p : Params} (hp : p.Admissible) : 0 < charP p := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hp.facts
  have : 0 < p.Kmax - p.Kmin := by linarith
  unfold charP
  positivity

-- `1 - 1/N ≠ 0` for `N ≠ 1`.
lemma one_sub_inv_ne_zero {p : Params} (hp : p.Admissible) (hN : offspringNumber p ≠ 1) :
    1 - 1 / offspringNumber p ≠ 0 := by
  have hN0 := (offspringNumber_pos hp).ne'
  intro h
  apply hN
  field_simp at h
  linarith

-- `K_v(w⋆) ≠ 0` for `N ≠ 1`.
lemma carryingCapacity_interiorEquilibrium_ne_zero {p : Params} (hp : p.Admissible)
    (hN : offspringNumber p ≠ 1) : carryingCapacity p (interiorEquilibrium p 2) ≠ 0 := by
  obtain ⟨-, -, hνL, -, hμA, -, -, -, hrc, hrd, hm⟩ := hp.facts
  rw [carryingCapacity_interiorEquilibrium hp]
  exact div_ne_zero (by positivity) (mul_ne_zero (by positivity) (one_sub_inv_ne_zero hp hN))

-- The characteristic polynomial of the Jacobian at `E05`, for `N ≠ 1`.
private lemma charpoly_interior {p : Params} (hp : p.Admissible) (hN : offspringNumber p ≠ 1) :
    (jacobian p (interiorEquilibrium p)).charpoly =
      X ^ 3 + C (charA2 p) * X ^ 2 + C (charA1 p) * X + C (charA0 p) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hp.facts
  have hs' : 1 - 1 / offspringNumber p ≠ 0 := one_sub_inv_ne_zero hp hN
  have hN0 := (offspringNumber_pos hp).ne'
  have hKd : p.Kmax - p.Kmin ≠ 0 := by linarith
  have hK := carryingCapacity_interiorEquilibrium hp
  set E := interiorEquilibrium p with hE
  have e0 : E 0 = p.μA * p.rc / (p.rd * p.m * p.νL) := rfl
  have e1 : E 1 = p.rc / (p.rd * p.m) := rfl
  have e2 : E 2 = (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL * (1 - 1 / offspringNumber p))) /
      (p.Kmax - p.Kmin) := rfl
  have j22 : jacobian p E 2 2 = 0 := by
    change p.k * (1 - 2 * E 2) * (-p.rc + p.rd * p.m * E 1) = 0
    rw [e1]
    field_simp
    ring
  have j2 : -(jacobian p E 0 0 + jacobian p E 1 1) = charA2 p := by
    change -((-(p.r * p.b * E 1) / carryingCapacity p (E 2) - (p.νL + p.μL)) + -p.μA) = _
    rw [hK, e1, charA2]
    field_simp
    ring
  have j1 : jacobian p E 0 0 * jacobian p E 1 1 - jacobian p E 0 1 * jacobian p E 1 0 =
      charA1 p := by
    change (-(p.r * p.b * E 1) / carryingCapacity p (E 2) - (p.νL + p.μL)) * -p.μA -
      p.r * p.b * (1 - E 0 / carryingCapacity p (E 2)) * p.νL = _
    rw [hK, e0, e1, charA1, b_eq hp]
    field_simp
    ring
  have j0 : -(jacobian p E 0 2 * jacobian p E 1 0 * jacobian p E 2 1) = charA0 p := by
    change -(-(p.r * p.b * E 1 * E 0 * (p.Kmax - p.Kmin)) / carryingCapacity p (E 2) ^ 2 * p.νL *
      (p.k * E 2 * (1 - E 2) * (p.rd * p.m))) = _
    rw [hK, e0, e1, e2, charA0, charP, alpha]
    field_simp
    ring
  rw [charpoly_of_shape _ rfl rfl, j22, ← j2, ← j1, ← j0]
  simp only [map_neg, map_add, map_sub, map_mul, C_0]
  ring

private lemma linCharpoly_interior {p : Params} (hp : p.Admissible) (hN : offspringNumber p ≠ 1) :
    linCharpoly (vectorField p) (interiorEquilibrium p) =
      X ^ 3 + C (charA2 p : ℂ) * X ^ 2 + C (charA1 p : ℂ) * X + C (charA0 p : ℂ) := by
  rw [linCharpoly_vectorField p (carryingCapacity_interiorEquilibrium_ne_zero hp hN),
    charpoly_interior hp hN]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

private lemma isRoot_interior_iff {p : Params} (hp : p.Admissible) (hN : offspringNumber p ≠ 1)
    (z : ℂ) : (linCharpoly (vectorField p) (interiorEquilibrium p)).IsRoot z ↔
      z ^ 3 + (charA2 p : ℂ) * z ^ 2 + (charA1 p : ℂ) * z + (charA0 p : ℂ) = 0 := by
  rw [linCharpoly_interior hp hN]
  simp [IsRoot]

-- `a₂ a₁ - a₀ = P f(r_c / r_d)`. The source displays `a₂ a₁ - a₀ = f(r_c / r_d)`, without the
-- positive factor `P`; only the sign is used.
private lemma charA_identity {p : Params} (hp : p.Admissible) :
    charA2 p * charA1 p - charA0 p =
      charP p * ((p.rc / p.rd) ^ 2 - quadraticB p * (p.rc / p.rd) + quadraticC p) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hp.facts
  have hN0 := (offspringNumber_pos hp).ne'
  have hKd : p.Kmax - p.Kmin ≠ 0 := by linarith
  rw [charA2, charA1, charA0, charP, quadraticB, quadraticC, alpha, b_eq hp]
  field_simp
  ring

-- `r_c / r_d = α L⋆`.
lemma rc_div_rd_eq {p : Params} (hp : p.Admissible) :
    p.rc / p.rd = alpha p * interiorEquilibrium p 0 := by
  obtain ⟨-, -, hνL, -, hμA, -, -, -, -, hrd, hm⟩ := hp.facts
  change p.rc / p.rd = alpha p * (p.μA * p.rc / (p.rd * p.m * p.νL))
  rw [alpha]
  field_simp

-- `w⋆ ∈ [0, 1]` iff `N > 1` and `α Kmin (1 - 1/N) ≤ r_c / r_d ≤ α Kmax (1 - 1/N)`.
lemma interiorEquilibrium_mem_Icc_iff {p : Params} (hp : p.Admissible) :
    (0 ≤ interiorEquilibrium p 2 ∧ interiorEquilibrium p 2 ≤ 1) ↔
      1 < offspringNumber p ∧ alpha p * p.Kmin * (1 - 1 / offspringNumber p) ≤ p.rc / p.rd ∧
        p.rc / p.rd ≤ alpha p * p.Kmax * (1 - 1 / offspringNumber p) := by
  obtain ⟨-, -, hνL, -, hμA, hKmin, hKlt, -, hrc, hrd, hm⟩ := hp.facts
  have hKd : 0 < p.Kmax - p.Kmin := by linarith
  have hα := alpha_pos hp
  rw [rc_div_rd_eq hp, ← one_sub_inv_pos_iff hp]
  set s := 1 - 1 / offspringNumber p
  set L := interiorEquilibrium p 0 with hLdef
  have hL : 0 < L := by
    change 0 < p.μA * p.rc / (p.rd * p.m * p.νL)
    positivity
  have e2 : interiorEquilibrium p 2 = (p.Kmax - L / s) / (p.Kmax - p.Kmin) := by
    change (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL * s)) / (p.Kmax - p.Kmin) = _
    rw [hLdef]
    change _ = (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL) / s) / (p.Kmax - p.Kmin)
    rw [div_div]
  rw [e2, div_nonneg_iff, div_le_one hKd]
  constructor
  · rintro ⟨h0, h1⟩
    have h1' : p.Kmin ≤ L / s := by linarith
    have hs : 0 < s := by
      by_contra! hs
      have : L / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos hL.le hs
      linarith
    have h0' : L / s ≤ p.Kmax := by
      rcases h0 with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · linarith
    rw [le_div_iff₀ hs] at h1'
    rw [div_le_iff₀ hs] at h0'
    refine ⟨hs, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hs, h1, h2⟩
    have h1' : p.Kmin * s ≤ L := by nlinarith
    have h2' : L ≤ p.Kmax * s := by nlinarith
    refine ⟨Or.inl ⟨?_, hKd.le⟩, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hs]
      exact h2'
    · have : p.Kmin ≤ L / s := by rw [le_div_iff₀ hs]; exact h1'
      linarith

-- `w⋆ ∈ (0, 1)` iff `N > 1` and `α Kmin (1 - 1/N) < r_c / r_d < α Kmax (1 - 1/N)`.
lemma interiorEquilibrium_mem_Ioo_iff {p : Params} (hp : p.Admissible) :
    (0 < interiorEquilibrium p 2 ∧ interiorEquilibrium p 2 < 1) ↔
      1 < offspringNumber p ∧ alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd ∧
        p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p) := by
  obtain ⟨-, -, hνL, -, hμA, hKmin, hKlt, -, hrc, hrd, hm⟩ := hp.facts
  have hKd : 0 < p.Kmax - p.Kmin := by linarith
  have hα := alpha_pos hp
  rw [rc_div_rd_eq hp, ← one_sub_inv_pos_iff hp]
  set s := 1 - 1 / offspringNumber p
  set L := interiorEquilibrium p 0 with hLdef
  have hL : 0 < L := by
    change 0 < p.μA * p.rc / (p.rd * p.m * p.νL)
    positivity
  have e2 : interiorEquilibrium p 2 = (p.Kmax - L / s) / (p.Kmax - p.Kmin) := by
    change (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL * s)) / (p.Kmax - p.Kmin) = _
    rw [hLdef]
    change _ = (p.Kmax - p.μA * p.rc / (p.rd * p.m * p.νL) / s) / (p.Kmax - p.Kmin)
    rw [div_div]
  rw [e2, div_pos_iff, div_lt_one hKd]
  constructor
  · rintro ⟨h0, h1⟩
    have h1' : p.Kmin < L / s := by linarith
    have hs : 0 < s := by
      by_contra! hs
      have : L / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos hL.le hs
      linarith
    have h0' : L / s < p.Kmax := by
      rcases h0 with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · linarith
    rw [lt_div_iff₀ hs] at h1'
    rw [div_lt_iff₀ hs] at h0'
    refine ⟨hs, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hs, h1, h2⟩
    have h1' : p.Kmin * s < L := by nlinarith
    have h2' : L < p.Kmax * s := by nlinarith
    refine ⟨Or.inl ⟨?_, hKd⟩, ?_⟩
    · rw [sub_pos, div_lt_iff₀ hs]
      exact h2'
    · have : p.Kmin < L / s := by rw [lt_div_iff₀ hs]; exact h1'
      linarith

-- `a₀ > 0` strictly inside the existence interval.
private lemma charA0_pos {p : Params} (hp : p.Admissible)
    (h1 : alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd)
    (h2 : p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p)) : 0 < charA0 p := by
  have hP := charP_pos hp
  unfold charA0
  have h1' : 0 < -(alpha p * (1 - 1 / offspringNumber p) * p.Kmin) + p.rc / p.rd := by linarith
  have h2' : 0 < alpha p * (1 - 1 / offspringNumber p) * p.Kmax - p.rc / p.rd := by linarith
  positivity

-- `N > 1` from a nonempty open existence interval.
lemma one_lt_offspringNumber_of_lt {p : Params} (hp : p.Admissible) {x : ℝ}
    (h1 : alpha p * p.Kmin * (1 - 1 / offspringNumber p) < x)
    (h2 : x < alpha p * p.Kmax * (1 - 1 / offspringNumber p)) : 1 < offspringNumber p := by
  obtain ⟨-, -, -, -, -, hKmin, hKlt, -⟩ := hp.facts
  have hα := alpha_pos hp
  rw [← one_sub_inv_pos_iff hp]
  by_contra! hs
  nlinarith [mul_nonneg hα.le (mul_nonneg (sub_nonneg.2 hKlt.le) (neg_nonneg.2 hs))]

-- Linear stability of `E05` from the Routh–Hurwitz criterion.
private lemma isLinearlyStable_interior {p : Params} (hp : p.Admissible)
    (h1 : alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd)
    (h2 : p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p))
    (hf : 0 < (p.rc / p.rd) ^ 2 - quadraticB p * (p.rc / p.rd) + quadraticC p) :
    IsLinearlyStable p (interiorEquilibrium p) := by
  have hN := one_lt_offspringNumber_of_lt hp h1 h2
  obtain ⟨ha2, ha1⟩ := mosquitoEquilibrium_block_pos hp hN
  have ha0 := charA0_pos hp h1 h2
  have hlt : charA0 p < charA2 p * charA1 p := by
    have := charA_identity hp
    have hP := charP_pos hp
    nlinarith [mul_pos hP hf]
  intro z hz
  rw [isRoot_interior_iff hp hN.ne'] at hz
  exact (MetaMathlibExt.routhHurwitzCubic_iff (charA0 p) (charA1 p) (charA2 p)).2
    ⟨ha2, ha0, hlt⟩ z hz

-- The roots of `f` when `B² ≥ 4 C`, and `f > 0` outside them.
private lemma quadratic_eq_mul {B C : ℝ} (hD : 4 * C ≤ B ^ 2) (y : ℝ) :
    y ^ 2 - B * y + C = (y - (B - √(B ^ 2 - 4 * C)) / 2) * (y - (B + √(B ^ 2 - 4 * C)) / 2) := by
  have h : √(B ^ 2 - 4 * C) ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt (by linarith)
  linear_combination (1 / 4 : ℝ) * h

-- At a Hopf point: `a₀ = a₂ a₁`, `a₀ > 0` and `B - 2 r_c / r_d ≠ 0`.
private lemma hopf_point_facts {p : Params} (hp : p.Admissible) (hN : 1 < offspringNumber p)
    (hD : 4 * quadraticC p < quadraticB p ^ 2)
    (hx : p.rc / p.rd = alpha p * (p.Kmax + p.Kmin) / 2 * (1 - 1 / offspringNumber p) +
        √(quadraticB p ^ 2 - 4 * quadraticC p) / 2 ∨
      p.rc / p.rd = alpha p * (p.Kmax + p.Kmin) / 2 * (1 - 1 / offspringNumber p) -
        √(quadraticB p ^ 2 - 4 * quadraticC p) / 2) :
    charA0 p = charA2 p * charA1 p ∧ 0 < charA0 p ∧ quadraticB p - 2 * (p.rc / p.rd) ≠ 0 ∧
      alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd ∧
      p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hp.facts
  have hs := (one_sub_inv_pos_iff hp).2 hN
  have hα := alpha_pos hp
  have hKd : 0 < p.Kmax - p.Kmin := by linarith
  set D := quadraticB p ^ 2 - 4 * quadraticC p with hDdef
  have hD0 : 0 < D := by linarith
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD0.le
  have hsqpos : 0 < √D := Real.sqrt_pos.2 hD0
  set c := alpha p * (1 - 1 / offspringNumber p) with hc
  have hcpos : 0 < c := by positivity
  -- `D = c² (Kmax - Kmin)² - 4 Q α (Kmax - Kmin) (1 - 1/N) < (c (Kmax - Kmin))²`
  have hDlt : D < (c * (p.Kmax - p.Kmin)) ^ 2 := by
    have hQ : 0 < (p.μA ^ 2 + p.r * p.b * p.νL) / (p.k * p.μA * p.rd) := by positivity
    have e : D = (c * (p.Kmax - p.Kmin)) ^ 2 - 4 * ((p.μA ^ 2 + p.r * p.b * p.νL) /
        (p.k * p.μA * p.rd) * alpha p * (p.Kmax - p.Kmin) * (1 - 1 / offspringNumber p)) := by
      rw [hDdef, quadraticB, quadraticC, hc]
      ring
    rw [e]
    have : 0 < (p.μA ^ 2 + p.r * p.b * p.νL) / (p.k * p.μA * p.rd) * alpha p *
        (p.Kmax - p.Kmin) * (1 - 1 / offspringNumber p) := by positivity
    linarith
  have hsqlt : √D < c * (p.Kmax - p.Kmin) := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hDlt
  have hB : quadraticB p = c * (p.Kmax + p.Kmin) := by rw [quadraticB, hc]
  have hmid : alpha p * (p.Kmax + p.Kmin) / 2 * (1 - 1 / offspringNumber p) =
      c * (p.Kmax + p.Kmin) / 2 := by rw [hc]; ring
  rw [hmid] at hx
  have hf : (p.rc / p.rd) ^ 2 - quadraticB p * (p.rc / p.rd) + quadraticC p = 0 := by
    have e4 : quadraticC p = (quadraticB p ^ 2 - D) / 4 := by rw [hDdef]; ring
    rw [e4, hB]
    rcases hx with h | h <;> rw [h] <;> linear_combination (1 / 4 : ℝ) * hsq
  have hin : alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd ∧
      p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p) := by
    have e1 : alpha p * p.Kmin * (1 - 1 / offspringNumber p) = c * p.Kmin := by rw [hc]; ring
    have e2 : alpha p * p.Kmax * (1 - 1 / offspringNumber p) = c * p.Kmax := by rw [hc]; ring
    rw [e1, e2]
    rcases hx with h | h <;> rw [h] <;> constructor <;> nlinarith
  refine ⟨?_, charA0_pos hp hin.1 hin.2, ?_, hin.1, hin.2⟩
  · have := charA_identity hp
    rw [hf, mul_zero] at this
    linarith
  · rw [hB]
    rcases hx with h | h <;> rw [h]
    · have e : c * (p.Kmax + p.Kmin) - 2 * (c * (p.Kmax + p.Kmin) / 2 + √D / 2) = -√D := by ring
      rw [e]
      exact neg_ne_zero.2 hsqpos.ne'
    · have e : c * (p.Kmax + p.Kmin) - 2 * (c * (p.Kmax + p.Kmin) / 2 - √D / 2) = √D := by ring
      rw [e]
      exact hsqpos.ne'


/-! ### The Hopf bifurcation -/

-- The Hopf theorem applied to a family whose characteristic polynomial at the equilibrium branch is
-- `λ³ + a₂ λ² + a₁ λ + a₀(μ)`, with `a₀(μ₀) = a₂ a₁` crossed with nonzero speed.
private lemma exists_periodicOrbit_of_family (hH : HopfBifurcationTheorem 3)
    {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {xe : ℝ → Fin 3 → ℝ} {U : Set (ℝ × (Fin 3 → ℝ))}
    {μ₀ a₁ a₂ d : ℝ} {a₀ : ℝ → ℝ} (hU : IsOpen U) (hmem : (μ₀, xe μ₀) ∈ U)
    (hF : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) U)
    (hxe : ContinuousAt xe μ₀) (heq : ∀ᶠ μ in 𝓝 μ₀, F μ (xe μ) = 0)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hroot : ∀ᶠ μ in 𝓝 μ₀, ∀ z : ℂ, (linCharpoly (F μ) (xe μ)).IsRoot z ↔
      z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ μ : ℂ) = 0)
    (hpoly : linCharpoly (F μ₀) (xe μ₀) =
      X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ μ₀ : ℂ))
    (hcrit : a₀ μ₀ = a₂ * a₁) (hd : HasDerivAt a₀ d μ₀) (hd0 : d ≠ 0) :
    ∀ ε > 0, ∃ μ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |μ - μ₀| < ε ∧ 0 < T ∧ |T - 2 * π / √a₁| < ε ∧
      IsIntegralCurve γ (fun _ y => F μ y) ∧ (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧
      ∀ t, dist (γ t) (xe μ₀) < ε := by
  obtain ⟨lam, lam', hlam, hlam0, hlamd, hlamre⟩ :=
    MathlibExt.CubicHopf.exists_root_curve ha₁ hcrit hd
  obtain ⟨-, hmult, himag⟩ := MathlibExt.CubicHopf.roots_of_eq_mul ha₁ hcrit
  have hre : lam'.re ≠ 0 := by
    rw [hlamre]
    have : 0 < 2 * (a₁ + a₂ ^ 2) := by positivity
    exact div_ne_zero hd0 this.ne'
  intro ε hε
  exact hH F U xe lam lam' μ₀ (√a₁) hU hmem hF hxe heq (Real.sqrt_pos.2 ha₁)
    (by rw [hpoly]; exact hmult)
    (fun z hz hre0 => by rw [hpoly] at hz; exact himag ha₂.ne' z hz hre0)
    (by filter_upwards [hroot, hlam] with μ h1 h2; exact (h1 _).2 h2)
    hlam0 hlamd hre ε hε

-- A nonconstant integral curve in `{L_v, A_v > 0, 0 < w < 1}` oscillates in `A_v` and in `w`.
lemma oscillates_of_nonconstant {q : Params} (hq : q.Admissible) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurve γ (fun _ y => vectorField q y))
    (hin : ∀ t, 0 < γ t 0 ∧ 0 < γ t 1 ∧ 0 < γ t 2 ∧ γ t 2 < 1) (hnc : ∃ t, γ t ≠ γ 0) :
    (∃ t, γ t 1 ≠ γ 0 1) ∧ (∃ t, γ t 2 ≠ γ 0 2) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hq.facts
  have hd : ∀ t (i : Fin 3), HasDerivAt (fun s => γ s i) (vectorField q (γ t) i) t :=
    fun t i => hasDerivAt_pi.1 (hγ t) i
  -- a constant component has zero velocity
  have hzero : ∀ i : Fin 3, (∀ t, γ t i = γ 0 i) → ∀ t, vectorField q (γ t) i = 0 := by
    intro i hi t
    have hc : (fun s => γ s i) = fun _ => γ 0 i := funext hi
    have h1 := hd t i
    rw [hc] at h1
    exact h1.unique (hasDerivAt_const t _)
  -- a constant adult population forces a constant aquatic population
  have hL : (∀ t, γ t 1 = γ 0 1) → ∀ t, γ t 0 = γ 0 0 := by
    intro hA t
    have h1 : q.νL * γ t 0 - q.μA * γ t 1 = 0 := hzero 1 hA t
    have h0 : q.νL * γ 0 0 - q.μA * γ 0 1 = 0 := hzero 1 hA 0
    have e : q.νL * (γ t 0 - γ 0 0) = 0 := by linear_combination h1 - h0 + q.μA * hA t
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hνL.ne')
  -- a constant control level forces a constant state
  have hw : ¬ ∀ t, γ t 2 = γ 0 2 := by
    intro h2
    have hA : ∀ t, γ t 1 = q.rc / (q.rd * q.m) := by
      intro t
      have h : q.k * γ t 2 * (1 - γ t 2) * (-q.rc + q.rd * q.m * γ t 1) = 0 := hzero 2 h2 t
      have hne : q.k * γ t 2 * (1 - γ t 2) ≠ 0 := by
        have h20 := (hin t).2.2.1
        have h21 : 0 < 1 - γ t 2 := by linarith [(hin t).2.2.2]
        positivity
      have := (mul_eq_zero.1 h).resolve_left hne
      field_simp
      linarith
    have hA' : ∀ t, γ t 1 = γ 0 1 := fun t => by rw [hA t, hA 0]
    obtain ⟨t, ht⟩ := hnc
    apply ht
    funext i
    fin_cases i
    exacts [hL hA' t, hA' t, h2 t]
  refine ⟨?_, not_forall.1 hw⟩
  -- a constant adult population forces a constant control level
  by_contra! hA
  apply hw
  intro t
  have hL' := hL hA
  have h0t : q.r * q.b * γ t 1 * (1 - γ t 0 / carryingCapacity q (γ t 2)) -
      (q.νL + q.μL) * γ t 0 = 0 := hzero 0 hL' t
  have h00 : q.r * q.b * γ 0 1 * (1 - γ 0 0 / carryingCapacity q (γ 0 2)) -
      (q.νL + q.μL) * γ 0 0 = 0 := hzero 0 hL' 0
  rw [hA t, hL' t] at h0t
  have hKt := carryingCapacity_pos hq (hin t).2.2.2.le
  have hK0 := carryingCapacity_pos hq (hin 0).2.2.2.le
  have hA0 := (hin 0).2.1
  have hL0 := (hin 0).1
  have hne : q.r * q.b * γ 0 1 ≠ 0 := by positivity
  have hdiv : γ 0 0 / carryingCapacity q (γ t 2) = γ 0 0 / carryingCapacity q (γ 0 2) := by
    have e : q.r * q.b * γ 0 1 * (1 - γ 0 0 / carryingCapacity q (γ t 2)) =
        q.r * q.b * γ 0 1 * (1 - γ 0 0 / carryingCapacity q (γ 0 2)) := by
      linear_combination h0t - h00
    have := mul_left_cancel₀ hne e
    linarith
  have hKeq : carryingCapacity q (γ t 2) = carryingCapacity q (γ 0 2) := by
    rw [div_eq_div_iff hKt.ne' hK0.ne'] at hdiv
    exact (mul_left_cancel₀ hL0.ne' hdiv).symm
  simp only [carryingCapacity] at hKeq
  have hKd : q.Kmax - q.Kmin ≠ 0 := by linarith
  exact mul_right_cancel₀ hKd (by linarith)

-- Periodic orbits that stay close enough to an interior `E05` lie in the open region and oscillate.
private lemma periodic_upgrade {p : Params} (hin : 0 < interiorEquilibrium p 0 ∧
      0 < interiorEquilibrium p 1 ∧ 0 < interiorEquilibrium p 2 ∧ interiorEquilibrium p 2 < 1)
    {q : ℝ → Params} {μ₀ ρ τ : ℝ} (hρ : 0 < ρ) (hq : ∀ μ, |μ - μ₀| < ρ → (q μ).Admissible)
    (H : ∀ ε > 0, ∃ μ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |μ - μ₀| < ε ∧ 0 < T ∧ |T - τ| < ε ∧
      IsIntegralCurve γ (fun _ y => vectorField (q μ) y) ∧ (∀ t, γ (t + T) = γ t) ∧
      (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (interiorEquilibrium p) < ε) :
    ∀ ε > 0, ∃ μ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |μ - μ₀| < ε ∧ 0 < T ∧ |T - τ| < ε ∧
      IsIntegralCurve γ (fun _ y => vectorField (q μ) y) ∧ (∀ t, γ (t + T) = γ t) ∧
      (∃ t, γ t 1 ≠ γ 0 1) ∧ (∃ t, γ t 2 ≠ γ 0 2) ∧
      ∀ t, dist (γ t) (interiorEquilibrium p) < ε ∧ 0 < γ t 0 ∧ 0 < γ t 1 ∧ 0 < γ t 2 ∧
        γ t 2 < 1 := by
  intro ε hε
  set E := interiorEquilibrium p
  set δ := min (E 0) (min (E 1) (min (E 2) (1 - E 2))) with hδ
  have hδpos : 0 < δ := by
    have : 0 < 1 - E 2 := by linarith [hin.2.2.2]
    exact lt_min hin.1 (lt_min hin.2.1 (lt_min hin.2.2.1 this))
  obtain ⟨μ, T, γ, hμ, hT, hTε, hγ, hper, hnc, hdist⟩ :=
    H (min ε (min δ ρ)) (lt_min hε (lt_min hδpos hρ))
  have hcoord : ∀ t (i : Fin 3), |γ t i - E i| < δ := by
    intro t i
    have h1 := dist_le_pi_dist (γ t) E i
    rw [Real.dist_eq] at h1
    exact h1.trans_lt ((hdist t).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hregion : ∀ t, 0 < γ t 0 ∧ 0 < γ t 1 ∧ 0 < γ t 2 ∧ γ t 2 < 1 := by
    intro t
    have h0 := abs_lt.1 (hcoord t 0)
    have h1 := abs_lt.1 (hcoord t 1)
    have h2 := abs_lt.1 (hcoord t 2)
    have d0 : δ ≤ E 0 := min_le_left _ _
    have d1 : δ ≤ E 1 := (min_le_right _ _).trans (min_le_left _ _)
    have d2 : δ ≤ E 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have d3 : δ ≤ 1 - E 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqμ := hq μ (hμ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hA, hw⟩ := oscillates_of_nonconstant hqμ hγ hregion hnc
  exact ⟨μ, T, γ, hμ.trans_le (min_le_left _ _), hT, hTε.trans_le (min_le_left _ _), hγ, hper,
    hA, hw, fun t => ⟨(hdist t).trans_le (min_le_left _ _), hregion t⟩⟩

-- The set `K_v(w) > 0` is open, and the families below are smooth on it.
private lemma isOpen_posCapacity (p : Params) :
    IsOpen {z : ℝ × (Fin 3 → ℝ) | 0 < carryingCapacity p (z.2 2)} := by
  refine isOpen_lt continuous_const ?_
  unfold carryingCapacity
  fun_prop

private lemma contDiffOn_imitationRate (p : Params) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => vectorField { p with k := z.1 } z.2)
      {z : ℝ × (Fin 3 → ℝ) | 0 < carryingCapacity p (z.2 2)} := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => p.r * p.b * z.2 1 *
      (1 - z.2 0 / carryingCapacity p (z.2 2)) - (p.νL + p.μL) * z.2 0) _
    refine ContDiffOn.sub (ContDiffOn.mul (by fun_prop) (ContDiffOn.sub contDiffOn_const
      (ContDiffOn.div (by fun_prop) (by unfold carryingCapacity; fun_prop) ?_))) (by fun_prop)
    intro z hz
    exact hz.ne'
  · change ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => p.νL * z.2 0 - p.μA * z.2 1) _
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) =>
      z.1 * z.2 2 * (1 - z.2 2) * (-p.rc + p.rd * p.m * z.2 1)) _
    fun_prop

private lemma contDiffOn_cost (p : Params) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => vectorField { p with rc := z.1 } z.2)
      {z : ℝ × (Fin 3 → ℝ) | 0 < carryingCapacity p (z.2 2)} := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => p.r * p.b * z.2 1 *
      (1 - z.2 0 / carryingCapacity p (z.2 2)) - (p.νL + p.μL) * z.2 0) _
    refine ContDiffOn.sub (ContDiffOn.mul (by fun_prop) (ContDiffOn.sub contDiffOn_const
      (ContDiffOn.div (by fun_prop) (by unfold carryingCapacity; fun_prop) ?_))) (by fun_prop)
    intro z hz
    exact hz.ne'
  · change ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => p.νL * z.2 0 - p.μA * z.2 1) _
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) =>
      p.k * z.2 2 * (1 - z.2 2) * (-z.1 + p.rd * p.m * z.2 1)) _
    fun_prop

-- `K_v(w⋆) > 0` for `N > 1`.
lemma carryingCapacity_interiorEquilibrium_pos {p : Params} (hp : p.Admissible)
    (hN : 1 < offspringNumber p) : 0 < carryingCapacity p (interiorEquilibrium p 2) := by
  obtain ⟨-, -, hνL, -, hμA, -, -, -, hrc, hrd, hm⟩ := hp.facts
  have hs := (one_sub_inv_pos_iff hp).2 hN
  rw [carryingCapacity_interiorEquilibrium hp]
  positivity

-- Changing the imitation rate or the cost keeps the other parameters, hence admissibility.
lemma Params.Admissible.with_k {p : Params} (hp : p.Admissible) {κ : ℝ} (hκ : 0 < κ) :
    ({ p with k := κ } : Params).Admissible :=
  ⟨hp.r_pos, hp.b_pos, hp.νL_pos, hp.μL_pos, hp.μA_pos, hp.Kmin_pos, hp.Kmin_lt_Kmax, hκ,
    hp.rc_pos, hp.rd_pos, hp.m_pos⟩

lemma Params.Admissible.with_rc {p : Params} (hp : p.Admissible) {c : ℝ} (hc : 0 < c) :
    ({ p with rc := c } : Params).Admissible :=
  ⟨hp.r_pos, hp.b_pos, hp.νL_pos, hp.μL_pos, hp.μA_pos, hp.Kmin_pos, hp.Kmin_lt_Kmax, hp.k_pos,
    hc, hp.rd_pos, hp.m_pos⟩

-- The Hopf bifurcation in the imitation rate `k` (the source's bifurcation parameter).
private lemma hopf_imitationRate {p : Params} (hp : p.Admissible) (hN : 1 < offspringNumber p)
    (hcrit : charA0 p = charA2 p * charA1 p) (ha0 : 0 < charA0 p) :
    (∃ (lam : ℝ → ℂ) (lam' : ℂ),
      (∀ᶠ κ in 𝓝 p.k,
        (linCharpoly (vectorField { p with k := κ }) (interiorEquilibrium p)).IsRoot (lam κ)) ∧
      lam p.k = (√(charA1 p) : ℂ) * Complex.I ∧ HasDerivAt lam lam' p.k ∧ 0 < lam'.re) ∧
    (HopfBifurcationTheorem 3 → ∀ ε > 0, ∃ κ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |κ - p.k| < ε ∧
      0 < T ∧ |T - 2 * π / √(charA1 p)| < ε ∧
      IsIntegralCurve γ (fun _ y => vectorField { p with k := κ } y) ∧
      (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (interiorEquilibrium p) < ε) := by
  obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := hp.facts
  obtain ⟨ha2, ha1⟩ := mosquitoEquilibrium_block_pos hp hN
  have ha1' : 0 < charA1 p := ha1
  have ha2' : 0 < charA2 p := ha2
  set D := charA0 p / p.k with hD
  have hDpos : 0 < D := div_pos ha0 hk
  have ha0fun : (fun κ => charA0 { p with k := κ }) = fun κ => κ * D := by
    funext κ
    rw [hD]
    simp only [charA0, charP, alpha, offspringNumber]
    field_simp
  have hd : HasDerivAt (fun κ => charA0 { p with k := κ }) D p.k := by
    rw [ha0fun]
    exact hasDerivAt_mul_const D
  have hpos : ∀ᶠ κ in 𝓝 p.k, 0 < κ := lt_mem_nhds hk
  have hroot : ∀ᶠ κ in 𝓝 p.k, ∀ z : ℂ,
      (linCharpoly (vectorField { p with k := κ }) (interiorEquilibrium p)).IsRoot z ↔
        z ^ 3 + (charA2 p : ℂ) * z ^ 2 + (charA1 p : ℂ) * z +
          (charA0 { p with k := κ } : ℂ) = 0 := by
    filter_upwards [hpos] with κ hκ z
    have hN' : 1 < offspringNumber { p with k := κ } := hN
    have h := isRoot_interior_iff (hp.with_k hκ) hN'.ne' z
    have e2 : charA2 { p with k := κ } = charA2 p := rfl
    have e1 : charA1 { p with k := κ } = charA1 p := rfl
    have eE : interiorEquilibrium { p with k := κ } = interiorEquilibrium p := rfl
    rw [e2, e1, eE] at h
    exact h
  have hcrit' : (fun κ => charA0 { p with k := κ }) p.k = charA2 p * charA1 p := hcrit
  have hpoly : linCharpoly (vectorField { p with k := p.k }) (interiorEquilibrium p) =
      X ^ 3 + C (charA2 p : ℂ) * X ^ 2 + C (charA1 p : ℂ) * X +
        C (((fun κ => charA0 { p with k := κ }) p.k : ℝ) : ℂ) :=
    linCharpoly_interior hp hN.ne'
  have heq : ∀ᶠ κ in 𝓝 p.k, vectorField { p with k := κ } (interiorEquilibrium p) = 0 := by
    filter_upwards [hpos] with κ hκ
    have hN' : 1 < offspringNumber { p with k := κ } := hN
    exact vectorField_interiorEquilibrium (hp.with_k hκ) hN'
  have hmem : (p.k, interiorEquilibrium p) ∈
      {z : ℝ × (Fin 3 → ℝ) | 0 < carryingCapacity p (z.2 2)} :=
    carryingCapacity_interiorEquilibrium_pos hp hN
  refine ⟨?_, fun hH => ?_⟩
  · obtain ⟨lam, lam', hlam, hlam0, hlamd, hlamre⟩ :=
      MathlibExt.CubicHopf.exists_root_curve (a₀ := fun κ => charA0 { p with k := κ })
        (μ₀ := p.k) ha1' hcrit' hd
    refine ⟨lam, lam', ?_, hlam0, hlamd, ?_⟩
    · filter_upwards [hroot, hlam] with κ h1 h2
      exact (h1 _).2 h2
    · rw [hlamre]
      exact div_pos hDpos (by positivity)
  · exact exists_periodicOrbit_of_family (F := fun κ y => vectorField { p with k := κ } y)
      (xe := fun _ => interiorEquilibrium p) (a₀ := fun κ => charA0 { p with k := κ })
      (a₁ := charA1 p) (a₂ := charA2 p) (μ₀ := p.k) (d := D)
      hH (isOpen_posCapacity p) hmem (contDiffOn_imitationRate p) continuousAt_const heq
      ha1' ha2' hroot hpoly hcrit' hd hDpos.ne'

-- The Hopf bifurcation in the cost of control `rc`.
private lemma hopf_cost {p : Params} (hp : p.Admissible) (hN : 1 < offspringNumber p)
    (hcrit : charA0 p = charA2 p * charA1 p) (hB : quadraticB p - 2 * (p.rc / p.rd) ≠ 0) :
    (∃ (lam : ℝ → ℂ) (lam' : ℂ),
      (∀ᶠ c in 𝓝 p.rc, (linCharpoly (vectorField { p with rc := c })
        (interiorEquilibrium { p with rc := c })).IsRoot (lam c)) ∧
      lam p.rc = (√(charA1 p) : ℂ) * Complex.I ∧ HasDerivAt lam lam' p.rc ∧ lam'.re ≠ 0) ∧
    (HopfBifurcationTheorem 3 → ∀ ε > 0, ∃ c T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |c - p.rc| < ε ∧
      0 < T ∧ |T - 2 * π / √(charA1 p)| < ε ∧
      IsIntegralCurve γ (fun _ y => vectorField { p with rc := c } y) ∧
      (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (interiorEquilibrium p) < ε) := by
  obtain ⟨-, -, -, -, -, -, -, -, hrc, hrd, -⟩ := hp.facts
  obtain ⟨ha2, ha1⟩ := mosquitoEquilibrium_block_pos hp hN
  have ha1' : 0 < charA1 p := ha1
  have ha2' : 0 < charA2 p := ha2
  have hP := charP_pos hp
  set c₁ := alpha p * (1 - 1 / offspringNumber p) * p.Kmax with hc₁
  set c₂ := alpha p * (1 - 1 / offspringNumber p) * p.Kmin with hc₂
  set d := charP p * (quadraticB p - 2 * (p.rc / p.rd)) / p.rd with hd_def
  have hd0 : d ≠ 0 := by
    rw [hd_def]
    exact div_ne_zero (mul_ne_zero hP.ne' hB) hrd.ne'
  have hd : HasDerivAt (fun c => charA0 { p with rc := c }) d p.rc := by
    have h1 : HasDerivAt (fun c : ℝ => c₁ - c / p.rd) (-(1 / p.rd)) p.rc := by
      simpa using ((hasDerivAt_id p.rc).div_const p.rd).const_sub c₁
    have h2 : HasDerivAt (fun c : ℝ => -c₂ + c / p.rd) (1 / p.rd) p.rc := by
      simpa using ((hasDerivAt_id p.rc).div_const p.rd).const_add (-c₂)
    have hfun : (fun c => charA0 { p with rc := c }) =
        fun c => charP p * ((c₁ - c / p.rd) * (-c₂ + c / p.rd)) := by
      funext c
      rfl
    rw [hfun]
    refine ((h1.mul h2).const_mul (charP p)).congr_deriv ?_
    rw [hd_def, quadraticB, hc₁, hc₂]
    field_simp
    ring
  have hpos : ∀ᶠ c in 𝓝 p.rc, 0 < c := lt_mem_nhds hrc
  have hroot : ∀ᶠ c in 𝓝 p.rc, ∀ z : ℂ, (linCharpoly (vectorField { p with rc := c })
      (interiorEquilibrium { p with rc := c })).IsRoot z ↔
        z ^ 3 + (charA2 p : ℂ) * z ^ 2 + (charA1 p : ℂ) * z +
          (charA0 { p with rc := c } : ℂ) = 0 := by
    filter_upwards [hpos] with c hc z
    have hN' : 1 < offspringNumber { p with rc := c } := hN
    have h := isRoot_interior_iff (hp.with_rc hc) hN'.ne' z
    have e2 : charA2 { p with rc := c } = charA2 p := rfl
    have e1 : charA1 { p with rc := c } = charA1 p := rfl
    rw [e2, e1] at h
    exact h
  have hcrit' : (fun c => charA0 { p with rc := c }) p.rc = charA2 p * charA1 p := hcrit
  have hpoly : linCharpoly (vectorField { p with rc := p.rc })
      (interiorEquilibrium { p with rc := p.rc }) =
      X ^ 3 + C (charA2 p : ℂ) * X ^ 2 + C (charA1 p : ℂ) * X +
        C (((fun c => charA0 { p with rc := c }) p.rc : ℝ) : ℂ) :=
    linCharpoly_interior hp hN.ne'
  have heq : ∀ᶠ c in 𝓝 p.rc,
      vectorField { p with rc := c } (interiorEquilibrium { p with rc := c }) = 0 := by
    filter_upwards [hpos] with c hc
    have hN' : 1 < offspringNumber { p with rc := c } := hN
    exact vectorField_interiorEquilibrium (hp.with_rc hc) hN'
  have hmem : (p.rc, interiorEquilibrium { p with rc := p.rc }) ∈
      {z : ℝ × (Fin 3 → ℝ) | 0 < carryingCapacity p (z.2 2)} :=
    carryingCapacity_interiorEquilibrium_pos hp hN
  have hxe : ContinuousAt (fun c => interiorEquilibrium { p with rc := c }) p.rc := by
    refine (continuous_pi fun i => ?_).continuousAt
    fin_cases i
    · change Continuous fun c : ℝ => p.μA * c / (p.rd * p.m * p.νL)
      fun_prop
    · change Continuous fun c : ℝ => c / (p.rd * p.m)
      fun_prop
    · change Continuous fun c : ℝ =>
        (p.Kmax - p.μA * c / (p.rd * p.m * p.νL * (1 - 1 / offspringNumber p))) / (p.Kmax - p.Kmin)
      fun_prop
  refine ⟨?_, fun hH => ?_⟩
  · obtain ⟨lam, lam', hlam, hlam0, hlamd, hlamre⟩ :=
      MathlibExt.CubicHopf.exists_root_curve (a₀ := fun c => charA0 { p with rc := c })
        (μ₀ := p.rc) ha1' hcrit' hd
    refine ⟨lam, lam', ?_, hlam0, hlamd, ?_⟩
    · filter_upwards [hroot, hlam] with c h1 h2
      exact (h1 _).2 h2
    · rw [hlamre]
      have : 0 < 2 * (charA1 p + charA2 p ^ 2) := by positivity
      exact div_ne_zero hd0 this.ne'
  · exact exists_periodicOrbit_of_family (F := fun c y => vectorField { p with rc := c } y)
      (xe := fun c => interiorEquilibrium { p with rc := c })
      (a₀ := fun c => charA0 { p with rc := c }) (a₁ := charA1 p) (a₂ := charA2 p) (μ₀ := p.rc)
      (d := d) hH (isOpen_posCapacity p) hmem (contDiffOn_cost p) hxe heq ha1' ha2' hroot hpoly
      hcrit' hd hd0


/-! ### Lyapunov's indirect method -/

-- Global forward solutions starting near a linearly stable equilibrium decay to it exponentially
-- (`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`).
theorem IsLinearlyStable.exists_decay {p : Params} {x : Fin 3 → ℝ} (h : IsLinearlyStable p x)
    (hx : vectorField p x = 0) (hK : carryingCapacity p (x 2) ≠ 0) :
    ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧ ∀ γ : ℝ → Fin 3 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt γ (vectorField p (γ t)) t) → ‖γ 0 - x‖ < δ →
        ∀ t, 0 ≤ t → ‖γ t - x‖ ≤ C * Real.exp (-(a * t)) * ‖γ 0 - x‖ := by
  refine MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hx
    (hasFDerivAt_vectorField p hK) ?_
  intro μ hμ
  apply h
  rw [linCharpoly_vectorField p hK]
  have h' := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hμ
  rw [Matrix.charpoly_map] at h'
  exact h'

/-! ### The main theorem -/

/-- **Hopf oscillations from imitation dynamics of household breeding-site control**
(Rahman, Kottegoda and Stolerman, Propositions 1 and 2, Theorems 2–4). Let `p` be admissible
parameters, `N = offspringNumber p`, `α = alpha p`, `x = rc / rd`, `B = quadraticB p`,
`C = quadraticC p` and `f(y) = y² - B y + C`.

1. *Boundary equilibria.* `E01 = (0, 0, 0)`, `E02 = (0, 0, 1)`,
   `E03 = mosquitoEquilibrium p Kmax 0` and `E04 = mosquitoEquilibrium p Kmin 1` are equilibria,
   and the two mosquito components of `E03`, and those of `E04`, are positive iff `N > 1`. `E01`
   is linearly stable if `N < 1` and linearly unstable if `N > 1`, and `E02` is linearly unstable.
   For `N > 1`, `E03` is linearly stable if `x > α Kmax (1 - 1/N)` and linearly unstable if
   `x < α Kmax (1 - 1/N)`, and `E04` is linearly stable if `x < α Kmin (1 - 1/N)` and linearly
   unstable if `x > α Kmin (1 - 1/N)`.
2. *Partial engagement.* `E05 = interiorEquilibrium p` is an equilibrium in
   `[0, ∞) × [0, ∞) × [0, 1]` iff `N > 1` and `α Kmin (1 - 1/N) ≤ x ≤ α Kmax (1 - 1/N)`, and an
   equilibrium with positive mosquito components and `0 < w < 1` iff `N > 1` and
   `α Kmin (1 - 1/N) < x < α Kmax (1 - 1/N)`; every equilibrium with `0 < w < 1` is `E05`.
3. *Stability and Hopf bifurcation.* For `N ≠ 1`, with `λ³ + a₂ λ² + a₁ λ + a₀` the characteristic
   polynomial of the Jacobian matrix of the model at `E05`, the Routh–Hurwitz quantity
   `a₂ a₁ - a₀` has the sign of `f(x)`. If `B² < 4 C`, `E05` is linearly stable for
   `α Kmin (1 - 1/N) < x < α Kmax (1 - 1/N)`. If `B² ≥ 4 C`, the roots of `f` are
   `x₁ = (B - √(B² - 4 C)) / 2` and `x₂ = (B + √(B² - 4 C)) / 2`, `x₁ ≤ x₂`, and `E05` is linearly
   stable for `x ∈ (α Kmin (1 - 1/N), x₁) ∪ (x₂, α Kmax (1 - 1/N))`. If `N > 1`, `B² > 4 C` and
   `x = α (Kmax + Kmin) / 2 (1 - 1/N) ± √(B² - 4 C) / 2`, the eigenvalue conditions of the Hopf
   bifurcation theorem hold at `E05` (the source's Theorem 4). With `ω = √(r b νL (1 - 1/N)) > 0`
   (`ω₀` in the statement) and `a₂ = r b νL (1 - 1/N) / μA + νL + μL + μA > 0`, the eigenvalues of
   the linearization at `E05` are `-a₂`, `iω` and `-iω`, and `iω` is simple. As the imitation rate
   `k` varies, an eigenvalue curve through `iω` crosses the imaginary axis with positive speed, and
   as the cost `rc` varies, with `E05` moving, one crosses it with nonzero speed. If the Hopf
   theorem `HopfBifurcationTheorem 3` holds, then for every `ε > 0` there are an imitation rate
   within `ε` of `k`, and also a cost within `ε` of `rc`, for which the model has a periodic
   solution with period within `ε` of `2π / ω` that stays within `ε` of `E05` and in the region
   `L_v, A_v > 0`, `0 < w < 1`, and along which both `A_v` and `w` vary. -/
theorem hopf_oscillations (p : Params) (hp : p.Admissible) :
    (vectorField p ![0, 0, 0] = 0 ∧ vectorField p ![0, 0, 1] = 0 ∧
      vectorField p (mosquitoEquilibrium p p.Kmax 0) = 0 ∧
      vectorField p (mosquitoEquilibrium p p.Kmin 1) = 0 ∧
      ((0 < mosquitoEquilibrium p p.Kmax 0 0 ∧ 0 < mosquitoEquilibrium p p.Kmax 0 1) ↔
        1 < offspringNumber p) ∧
      ((0 < mosquitoEquilibrium p p.Kmin 1 0 ∧ 0 < mosquitoEquilibrium p p.Kmin 1 1) ↔
        1 < offspringNumber p) ∧
      (offspringNumber p < 1 → IsLinearlyStable p ![0, 0, 0]) ∧
      (1 < offspringNumber p → IsLinearlyUnstable p ![0, 0, 0]) ∧
      IsLinearlyUnstable p ![0, 0, 1] ∧
      (1 < offspringNumber p →
        (alpha p * p.Kmax * (1 - 1 / offspringNumber p) < p.rc / p.rd →
          IsLinearlyStable p (mosquitoEquilibrium p p.Kmax 0)) ∧
        (p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p) →
          IsLinearlyUnstable p (mosquitoEquilibrium p p.Kmax 0)) ∧
        (p.rc / p.rd < alpha p * p.Kmin * (1 - 1 / offspringNumber p) →
          IsLinearlyStable p (mosquitoEquilibrium p p.Kmin 1)) ∧
        (alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd →
          IsLinearlyUnstable p (mosquitoEquilibrium p p.Kmin 1)))) ∧
    ((vectorField p (interiorEquilibrium p) = 0 ∧ 0 ≤ interiorEquilibrium p 0 ∧
        0 ≤ interiorEquilibrium p 1 ∧ 0 ≤ interiorEquilibrium p 2 ∧
        interiorEquilibrium p 2 ≤ 1) ↔
      1 < offspringNumber p ∧ alpha p * p.Kmin * (1 - 1 / offspringNumber p) ≤ p.rc / p.rd ∧
        p.rc / p.rd ≤ alpha p * p.Kmax * (1 - 1 / offspringNumber p)) ∧
    ((vectorField p (interiorEquilibrium p) = 0 ∧ 0 < interiorEquilibrium p 0 ∧
        0 < interiorEquilibrium p 1 ∧ 0 < interiorEquilibrium p 2 ∧
        interiorEquilibrium p 2 < 1) ↔
      1 < offspringNumber p ∧ alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd ∧
        p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p)) ∧
    (∀ y : Fin 3 → ℝ, vectorField p y = 0 → 0 < y 2 → y 2 < 1 → y = interiorEquilibrium p) ∧
    (offspringNumber p ≠ 1 →
      let χ := (LinearMap.toMatrix' (fderiv ℝ (vectorField p) (interiorEquilibrium p) :
        (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).charpoly
      SignType.sign (χ.coeff 2 * χ.coeff 1 - χ.coeff 0) =
        SignType.sign ((p.rc / p.rd) ^ 2 - quadraticB p * (p.rc / p.rd) + quadraticC p)) ∧
    (quadraticB p ^ 2 < 4 * quadraticC p →
      alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd →
      p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p) →
      IsLinearlyStable p (interiorEquilibrium p)) ∧
    (4 * quadraticC p ≤ quadraticB p ^ 2 →
      (∀ y : ℝ, y ^ 2 - quadraticB p * y + quadraticC p = 0 ↔
        y = (quadraticB p - √(quadraticB p ^ 2 - 4 * quadraticC p)) / 2 ∨
        y = (quadraticB p + √(quadraticB p ^ 2 - 4 * quadraticC p)) / 2) ∧
      (quadraticB p - √(quadraticB p ^ 2 - 4 * quadraticC p)) / 2 ≤
        (quadraticB p + √(quadraticB p ^ 2 - 4 * quadraticC p)) / 2 ∧
      ((alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd ∧
          p.rc / p.rd < (quadraticB p - √(quadraticB p ^ 2 - 4 * quadraticC p)) / 2) ∨
        ((quadraticB p + √(quadraticB p ^ 2 - 4 * quadraticC p)) / 2 < p.rc / p.rd ∧
          p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p)) →
        IsLinearlyStable p (interiorEquilibrium p))) ∧
    (1 < offspringNumber p → 4 * quadraticC p < quadraticB p ^ 2 →
      (p.rc / p.rd = alpha p * (p.Kmax + p.Kmin) / 2 * (1 - 1 / offspringNumber p) +
          √(quadraticB p ^ 2 - 4 * quadraticC p) / 2 ∨
        p.rc / p.rd = alpha p * (p.Kmax + p.Kmin) / 2 * (1 - 1 / offspringNumber p) -
          √(quadraticB p ^ 2 - 4 * quadraticC p) / 2) →
      let ω₀ := √(p.r * p.b * p.νL * (1 - 1 / offspringNumber p))
      let a₂ := p.r * p.b * p.νL * (1 - 1 / offspringNumber p) / p.μA + (p.νL + p.μL + p.μA)
      0 < ω₀ ∧ 0 < a₂ ∧
      (∀ z : ℂ, (linCharpoly (vectorField p) (interiorEquilibrium p)).IsRoot z ↔
        z = -(a₂ : ℂ) ∨ z = (ω₀ : ℂ) * Complex.I ∨ z = -((ω₀ : ℂ) * Complex.I)) ∧
      (linCharpoly (vectorField p) (interiorEquilibrium p)).rootMultiplicity
        ((ω₀ : ℂ) * Complex.I) = 1 ∧
      (∃ (lam : ℝ → ℂ) (lam' : ℂ),
        (∀ᶠ κ in 𝓝 p.k,
          (linCharpoly (vectorField { p with k := κ }) (interiorEquilibrium p)).IsRoot (lam κ)) ∧
        lam p.k = (ω₀ : ℂ) * Complex.I ∧ HasDerivAt lam lam' p.k ∧ 0 < lam'.re) ∧
      (∃ (lam : ℝ → ℂ) (lam' : ℂ),
        (∀ᶠ c in 𝓝 p.rc, (linCharpoly (vectorField { p with rc := c })
          (interiorEquilibrium { p with rc := c })).IsRoot (lam c)) ∧
        lam p.rc = (ω₀ : ℂ) * Complex.I ∧ HasDerivAt lam lam' p.rc ∧ lam'.re ≠ 0) ∧
      (HopfBifurcationTheorem 3 →
        (∀ ε > 0, ∃ κ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |κ - p.k| < ε ∧ 0 < T ∧
          |T - 2 * π / ω₀| < ε ∧ IsIntegralCurve γ (fun _ y => vectorField { p with k := κ } y) ∧
          (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t 1 ≠ γ 0 1) ∧ (∃ t, γ t 2 ≠ γ 0 2) ∧
          ∀ t, dist (γ t) (interiorEquilibrium p) < ε ∧ 0 < γ t 0 ∧ 0 < γ t 1 ∧ 0 < γ t 2 ∧
            γ t 2 < 1) ∧
        (∀ ε > 0, ∃ c T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |c - p.rc| < ε ∧ 0 < T ∧
          |T - 2 * π / ω₀| < ε ∧ IsIntegralCurve γ (fun _ y => vectorField { p with rc := c } y) ∧
          (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t 1 ≠ γ 0 1) ∧ (∃ t, γ t 2 ≠ γ 0 2) ∧
          ∀ t, dist (γ t) (interiorEquilibrium p) < ε ∧ 0 < γ t 0 ∧ 0 < γ t 1 ∧ 0 < γ t 2 ∧
            γ t 2 < 1))) := by
  obtain ⟨hr, hb, hνL, hμL, hμA, hKmin, hKlt, hk, hrc, hrd, hm⟩ := hp.facts
  have hK0 : carryingCapacity p 0 = p.Kmax := by simp [carryingCapacity]
  have hK1 : carryingCapacity p 1 = p.Kmin := by simp [carryingCapacity]
  have hE0 : 0 < interiorEquilibrium p 0 := by
    change 0 < p.μA * p.rc / (p.rd * p.m * p.νL)
    positivity
  have hE1 : 0 < interiorEquilibrium p 1 := by
    change 0 < p.rc / (p.rd * p.m)
    positivity
  refine ⟨⟨vectorField_E01 p, vectorField_E02 p,
    vectorField_mosquitoEquilibrium hp hK0 (by linarith) (by ring),
    vectorField_mosquitoEquilibrium hp hK1 hKmin.ne' (by ring),
    mosquitoEquilibrium_pos_iff hp (by linarith), mosquitoEquilibrium_pos_iff hp hKmin,
    isLinearlyStable_E01 hp, isLinearlyUnstable_E01 hp, isLinearlyUnstable_E02 hp,
    fun hN => ⟨isLinearlyStable_E03 hp hN, isLinearlyUnstable_E03 hp, isLinearlyStable_E04 hp hN,
      isLinearlyUnstable_E04 hp⟩⟩, ?_, ?_,
    fun y hy h0 h1 => eq_interiorEquilibrium hp hy h0 h1, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨-, -, -, h0, h1⟩
      exact (interiorEquilibrium_mem_Icc_iff hp).1 ⟨h0, h1⟩
    · intro h
      obtain ⟨h0, h1⟩ := (interiorEquilibrium_mem_Icc_iff hp).2 h
      exact ⟨vectorField_interiorEquilibrium hp h.1, hE0.le, hE1.le, h0, h1⟩
  · constructor
    · rintro ⟨-, -, -, h0, h1⟩
      exact (interiorEquilibrium_mem_Ioo_iff hp).1 ⟨h0, h1⟩
    · intro h
      obtain ⟨h0, h1⟩ := (interiorEquilibrium_mem_Ioo_iff hp).2 h
      exact ⟨vectorField_interiorEquilibrium hp h.1, hE0, hE1, h0, h1⟩
  · -- the sign of the Routh–Hurwitz quantity
    intro hN χ
    have hK := carryingCapacity_interiorEquilibrium_ne_zero hp hN
    have hχ : χ = X ^ 3 + C (charA2 p) * X ^ 2 + C (charA1 p) * X + C (charA0 p) := by
      change (LinearMap.toMatrix' (fderiv ℝ (vectorField p) (interiorEquilibrium p) :
        (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).charpoly = _
      rw [(hasFDerivAt_vectorField p hK).fderiv, LinearMap.coe_toContinuousLinearMap,
        LinearMap.toMatrix'_toLin', charpoly_interior hp hN]
    have c2 : χ.coeff 2 = charA2 p := by rw [hχ]; simp
    have c1 : χ.coeff 1 = charA1 p := by rw [hχ]; simp
    have c0 : χ.coeff 0 = charA0 p := by rw [hχ]; simp
    rw [c2, c1, c0, charA_identity hp, sign_mul, sign_pos (charP_pos hp), one_mul]
  · -- `B² < 4 C`
    intro hD h1 h2
    refine isLinearlyStable_interior hp h1 h2 ?_
    nlinarith [sq_nonneg (p.rc / p.rd - quadraticB p / 2)]
  · -- `B² ≥ 4 C`
    intro hD
    have hsq := Real.sqrt_nonneg (quadraticB p ^ 2 - 4 * quadraticC p)
    refine ⟨fun y => ?_, by linarith, ?_⟩
    · rw [quadratic_eq_mul hD, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h2' : p.rc / p.rd < alpha p * p.Kmax * (1 - 1 / offspringNumber p) := by
          -- `x₁` lies below the vertex `B / 2`, which lies below `α Kmax (1 - 1/N)`
          have hs : 0 < 1 - 1 / offspringNumber p := by
            by_contra! hs
            have hα := alpha_pos hp
            have : alpha p * p.Kmax * (1 - 1 / offspringNumber p) ≤
                alpha p * p.Kmin * (1 - 1 / offspringNumber p) := by
              have := mul_le_mul_of_nonpos_right
                (mul_le_mul_of_nonneg_left hKlt.le hα.le) hs
              linarith
            have hB : quadraticB p = alpha p * (1 - 1 / offspringNumber p) * (p.Kmax + p.Kmin) :=
              rfl
            nlinarith
          have hB : quadraticB p = alpha p * (1 - 1 / offspringNumber p) * (p.Kmax + p.Kmin) :=
            rfl
          have hα := alpha_pos hp
          nlinarith [mul_pos hα hs]
        refine isLinearlyStable_interior hp h1 h2' ?_
        rw [quadratic_eq_mul hD]
        apply mul_pos_of_neg_of_neg <;> linarith
      · have h1' : alpha p * p.Kmin * (1 - 1 / offspringNumber p) < p.rc / p.rd := by
          have hs : 0 < 1 - 1 / offspringNumber p := by
            by_contra! hs
            have hα := alpha_pos hp
            have hB : quadraticB p = alpha p * (1 - 1 / offspringNumber p) * (p.Kmax + p.Kmin) :=
              rfl
            nlinarith [mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hKlt.le hα.le) hs]
          have hB : quadraticB p = alpha p * (1 - 1 / offspringNumber p) * (p.Kmax + p.Kmin) :=
            rfl
          have hα := alpha_pos hp
          nlinarith [mul_pos hα hs]
        refine isLinearlyStable_interior hp h1' h2 ?_
        rw [quadratic_eq_mul hD]
        apply mul_pos <;> linarith
  · -- the Hopf bifurcation
    intro hN hD hx ω₀ a₂
    obtain ⟨hcrit, ha0, hB, hin1, hin2⟩ := hopf_point_facts hp hN hD hx
    obtain ⟨ha2, ha1⟩ := mosquitoEquilibrium_block_pos hp hN
    have ha1' : 0 < charA1 p := ha1
    obtain ⟨hroots, hmult, -⟩ := MathlibExt.CubicHopf.roots_of_eq_mul ha1' hcrit
    obtain ⟨hk1, hk2⟩ := hopf_imitationRate hp hN hcrit ha0
    obtain ⟨hc1, hc2⟩ := hopf_cost hp hN hcrit hB
    obtain ⟨hw0, hw1⟩ := (interiorEquilibrium_mem_Ioo_iff hp).2 ⟨hN, hin1, hin2⟩
    have hin : 0 < interiorEquilibrium p 0 ∧ 0 < interiorEquilibrium p 1 ∧
        0 < interiorEquilibrium p 2 ∧ interiorEquilibrium p 2 < 1 := ⟨hE0, hE1, hw0, hw1⟩
    refine ⟨Real.sqrt_pos.2 ha1, ha2, fun z => ?_, ?_, hk1, hc1, fun hH => ⟨?_, ?_⟩⟩
    · rw [linCharpoly_interior hp hN.ne']
      exact hroots z
    · rw [linCharpoly_interior hp hN.ne']
      exact hmult
    · exact periodic_upgrade hin (q := fun κ => { p with k := κ }) hk
        (fun κ hκ => hp.with_k (by linarith [(abs_lt.1 hκ).1])) (hk2 hH)
    · have H := hc2 hH
      exact periodic_upgrade hin (q := fun c => { p with rc := c }) hrc
        (fun c hc => hp.with_rc (by linarith [(abs_lt.1 hc).1])) H

end Domains.Biology.Epidemiology.BreedingSiteControlGame
