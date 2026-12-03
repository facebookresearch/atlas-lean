/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import MathlibExt.Analysis.ODE.RungeKutta

/-!
# Runge–Kutta methods with a general Butcher tableau

The entries of a `ButcherTableau` are the matrix `a`, weights `b`, and independent nodes `c`.
`ButcherTableau.IsStageSolution` uses stage states, rather than their derivatives, as the
unknowns. `ButcherTableau.step` computes the update from a supplied tuple of stage states;
for an implicit tableau there need not be a solution, and different solutions can give
different updates.

Strictly lower-triangular tableaux are solved by forward substitution at any real step size.
`ButcherTableau.step_eq_rkStep` connects this case to the derivative-stage `RungeKutta` API
when the nodes are the row sums. That API does not encode independently chosen nodes.
`ButcherTableau.isStageSolution_autonomize_iff` and `ButcherTableau.step_autonomize` describe
how stage solutions and steps transform when time is adjoined to the state.

## References

* D. Kressner, *Advanced Numerical Analysis*, EPFL lecture notes, Chapter 3, Section 3.2
  (12 March 2015), Definition 3.7 and the tableaux that follow, equations (3.10)–(3.11),
  and the discussion of consistency and autonomization after Theorem 3.8. Section 3.5,
  pp. 42–43, describes diagonally implicit methods.
  <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.ODE.ImplicitRungeKutta

/-- A real Butcher tableau with `s` stages. No relation between the nodes and the matrix
is imposed. -/
structure ButcherTableau (s : ℕ) where
  /-- The stage coefficients, indexed by stage row and column. -/
  a : Matrix (Fin s) (Fin s) ℝ
  /-- The weights used in the state update. -/
  b : Fin s → ℝ
  /-- The nodes used to choose the evaluation times. -/
  c : Fin s → ℝ

/-- Adjoin the clock to a time-dependent field by giving the clock derivative `1`. -/
def autonomize {E : Type*} (f : ℝ → E → E) (z : ℝ × E) : ℝ × E := (1, f z.1 z.2)

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- An explicit tableau has zero entries on and above the diagonal. -/
def IsExplicit : Prop := ∀ i j : Fin s, i ≤ j → T.a i j = 0

/-- A tableau is implicit precisely when it is not explicit. -/
def IsImplicit : Prop := ¬ T.IsExplicit

/-- A diagonally implicit tableau is lower triangular but not strictly lower triangular. -/
def IsDiagonallyImplicit : Prop := T.IsImplicit ∧ T.a.IsLowerTriangular

/-- A fully implicit tableau is not lower triangular, which already rules out explicitness. -/
def IsFullyImplicit : Prop := ¬ T.a.IsLowerTriangular

/-- The nodes satisfy `c = A e`, where `e` is the vector of ones. -/
def HasRowSumNodes : Prop := ∀ i, T.c i = ∑ j, T.a i j

/-- The consistency condition `bᵀ e = 1`: the weights sum to one. -/
def IsConsistent : Prop := ∑ j, T.b j = 1

section Stages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ)

/-- The stage-state equations for a step of size `h` from `(t, y)` in the field `f`.
Each term in row `i` uses the time and state of its column stage `j`. -/
def IsStageSolution (g : Fin s → E) : Prop :=
  ∀ i, g i = y + h • ∑ j, T.a i j • f (t + T.c j * h) (g j)

/-- The state update associated with a stage solution `g`. The formula is defined on any tuple;
it is a Runge–Kutta step for tuples satisfying `IsStageSolution`. -/
noncomputable def step (g : Fin s → E) : E :=
  y + h • ∑ j, T.b j • f (t + T.c j * h) (g j)

/-- The partial stage-state tuple after `n` rows of forward substitution. Unfilled entries are
initialized to `y`. Row `n` only uses entries at indices less than `n`. -/
noncomputable def explicitStageRow : ℕ → Fin s → E
  | 0 => fun _ => y
  | n + 1 => fun i =>
      if i.val = n then
        y + h • ∑ j : Fin s, if j < i then
          T.a i j • f (t + T.c j * h) (explicitStageRow n j) else 0
      else explicitStageRow n i

/-- The stage-state tuple obtained by taking each entry at the row where it is computed. -/
noncomputable def explicitStages (i : Fin s) : E := T.explicitStageRow f t y h (i.val + 1) i

private theorem explicitStageRow_eq_explicitStages (n : ℕ) (i : Fin s) (hi : i.val < n) :
    T.explicitStageRow f t y h n i = T.explicitStages f t y h i := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
      by_cases heq : i.val = n
      · rw [explicitStages, heq]
      · simpa only [explicitStageRow, ite_eq_right heq] using ih (by omega)

private theorem sum_ite_lt_eq (hA : T.IsExplicit) (i : Fin s) (v : Fin s → E) :
    (∑ j : Fin s, if j < i then T.a i j • v j else 0) = ∑ j, T.a i j • v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji, hA i j (le_of_not_gt hji), zero_smul]

/-- Forward substitution solves the stage equations of a strictly lower-triangular tableau,
with no restrictions on `h`, the nodes, or the field. -/
theorem isStageSolution_explicitStages (hA : T.IsExplicit) :
    T.IsStageSolution f t y h (T.explicitStages f t y h) := by
  intro i
  change T.explicitStageRow f t y h (i.val + 1) i =
    y + h • ∑ j, T.a i j • f (t + T.c j * h) (T.explicitStages f t y h j)
  simp only [explicitStageRow]
  apply congrArg (fun v : E => y + h • v)
  calc
    _ = ∑ j : Fin s, if j < i then
          T.a i j • f (t + T.c j * h) (T.explicitStages f t y h j) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j < i
        · simp only [ite_eq_left hji, explicitStageRow_eq_explicitStages T f t y h i.val j hji]
        · simp only [ite_eq_right hji]
    _ = _ := sum_ite_lt_eq T hA i _

variable {f t y h} in
/-- Any two stage-state solutions for an explicit tableau coincide, even for independent nodes
and negative or zero steps. -/
theorem isStageSolution_unique (hA : T.IsExplicit) {g₁ g₂ : Fin s → E}
    (hg₁ : T.IsStageSolution f t y h g₁) (hg₂ : T.IsStageSolution f t y h g₂) : g₁ = g₂ := by
  have hprefix (n : ℕ) : ∀ i : Fin s, i.val < n → g₁ i = g₂ i := by
    induction n with
    | zero =>
        intro i hi
        exact (Nat.not_lt_zero _ hi).elim
    | succ n ih =>
        intro i hi
        by_cases hprev : i.val < n
        · exact ih i hprev
        · rw [hg₁ i, hg₂ i]
          apply congrArg (fun v : E => y + h • v)
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j < i
          · have hj : j.val < i.val := hji
            rw [ih j (by omega)]
          · simp only [hA i j (le_of_not_gt hji), zero_smul]
  funext i
  exact hprefix s i i.isLt

/-- Every explicit tableau has exactly one solution of the stage equations for every real step,
including when its nodes are not the row sums. -/
theorem existsUnique_isStageSolution (hA : T.IsExplicit) :
    ∃! g : Fin s → E, T.IsStageSolution f t y h g :=
  ⟨T.explicitStages f t y h, T.isStageSolution_explicitStages f t y h hA,
    fun _ hg => T.isStageSolution_unique hA hg
      (T.isStageSolution_explicitStages f t y h hA)⟩

end Stages

/-- The explicit Runge–Kutta method with the matrix and weights of an explicit tableau.
Its nodes are the row sums of the matrix. -/
def toExplicit (hA : T.IsExplicit) : RungeKutta.ExplicitRK s := ⟨T.a, T.b, hA⟩

section ExplicitComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ)

variable {f t y h} in
/-- For an explicit tableau whose nodes are the row sums, the update from a solution of the
stage equations equals one explicit Runge–Kutta step with the same matrix and weights. -/
theorem step_eq_rkStep (hA : T.IsExplicit) (hc : T.HasRowSumNodes) {g : Fin s → E}
    (hg : T.IsStageSolution f t y h g) :
    T.step f t y h g = RungeKutta.rkStep (T.toExplicit hA) f t y h := by
  let k := RungeKutta.stage (T.toExplicit hA) f t y h
  let G : Fin s → E := fun i => y + h • ∑ j, T.a i j • k j
  have hfield (j : Fin s) : f (t + T.c j * h) (G j) = k j := by
    have hc' : T.c j = (T.toExplicit hA).c j := hc j
    change f (t + T.c j * h) (y + h • ∑ i, T.a j i • k i) = k j
    rw [hc', ← sum_ite_lt_eq T hA j k]
    exact (RungeKutta.stage_eq (T.toExplicit hA) f t y h j).symm
  have hG : T.IsStageSolution f t y h G := by
    intro i
    change (y + h • ∑ j, T.a i j • k j) =
      y + h • ∑ j, T.a i j • f (t + T.c j * h) (G j)
    simp only [hfield]
  rw [T.isStageSolution_unique hA hg hG]
  change (y + h • ∑ j, T.b j • f (t + T.c j * h) (G j)) =
    y + h • ∑ j, T.b j • k j
  simp only [hfield]

end ExplicitComparison

section Autonomization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : ℝ → E → E) (t : ℝ) (y : E) (h : ℝ)

private theorem sum_smul_clock (a : Fin s → ℝ) (v : Fin s → E) :
    (∑ j, a j • ((1 : ℝ), v j)) = ((∑ j, a j), ∑ j, a j • v j) := by
  classical
  have aux (u : Finset (Fin s)) :
      u.sum (fun i => a i • ((1 : ℝ), v i)) = (u.sum a, u.sum fun i => a i • v i) := by
    induction u using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        rfl
    | @insert i u hi ih =>
        simp only [Finset.sum_insert hi, ih]
        change (a i * 1 + u.sum a, a i • v i + u.sum (fun j => a j • v j)) =
          (a i + u.sum a, a i • v i + u.sum (fun j => a j • v j))
        rw [mul_one]
  exact aux Finset.univ

private theorem add_smul_sum_autonomize (a : Fin s → ℝ) (G : Fin s → ℝ × E) :
    (t, y) + h • (∑ j, a j • autonomize f (G j)) =
      (t + (∑ j, a j) * h, y + h • ∑ j, a j • f (G j).1 (G j).2) := by
  simp only [autonomize]
  rw [sum_smul_clock]
  change (t + h * (∑ j, a j), y + h • ∑ j, a j • f (G j).1 (G j).2) = _
  rw [mul_comm h (∑ j, a j)]

/-- For row-sum nodes, an augmented tuple solves the autonomous stage equations exactly when
its clocks have the prescribed stage times and its states solve the original equations.
In particular, any original solution lifts by pairing it with those clocks. -/
theorem isStageSolution_autonomize_iff (hc : T.HasRowSumNodes) (G : Fin s → ℝ × E) :
    T.IsStageSolution (fun _ => autonomize f) t (t, y) h G ↔
      (∀ i, (G i).1 = t + T.c i * h) ∧ T.IsStageSolution f t y h (fun i => (G i).2) := by
  constructor
  · intro hG
    have hrows (i : Fin s) : G i =
        (t + (∑ j, T.a i j) * h, y + h • ∑ j, T.a i j • f (G j).1 (G j).2) :=
      (hG i).trans (add_smul_sum_autonomize f t y h (T.a i) G)
    have ht (i : Fin s) : (G i).1 = t + T.c i * h := by
      rw [hc i]
      exact congrArg Prod.fst (hrows i)
    refine ⟨ht, fun i => ?_⟩
    simpa only [ht] using congrArg Prod.snd (hrows i)
  · rintro ⟨ht, hg⟩ i
    change G i = (t, y) + h • ∑ j, T.a i j • autonomize f (G j)
    rw [add_smul_sum_autonomize, ← hc i]
    apply Prod.ext
    · exact ht i
    · simpa only [ht] using hg i

variable {f t y h} in
/-- On a solution of the augmented stage equations, a consistent tableau with row-sum nodes
advances the clock by `h` and gives the original Runge–Kutta update in the state component. -/
theorem step_autonomize (hc : T.HasRowSumNodes) (hb : T.IsConsistent) {G : Fin s → ℝ × E}
    (hG : T.IsStageSolution (fun _ => autonomize f) t (t, y) h G) :
    T.step (fun _ => autonomize f) t (t, y) h G =
      (t + h, T.step f t y h (fun i => (G i).2)) := by
  have ht := ((T.isStageSolution_autonomize_iff f t y h hc G).mp hG).1
  have hweights : (∑ j, T.b j) = 1 := hb
  change (t, y) + h • (∑ j, T.b j • autonomize f (G j)) =
    (t + h, y + h • ∑ j, T.b j • f (t + T.c j * h) (G j).2)
  rw [add_smul_sum_autonomize]
  simp only [hweights, one_mul, ht]

/-- The clock increment in the augmented update is the step size times the sum of the weights;
this calculation is independent of the stage states. -/
theorem fst_step_autonomize (G : Fin s → ℝ × E) :
    (T.step (fun _ => autonomize f) t (t, y) h G).1 = t + (∑ j, T.b j) * h :=
  congrArg Prod.fst (add_smul_sum_autonomize f t y h T.b G)

/-- At any nonzero step size, correctness of the clock update is equivalent to consistency. -/
theorem fst_step_autonomize_eq_iff (G : Fin s → ℝ × E) (hh : h ≠ 0) :
    (T.step (fun _ => autonomize f) t (t, y) h G).1 = t + h ↔ T.IsConsistent := by
  rw [T.fst_step_autonomize f t y h G]
  change (t + (∑ j, T.b j) * h = t + h) ↔ (∑ j, T.b j) = 1
  constructor
  · intro heq
    have hmul : (∑ j, T.b j) * h = h := add_left_cancel heq
    exact mul_right_cancel₀ hh (hmul.trans (one_mul h).symm)
  · intro hs
    rw [hs, one_mul]

end Autonomization

end ButcherTableau

/-- The one-stage implicit Euler tableau: matrix, weight, and node all equal to `1`. -/
def implicitEulerRK : ButcherTableau 1 where
  a := !![1]
  b := ![1]
  c := ![1]

/-- The one-stage implicit midpoint tableau, with coefficient and node `1 / 2` and weight `1`. -/
noncomputable def implicitMidpointRK : ButcherTableau 1 where
  a := !![1 / 2]
  b := ![1]
  c := ![1 / 2]

/-- The implicit trapezoidal tableau: the first row is zero, the second row and weights are
both `(1 / 2, 1 / 2)`, and the nodes are `0` and `1`. -/
noncomputable def implicitTrapezoidalRK : ButcherTableau 2 where
  a := !![0, 0; 1 / 2, 1 / 2]
  b := ![1 / 2, 1 / 2]
  c := ![0, 1]

end MathlibExt.Analysis.ODE.ImplicitRungeKutta
