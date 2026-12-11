/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Extremal counterexamples to Razborov's bound

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305, proof of
Theorem 1.2), suppose that some weighted fractional graph on `Fin n` violates
`h(e) ≤ t`, and that `n` is least. Among the weighted fractional graphs on `Fin n` with the same
edge density `e`, take one of least triangle density, then one with the most zero off-diagonal
entries, then one with the fewest entries strictly between `0` and `1`: an `Extremal`
configuration (`exists_extremal`). Its weights are all positive (`Extremal.pos`, Claim 2.3), and
it satisfies the Lagrange conditions (`Extremal.lagrange`, equations (12) and (13)).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset Filter Topology MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-- Weighted fractional graphs on `Fin n` with edge density `e`. -/
def Feasible (n : ℕ) (e : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  IsFractionalGraph A ∧ IsProbVec x ∧ edgeDensity A x = e

open Classical in
/-- The number of zero off-diagonal entries of a matrix. -/
noncomputable def zeroCount (A : Fin n → Fin n → ℝ) : ℕ :=
  #{p : Fin n × Fin n | p.1 ≠ p.2 ∧ A p.1 p.2 = 0}

open Classical in
/-- The number of entries of a matrix strictly between `0` and `1`. -/
noncomputable def fracCount (A : Fin n → Fin n → ℝ) : ℕ :=
  #{p : Fin n × Fin n | 0 < A p.1 p.2 ∧ A p.1 p.2 < 1}

/-- **Extremal counterexample.** A weighted fractional graph `(A, x)` on `Fin n` with edge
density `e` violating Razborov's bound, where `n` is least, `(A, x)` has the least triangle
density among the weighted fractional graphs on `Fin n` with edge density `e`, and among those
minimizers `A` has the most zero off-diagonal entries and then the fewest fractional entries. -/
structure Extremal (n : ℕ) (e : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop where
  feasible : Feasible n e A x
  lt : triangleDensity A x < razborovTriangleDensity e
  minimal_n : ∀ k < n, ∀ (B : Fin k → Fin k → ℝ) (y : Fin k → ℝ), IsFractionalGraph B →
    IsProbVec y → razborovTriangleDensity (edgeDensity B y) ≤ triangleDensity B y
  isMin : ∀ B y, Feasible n e B y → triangleDensity A x ≤ triangleDensity B y
  maxZero : ∀ B y, Feasible n e B y → triangleDensity B y = triangleDensity A x →
    zeroCount B ≤ zeroCount A
  minFrac : ∀ B y, Feasible n e B y → triangleDensity B y = triangleDensity A x →
    zeroCount B = zeroCount A → fracCount A ≤ fracCount B

/-- The feasible set is compact. -/
private theorem isCompact_feasible (n : ℕ) (e : ℝ) :
    IsCompact {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | Feasible n e p.1 p.2} := by
  have hsub : {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | Feasible n e p.1 p.2} ⊆
      Set.Icc 0 1 := by
    rintro ⟨B, y⟩ ⟨hB, hy, -⟩
    refine ⟨⟨fun i j => hB.nonneg i j, fun i => hy.nonneg i⟩, fun i j => hB.le_one i j,
      fun i => ?_⟩
    calc y i = ∑ j ∈ {i}, y j := by simp
      _ ≤ ∑ j, y j := Finset.sum_le_sum_of_subset_of_nonneg (by simp)
          (fun j _ _ => hy.nonneg j)
      _ = 1 := hy.sum_eq_one
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have hset : {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | Feasible n e p.1 p.2} =
      (⋂ i, {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | p.1 i i = 0}) ∩
      (⋂ i, ⋂ j, {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | p.1 i j = p.1 j i}) ∩
      (⋂ i, ⋂ j, {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.1 i j}) ∩
      (⋂ i, ⋂ j, {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | p.1 i j ≤ 1}) ∩
      (⋂ i, {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.2 i}) ∩
      {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | ∑ i, p.2 i = 1} ∩
      {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) | edgeDensity p.1 p.2 = e} := by
    ext ⟨B, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Feasible]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7⟩
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7⟩
  rw [hset]
  refine ((((((isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_eq (by unfold edgeDensity; fun_prop) (by fun_prop))

/-- A least counterexample yields an extremal one. -/
theorem exists_extremal
    (ih : ∀ k < n, ∀ (B : Fin k → Fin k → ℝ) (y : Fin k → ℝ), IsFractionalGraph B →
      IsProbVec y → razborovTriangleDensity (edgeDensity B y) ≤ triangleDensity B y)
    {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (hA : IsFractionalGraph A) (hx : IsProbVec x)
    (hlt : triangleDensity A x < razborovTriangleDensity (edgeDensity A x)) :
    ∃ B y, Extremal n (edgeDensity A x) B y := by
  have hAx : (A, x) ∈ {p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) |
      Feasible n (edgeDensity A x) p.1 p.2} := ⟨hA, hx, rfl⟩
  have hcont : Continuous fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      triangleDensity p.1 p.2 := by
    unfold triangleDensity; fun_prop
  obtain ⟨p₀, hp₀, hmin⟩ :=
    (isCompact_feasible n (edgeDensity A x)).exists_isMinOn ⟨_, hAx⟩ hcont.continuousOn
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = sSup {k : ℕ | ∃ B y, Feasible n (edgeDensity A x) B y ∧
      triangleDensity B y = triangleDensity p₀.1 p₀.2 ∧ zeroCount B = k} := ⟨_, rfl⟩
  have hZbdd : BddAbove {k : ℕ | ∃ B y, Feasible n (edgeDensity A x) B y ∧
      triangleDensity B y = triangleDensity p₀.1 p₀.2 ∧ zeroCount B = k} := by
    refine ⟨Fintype.card (Fin n × Fin n), ?_⟩
    rintro k ⟨B, y, -, -, rfl⟩
    exact Finset.card_le_univ _
  obtain ⟨B₁, y₁, hB₁, hT₁, hZ₁⟩ := Nat.sSup_mem (s := {k : ℕ | ∃ B y,
      Feasible n (edgeDensity A x) B y ∧ triangleDensity B y = triangleDensity p₀.1 p₀.2 ∧
      zeroCount B = k}) ⟨_, p₀.1, p₀.2, hp₀, rfl, rfl⟩ hZbdd
  obtain ⟨B, y, hBy, hT, hZB, hF⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ B y,
      Feasible n (edgeDensity A x) B y ∧ triangleDensity B y = triangleDensity p₀.1 p₀.2 ∧
      zeroCount B = Z ∧ fracCount B = k}) ⟨_, B₁, y₁, hB₁, hT₁, hZ₁.trans hZ.symm, rfl⟩
  refine ⟨B, y, hBy, ?_, ih, ?_, ?_, ?_⟩
  · rw [hT]
    exact (isMinOn_iff.mp hmin _ hAx).trans_lt hlt
  · intro B' y' hBy'
    rw [hT]
    exact isMinOn_iff.mp hmin (B', y') hBy'
  · intro B' y' hBy' hT'
    rw [hZB, hZ]
    exact le_csSup hZbdd ⟨B', y', hBy', hT'.trans hT, rfl⟩
  · intro B' y' hBy' hT' hZ'
    rw [hF]
    exact Nat.sInf_le ⟨B', y', hBy', hT'.trans hT, hZ'.trans hZB, rfl⟩

/-- A probability vector lives on a nonempty index type. -/
private theorem IsProbVec.pos_card {x : Fin n → ℝ} (hx : IsProbVec x) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simpa using hx.sum_eq_one
  · exact h

/-- **Claim 2.3.** The weights of an extremal configuration are positive. -/
theorem Extremal.pos {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (h : Extremal n e A x)
    (i : Fin n) : 0 < x i := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  refine (hx.nonneg i).lt_of_ne fun hxi => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hx.pos_card; omega⟩
  have := h.minimal_n k k.lt_succ_self _ _ (hA.succAbove i) (hx.succAbove hxi.symm)
  rw [edgeDensity_succAbove A hxi.symm, triangleDensity_succAbove A hxi.symm, hE] at this
  exact (h.lt.trans_le this).false

/-! ### The Lagrange conditions -/

/-- If `0 ≤ s (a + g s)` for all `s` near `0`, where `g s → 0`, then `a = 0`. -/
private theorem first_order {a : ℝ} {g : ℝ → ℝ} (hg : Tendsto g (𝓝 0) (𝓝 0))
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ s * (a + g s)) : a = 0 := by
  by_contra ha
  have hg' : ∀ᶠ s in 𝓝 (0 : ℝ), |g s| < |a| := by
    have := Metric.tendsto_nhds.mp hg |a| (abs_pos.mpr ha)
    simpa [Real.dist_eq] using this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h.and hg')
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · obtain ⟨h1, h2⟩ := hball (y := ε / 2) (by rw [Real.dist_eq]; rw [abs_of_pos] <;> linarith)
    rw [abs_lt, abs_of_neg ha'] at h2
    nlinarith
  · obtain ⟨h1, h2⟩ := hball (y := -(ε / 2)) (by rw [Real.dist_eq]; rw [abs_of_neg] <;> linarith)
    rw [abs_lt, abs_of_pos ha'] at h2
    nlinarith

private theorem degree_smul (A : Fin n → Fin n → ℝ) (s : ℝ) (Δ : Fin n → ℝ) (i : Fin n) :
    degree A (s • Δ) i = s * degree A Δ i := by
  simp only [degree, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem codegree_smul (A : Fin n → Fin n → ℝ) (s : ℝ) (Δ : Fin n → ℝ) (i j : Fin n) :
    codegree A (s • Δ) i j = s * codegree A Δ i j := by
  simp only [codegree, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem codegree_add (A : Fin n → Fin n → ℝ) (x Δ : Fin n → ℝ) (i j : Fin n) :
    codegree A (x + Δ) i j = codegree A x i j + codegree A Δ i j := by
  simp only [codegree, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem edgeDensity_smul_right (A : Fin n → Fin n → ℝ) (s : ℝ) (Δ : Fin n → ℝ) :
    edgeDensity A (s • Δ) = s ^ 2 * edgeDensity A Δ := by
  simp only [edgeDensity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem triDegree_smul_right (A : Fin n → Fin n → ℝ) (s : ℝ) (Δ : Fin n → ℝ)
    (i : Fin n) : triDegree A (s • Δ) i = s ^ 2 * triDegree A Δ i := by
  simp only [triDegree, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem triangleDensity_smul_right (A : Fin n → Fin n → ℝ) (s : ℝ) (Δ : Fin n → ℝ) :
    triangleDensity A (s • Δ) = s ^ 3 * triangleDensity A Δ := by
  simp only [triangleDensity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The edge density along a line of weights. -/
private theorem edgeDensity_add_smul {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) (s : ℝ) :
    edgeDensity A (x + s • Δ) = edgeDensity A x + s * (2 * ∑ i, Δ i * degree A x i) +
      s ^ 2 * edgeDensity A Δ := by
  rw [edgeDensity_add hA, edgeDensity_smul_right]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The triangle density along a line of weights. -/
private theorem triangleDensity_add_smul {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) (s : ℝ) :
    triangleDensity A (x + s • Δ) = triangleDensity A x +
      s * (3 * ∑ i, Δ i * triDegree A x i) + s ^ 2 * (3 * ∑ i, x i * triDegree A Δ i) +
      s ^ 3 * triangleDensity A Δ := by
  rw [triangleDensity_add hA, triangleDensity_smul_right]
  simp only [triDegree_smul_right, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) rfl
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-- Moving unit weight from `j` to `i`. -/
private noncomputable def moveVec (i j : Fin n) : Fin n → ℝ := Pi.single i 1 - Pi.single j 1

private theorem sum_moveVec (i j : Fin n) : ∑ k, moveVec i j k = 0 := by
  simp [moveVec, Finset.sum_sub_distrib]

private theorem sum_moveVec_mul (i j : Fin n) (v : Fin n → ℝ) :
    ∑ k, moveVec i j k * v k = v i - v j := by
  simp [moveVec, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

private theorem edgeDensity_moveVec (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    edgeDensity A (moveVec i j) = A i i - A i j - A j i + A j j := by
  simp only [edgeDensity, moveVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp [Pi.single_apply]
  ring

private theorem eventually_pos_add_smul {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (Δ : Fin n → ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, 0 < (x + s • Δ) i := by
  refine Filter.eventually_all.mpr fun i => ?_
  have hc : ContinuousAt (fun s : ℝ => (x + s • Δ) i) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  exact continuousAt_const.eventually_lt hc (by simpa using hx i)

private theorem isProbVec_add_smul {x Δ : Fin n → ℝ} (hx : IsProbVec x) (hΔ : ∑ i, Δ i = 0)
    {s : ℝ} (hs : ∀ i, 0 < (x + s • Δ) i) : IsProbVec (x + s • Δ) where
  nonneg i := (hs i).le
  sum_eq_one := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hΔ, hx.sum_eq_one]

private theorem IsFractionalGraph.ne_of_frac {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    {p q : Fin n} (h : 0 < A p q) : p ≠ q := by
  rintro rfl
  rw [hA.diag] at h
  exact lt_irrefl _ h


/-- Moving weight between two vertices, compensated in a fractional entry, is first-order
neutral: `triDegree - 2 c degree` is constant, where `c` is the codegree of a fractional pair. -/
private theorem Extremal.triDegree_sub_of_frac {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) {p q : Fin n} (hpq0 : 0 < A p q) (hpq1 : A p q < 1) (i j : Fin n) :
    triDegree A x i - 2 * codegree A x p q * degree A x i =
      triDegree A x j - 2 * codegree A x p q * degree A x j := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have hpq := hA.ne_of_frac hpq0
  obtain ⟨Δ, rfl⟩ : ∃ Δ, Δ = moveVec i j := ⟨_, rfl⟩
  obtain ⟨dD, hdD⟩ : ∃ v, v = ∑ k, moveVec i j k * degree A x k := ⟨_, rfl⟩
  obtain ⟨dT, hdT⟩ : ∃ v, v = ∑ k, moveVec i j k * triDegree A x k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ v, v = codegree A x p q := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ v, v = ∑ k, x k * triDegree A (moveVec i j) k := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ v, v = edgeDensity A (moveVec i j) := ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ v, v = codegree A (moveVec i j) p q := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ v, v = triangleDensity A (moveVec i j) := ⟨_, rfl⟩
  obtain ⟨Δp, hΔp⟩ : ∃ v, v = moveVec i j p := ⟨_, rfl⟩
  obtain ⟨Δq, hΔq⟩ : ∃ v, v = moveVec i j q := ⟨_, rfl⟩
  have hxp := h.pos p
  have hxq := h.pos q
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ → ℝ, b = fun s => A p q -
      (s * (2 * dD) + s ^ 2 * K3) / (2 * ((x p + s * Δp) * (x q + s * Δq))) := ⟨_, rfl⟩
  have hb : Tendsto b (𝓝 0) (𝓝 (A p q)) := by
    have hc : ContinuousAt b 0 := by
      have h0 : 2 * ((x p + 0 * Δp) * (x q + 0 * Δq)) ≠ 0 := by
        simp only [zero_mul, add_zero]; positivity
      rw [hb_def]
      fun_prop (disch := exact h0)
    simpa [hb_def] using hc.tendsto
  have hg : Tendsto (fun s : ℝ => s * (3 * K1 - 6 * dD * K4 - 3 * K3 * c) +
      s ^ 2 * (K2 - 3 * K3 * K4)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun s : ℝ => s * (3 * K1 - 6 * dD * K4 - 3 * K3 * c) +
      s ^ 2 * (K2 - 3 * K3 * K4)) := by fun_prop
    simpa using this.tendsto 0
  have key := first_order (a := 3 * dT - 6 * dD * c) hg <| by
    filter_upwards [eventually_pos_add_smul h.pos (moveVec i j),
      hb.eventually (Ioo_mem_nhds hpq0 hpq1)] with s hs hbs
    have hy := isProbVec_add_smul hx (sum_moveVec i j) hs
    have hsp : (x + s • moveVec i j) p = x p + s * Δp := by simp [hΔp]
    have hsq : (x + s • moveVec i j) q = x q + s * Δq := by simp [hΔq]
    have hp' := hs p
    have hq' := hs q
    rw [hsp] at hp'
    rw [hsq] at hq'
    have hbD : (b s - A p q) * ((x p + s * Δp) * (x q + s * Δq)) =
        -((s * (2 * dD) + s ^ 2 * K3) / 2) := by
      rw [hb_def]; field_simp; ring
    have hfeas : Feasible n e (setPair A p q (b s)) (x + s • moveVec i j) := by
      refine ⟨hA.setPair hpq hbs.1.le hbs.2.le, hy, ?_⟩
      rw [edgeDensity_setPair hA hpq, edgeDensity_add_smul hA.symm, ← hE, hsp, hsq, ← hdD,
        ← hK3]
      linear_combination 2 * hbD
    have hmin := h.isMin _ _ hfeas
    rw [triangleDensity_setPair hA hpq, triangleDensity_add_smul hA.symm, codegree_add,
      codegree_smul, hsp, hsq, ← hdT, ← hc, ← hK1, ← hK2, ← hK4] at hmin
    linear_combination hmin + 6 * (c + s * K4) * hbD
  have h1 : dT = triDegree A x i - triDegree A x j := hdT.trans (sum_moveVec_mul i j _)
  have h2 : dD = degree A x i - degree A x j := hdD.trans (sum_moveVec_mul i j _)
  rw [h1, h2, hc] at key
  linear_combination key / 3

private theorem setPair_self {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i) (p q : Fin n) :
    setPair A p q (A p q) = A := by
  funext i j
  unfold setPair
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hA _ _
  · rfl

private theorem setPair_apply_of_not {A : Fin n → Fin n → ℝ} {p q i j : Fin n} {b : ℝ}
    (h : ¬((i = p ∧ j = q) ∨ (i = q ∧ j = p))) : setPair A p q b i j = A i j := ite_eq_right h

private theorem continuous_setPair_apply (A : Fin n → Fin n → ℝ) (p q i j : Fin n) (a c : ℝ) :
    Continuous fun s : ℝ => setPair A p q (a + s * c) i j := by
  by_cases h : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
  · simp only [setPair, h, ite_true]; fun_prop
  · simp only [setPair, h, ite_false]; fun_prop

private theorem continuous_codegree_setPair (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (p q i j : Fin n) (a c : ℝ) :
    Continuous fun s : ℝ => codegree (setPair A p q (a + s * c)) x i j := by
  unfold codegree
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((continuous_setPair_apply A p q i k a c).mul
    (continuous_setPair_apply A p q j k a c)).mul continuous_const

private theorem codegree_comm (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    codegree A x i j = codegree A x j i := by
  unfold codegree
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Shifting edge weight between two fractional pairs is first-order neutral, so all fractional
pairs have the same codegree. -/
private theorem Extremal.codegree_eq_of_frac {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) {p q p' q' : Fin n} (h0 : 0 < A p q) (h1 : A p q < 1)
    (h0' : 0 < A p' q') (h1' : A p' q' < 1) : codegree A x p' q' = codegree A x p q := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have hpq := hA.ne_of_frac h0
  have hpq' := hA.ne_of_frac h0'
  by_cases hsame : (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)
  · rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact codegree_comm A x _ _
  have hxp := h.pos p
  have hxq := h.pos q
  have hxp' := h.pos p'
  have hxq' := h.pos q'
  obtain ⟨c, hc⟩ : ∃ v, v = codegree A x p q := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ v, v = codegree A x p' q' := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ v : ℝ, v = (x p * x q)⁻¹ := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ v : ℝ, v = -(x p' * x q')⁻¹ := ⟨_, rfl⟩
  have hu1 : u * (x p * x q) = 1 := by rw [hu]; field_simp
  have hu1' : u' * (x p' * x q') = -1 := by rw [hu']; field_simp
  have hev : ∀ (a w : ℝ), 0 < a → a < 1 → ∀ᶠ s in 𝓝 (0 : ℝ), 0 < a + s * w ∧ a + s * w < 1 := by
    intro a w ha0 ha1
    have : Tendsto (fun s : ℝ => a + s * w) (𝓝 0) (𝓝 a) := by
      have hc : Continuous (fun s : ℝ => a + s * w) := by fun_prop
      simpa using hc.tendsto 0
    exact this.eventually (Ioo_mem_nhds ha0 ha1)
  have hg : Tendsto (fun s : ℝ => -6 * (codegree (setPair A p q (A p q + s * u)) x p' q' - c'))
      (𝓝 0) (𝓝 0) := by
    have hcont := continuous_codegree_setPair A x p q p' q' (A p q) u
    have := ((hcont.tendsto 0).sub_const c').const_mul (-6)
    simpa [setPair_self hA.symm, hc'] using this
  have key := first_order (a := 6 * c - 6 * c') hg <| by
    filter_upwards [hev _ u h0 h1, hev _ u' h0' h1'] with s hs hs'
    have hA1 := hA.setPair hpq hs.1.le hs.2.le
    have hA2 := hA1.setPair hpq' hs'.1.le hs'.2.le
    have hA1pq : setPair A p q (A p q + s * u) p' q' = A p' q' := setPair_apply_of_not hsame
    have hfeas : Feasible n e
        (setPair (setPair A p q (A p q + s * u)) p' q' (A p' q' + s * u')) x := by
      refine ⟨hA2, hx, ?_⟩
      rw [edgeDensity_setPair hA1 hpq', edgeDensity_setPair hA hpq, hA1pq, ← hE]
      linear_combination 2 * s * hu1 + 2 * s * hu1'
    have hmin := h.isMin _ _ hfeas
    rw [triangleDensity_setPair hA1 hpq', triangleDensity_setPair hA hpq, hA1pq, ← hc] at hmin
    linear_combination hmin + 6 * s * c * hu1 +
      6 * s * codegree (setPair A p q (A p q + s * u)) x p' q' * hu1'
  rw [← hc, ← hc']
  linarith

private theorem hasDerivAt_cubic (a b c d : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * b + s ^ 2 * c + s ^ 3 * d) b 0 := by
  have := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)).add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const d)
  convert this using 1
  · rfl
  · simp

/-- The derivative of a smooth function along a line on which it is a cubic polynomial. -/
private theorem fderiv_apply_eq_of_line {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x v : Fin n → ℝ) {a b c d : ℝ}
    (hline : ∀ s : ℝ, f (x + s • v) = a + s * b + s ^ 2 * c + s ^ 3 * d) :
    fderiv ℝ f x v = b := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 :=
    ((hf.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [funext hline] at h1
  exact h1.unique (hasDerivAt_cubic a b c d)

private theorem hasStrictFDerivAt_of_contDiff {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Fin n → ℝ) : HasStrictFDerivAt f (fderiv ℝ f x) x :=
  hf.contDiffAt.hasStrictFDerivAt ((hf.differentiable one_ne_zero) x).hasFDerivAt one_ne_zero

private theorem sum_single_mul (i : Fin n) (w : Fin n → ℝ) :
    ∑ k, (Pi.single i 1 : Fin n → ℝ) k * w k = w i := by
  simp [Pi.single_apply]

/-- **Fritz John conditions** for the weights of an extremal configuration, with the matrix
fixed. -/
private theorem Extremal.exists_multipliers {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) :
    ∃ Λ₀ Λ₁ Λ₂ : ℝ, (Λ₀ ≠ 0 ∨ Λ₁ ≠ 0 ∨ Λ₂ ≠ 0) ∧
      ∀ i, Λ₁ + Λ₂ * (2 * degree A x i) + Λ₀ * (3 * triDegree A x i) = 0 := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have hS : ContDiff ℝ 1 fun y : Fin n → ℝ => ∑ i, y i := by fun_prop
  have hEd : ContDiff ℝ 1 fun y : Fin n → ℝ => edgeDensity A y := by
    unfold edgeDensity; fun_prop
  have hT : ContDiff ℝ 1 fun y : Fin n → ℝ => triangleDensity A y := by
    unfold triangleDensity; fun_prop
  set f : Fin 2 → (Fin n → ℝ) → ℝ := ![fun y => ∑ i, y i, fun y => edgeDensity A y] with hf
  have hfd : ∀ k, ContDiff ℝ 1 (f k) := by
    intro k; fin_cases k
    · exact hS
    · exact hEd
  have hextr : IsLocalExtrOn (fun y => triangleDensity A y) {y | ∀ k, f k y = f k x} x := by
    refine Or.inl ?_
    have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i := Filter.eventually_all.mpr fun i =>
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt (h.pos i)
    refine eventually_nhdsWithin_iff.mpr (hpos.mono fun y hy hyS => ?_)
    have h0 : ∑ i, y i = ∑ i, x i := hyS 0
    have h1 : edgeDensity A y = edgeDensity A x := hyS 1
    exact h.isMin A y ⟨hA, ⟨fun i => (hy i).le, h0.trans hx.sum_eq_one⟩, h1.trans hE⟩
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt
    (fun k => hasStrictFDerivAt_of_contDiff (hfd k) x) (hasStrictFDerivAt_of_contDiff hT x)
  refine ⟨Λ₀, Λ 0, Λ 1, ?_, fun i => ?_⟩
  · by_contra hcon
    simp only [not_or, not_not] at hcon
    apply hne
    refine Prod.ext (funext fun k => ?_) hcon.1
    fin_cases k
    · exact hcon.2.1
    · exact hcon.2.2
  · have := congrArg (fun L => L (Pi.single i 1)) hsum
    simp only [Fin.sum_univ_two, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply] at this
    have e0 : fderiv ℝ (f 0) x (Pi.single i 1) = 1 := by
      refine fderiv_apply_eq_of_line (hfd 0) x _ (a := 1) (c := 0) (d := 0) fun s => ?_
      simp [hf, Finset.sum_add_distrib, ← Finset.mul_sum, hx.sum_eq_one]
    have e1 : fderiv ℝ (f 1) x (Pi.single i 1) = 2 * degree A x i := by
      refine fderiv_apply_eq_of_line (hfd 1) x _ (a := edgeDensity A x)
        (c := edgeDensity A (Pi.single i 1)) (d := 0) fun s => ?_
      simp only [hf, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [edgeDensity_add_smul hA.symm, sum_single_mul]
      ring
    have e2 : fderiv ℝ (fun y => triangleDensity A y) x (Pi.single i 1) =
        3 * triDegree A x i := by
      refine fderiv_apply_eq_of_line hT x _ (a := triangleDensity A x)
        (c := 3 * ∑ k, x k * triDegree A (Pi.single i 1) k)
        (d := triangleDensity A (Pi.single i 1)) fun s => ?_
      rw [triangleDensity_add_smul hA.symm, sum_single_mul]
    rw [e0, e1, e2] at this
    linarith

/-- With constant degrees and a zero off-diagonal entry, moving weight between two vertices and
compensating the loss of edge density in the zero entry shows that `triDegree` is constant. -/
private theorem Extremal.triDegree_eq_of_degree_eq {e : ℝ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (h : Extremal n e A x) (hdeg : ∀ i j, degree A x i = degree A x j)
    {r t : Fin n} (hrt : r ≠ t) (hz : A r t = 0) (p q : Fin n) :
    triDegree A x p = triDegree A x q := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  obtain ⟨dT, hdT⟩ : ∃ v, v = ∑ k, moveVec p q k * triDegree A x k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ v, v = codegree A x r t := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ v, v = ∑ k, x k * triDegree A (moveVec p q) k := ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ v, v = codegree A (moveVec p q) r t := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ v, v = triangleDensity A (moveVec p q) := ⟨_, rfl⟩
  obtain ⟨Δr, hΔr⟩ : ∃ v, v = moveVec p q r := ⟨_, rfl⟩
  obtain ⟨Δt, hΔt⟩ : ∃ v, v = moveVec p q t := ⟨_, rfl⟩
  have hxr := h.pos r
  have hxt := h.pos t
  have hdD : ∑ k, moveVec p q k * degree A x k = 0 := by
    rw [sum_moveVec_mul, hdeg p q, sub_self]
  have hK3 : edgeDensity A (moveVec p q) = -2 * A p q := by
    rw [edgeDensity_moveVec, hA.diag, hA.diag, hA.symm q p]; ring
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ → ℝ,
      δ = fun s => s ^ 2 * A p q / ((x r + s * Δr) * (x t + s * Δt)) := ⟨_, rfl⟩
  have hδ : Tendsto δ (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt δ 0 := by
      have h0 : (x r + 0 * Δr) * (x t + 0 * Δt) ≠ 0 := by
        simp only [zero_mul, add_zero]; positivity
      rw [hδ_def]
      fun_prop (disch := exact h0)
    simpa [hδ_def] using hc.tendsto
  have hg : Tendsto (fun s : ℝ => s * (3 * K1 + 6 * A p q * c) + s ^ 2 * (K2 + 6 * A p q * K4))
      (𝓝 0) (𝓝 0) := by
    have : Continuous (fun s : ℝ => s * (3 * K1 + 6 * A p q * c) +
      s ^ 2 * (K2 + 6 * A p q * K4)) := by fun_prop
    simpa using this.tendsto 0
  have key := first_order (a := 3 * dT) hg <| by
    filter_upwards [eventually_pos_add_smul h.pos (moveVec p q),
      hδ.eventually (gt_mem_nhds one_pos)] with s hs hδ1
    have hy := isProbVec_add_smul hx (sum_moveVec p q) hs
    have hsr : (x + s • moveVec p q) r = x r + s * Δr := by simp [hΔr]
    have hst : (x + s • moveVec p q) t = x t + s * Δt := by simp [hΔt]
    have hr' := hs r
    have ht' := hs t
    rw [hsr] at hr'
    rw [hst] at ht'
    have hδ0 : 0 ≤ δ s := by
      rw [hδ_def]; have := hA.nonneg p q; positivity
    have hδD : δ s * ((x r + s * Δr) * (x t + s * Δt)) = s ^ 2 * A p q := by
      rw [hδ_def]; field_simp
    have hfeas : Feasible n e (setPair A r t (δ s)) (x + s • moveVec p q) := by
      refine ⟨hA.setPair hrt hδ0 hδ1.le, hy, ?_⟩
      rw [edgeDensity_setPair hA hrt, edgeDensity_add_smul hA.symm, ← hE, hsr, hst, hdD, hK3,
        hz]
      linear_combination 2 * hδD
    have hmin := h.isMin _ _ hfeas
    rw [triangleDensity_setPair hA hrt, triangleDensity_add_smul hA.symm, codegree_add,
      codegree_smul, hsr, hst, hz, ← hdT, ← hc, ← hK1, ← hK2, ← hK4] at hmin
    linear_combination hmin + 6 * (c + s * K4) * hδD
  rw [hdT, sum_moveVec_mul] at key
  linarith

/-- In a complete graph with constant degrees, `triDegree` is constant. -/
private theorem triDegree_eq_of_complete {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hA : IsFractionalGraph A) (hx : IsProbVec x) (hall : ∀ i j, i ≠ j → A i j = 1)
    (hdeg : ∀ i j, degree A x i = degree A x j) (p q : Fin n) :
    triDegree A x p = triDegree A x q := by
  have hAc : A = completeGraph := by
    funext i j
    by_cases hij : i = j
    · subst hij; simp [completeGraph, hA.diag]
    · simp [completeGraph, hij, hall i j hij]
  have hdeg' : ∀ i, degree A x i = 1 - x i := by
    intro i
    rw [hAc, ← hx.sum_eq_one, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      add_sub_cancel_right]
    simp only [degree, completeGraph, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext j
    simp [eq_comm]
  have hxpq : x p = x q := by
    have := hdeg p q
    rw [hdeg' p, hdeg' q] at this
    linarith
  set σ : Equiv.Perm (Fin n) := Equiv.swap p q
  have hAσ : ∀ a b, A (σ a) (σ b) = A a b := by
    intro a b
    simp [hAc, completeGraph, σ.injective.eq_iff]
  have hxσ : ∀ a, x (σ a) = x a := by
    intro a
    rcases eq_or_ne a p with rfl | hap
    · simp [σ, hxpq]
    rcases eq_or_ne a q with rfl | haq
    · simp [σ, hxpq]
    · simp [σ, Equiv.swap_apply_of_ne_of_ne hap haq]
  calc triDegree A x p
      = ∑ j, ∑ k, A (σ p) (σ j) * A (σ j) (σ k) * A (σ p) (σ k) * x (σ j) * x (σ k) := by
        simp only [hAσ, hxσ]; rfl
    _ = triDegree A x (σ p) := by
        unfold triDegree
        rw [← Equiv.sum_comp σ (fun j => ∑ k, A (σ p) j * A j k * A (σ p) k * x j * x k)]
        exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp σ
          (fun k => A (σ p) (σ j) * A (σ j) k * A (σ p) k * x (σ j) * x k)
    _ = triDegree A x q := by simp [σ]

/-- **Lagrange conditions** (Nikiforov's equations (12) and (13)). -/
theorem Extremal.lagrange {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) :
    ∃ l m : ℝ, (∀ i, triDegree A x i = 2 * l * degree A x i + m) ∧
      ∀ i j, 0 < A i j → A i j < 1 → codegree A x i j = l := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  by_cases hF : ∃ p q, 0 < A p q ∧ A p q < 1
  · obtain ⟨p, q, hpq0, hpq1⟩ := hF
    refine ⟨codegree A x p q, triDegree A x p - 2 * codegree A x p q * degree A x p,
      fun i => ?_, fun i j hij0 hij1 => h.codegree_eq_of_frac hpq0 hpq1 hij0 hij1⟩
    linear_combination h.triDegree_sub_of_frac hpq0 hpq1 i p
  have hF' : ∀ i j, ¬(0 < A i j ∧ A i j < 1) := fun i j hij => hF ⟨i, j, hij⟩
  suffices h12 : ∃ l m : ℝ, ∀ i, triDegree A x i = 2 * l * degree A x i + m by
    obtain ⟨l, m, hlm⟩ := h12
    exact ⟨l, m, hlm, fun i j hij0 hij1 => absurd ⟨hij0, hij1⟩ (hF' i j)⟩
  have i₀ : Fin n := ⟨0, hx.pos_card⟩
  obtain ⟨Λ₀, Λ₁, Λ₂, hne, hΛ⟩ := h.exists_multipliers
  by_cases h0 : Λ₀ = 0
  · subst h0
    have h2 : Λ₂ ≠ 0 := by
      rintro rfl
      have := hΛ i₀
      simp only [zero_mul, add_zero] at this
      rcases hne with h | h | h
      exacts [h rfl, h this, h rfl]
    have hdeg : ∀ i j, degree A x i = degree A x j := by
      intro i j
      have hi := hΛ i
      have hj := hΛ j
      have : Λ₂ * (degree A x i - degree A x j) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · linarith
    refine ⟨0, triDegree A x i₀, fun i => ?_⟩
    simp only [mul_zero, zero_mul, zero_add]
    by_cases hz : ∃ r t, r ≠ t ∧ A r t = 0
    · obtain ⟨r, t, hrt, hz⟩ := hz
      exact h.triDegree_eq_of_degree_eq hdeg hrt hz i i₀
    · refine triDegree_eq_of_complete hA hx (fun a b hab => ?_) hdeg i i₀
      rcases (hA.nonneg a b).eq_or_lt with h' | h'
      · exact absurd ⟨a, b, hab, h'.symm⟩ hz
      rcases (hA.le_one a b).eq_or_lt with h'' | h''
      · exact h''
      · exact absurd ⟨h', h''⟩ (hF' a b)
  · refine ⟨-Λ₂ / (3 * Λ₀), -Λ₁ / (3 * Λ₀), fun i => ?_⟩
    have := hΛ i
    field_simp
    linarith

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
