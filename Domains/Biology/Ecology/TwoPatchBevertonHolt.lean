/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BevertonHoltCushingHenson
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-patch Beverton–Holt model with symmetric dispersal

Grumbach, Reurik, Segura, Franco and Hilker (2023) couple two patches `A` and `B`, each with
Beverton–Holt growth `f_i(N) = r_i N / (1 + ξ_i N)`, `ξ_i = (r_i - 1) / K_i`, for growth factors
`r_i > 1` and carrying capacities `K_i > 0`. Growth precedes dispersal, and a fraction
`δ ∈ [0, 1]` of each patch moves to the other: the populations `(N_A, N_B)` become
`((1 - δ) f_A(N_A) + δ f_B(N_B), (1 - δ) f_B(N_B) + δ f_A(N_A))` (`step`). Here
`f_i = r_i K_i N / (K_i + (r_i - 1) N)` is `BevertonHoltCushingHenson.bevertonHolt r_i K_i`, the
same map (`bevertonHolt_eq_div`).

## Main definitions

* `Params`: growth factors `r_A, r_B > 1` and carrying capacities `K_A, K_B > 0`.
* `step p δ`: the two-patch map, for every real `δ`.

## Main results

* `bevertonHolt_eq_div`, `bevertonHolt_eq_self_iff`: the source's form `r N / (1 + ξ N)` of the
  Beverton–Holt map, and its unique positive fixed point `K`.
* `step_special`: isolated patches at `δ = 0`, equal patches after one step at `δ = 1/2`, and
  exchanged populations at `δ = 1`.
* `existsUnique_fixedPoint`: for every `δ ∈ [0, 1]`, the map has exactly one fixed point with
  both coordinates positive (the source's Lemma 1).
* `tendsto_fixedPoint`: that fixed point attracts every orbit from `(0, ∞)²`, and, for
  `0 < δ < 1`, every orbit from `[0, ∞)² \ {(0, 0)}` (the source's Lemma 1).
* `endpoint_orbits`: at `δ = 0` and `δ = 1` the orbit from `(K_A, 0)` stays on the axes and
  converges to no point with positive second coordinate.
* `fixedPoint_eq_of_capacity_eq`: for `K_A = K_B` the positive fixed point is `(K_A, K_B)`, so
  dispersal does not change the total `K_A + K_B` (the source's Lemma 2).

## Implementation notes

* **The dispersal rate.** `step` is defined for every real `δ` and every pair of real numbers;
  the source's model takes `0 ≤ δ ≤ 1` and population sizes in `[0, ∞)`, and the theorems on
  fixed points and orbits assume `δ ∈ [0, 1]` and initial points in `[0, ∞)²`.
* **The recruitment function.** The source writes `f_i(N) = r_i N / (1 + ξ_i N)` with
  `ξ_i = (r_i - 1) / K_i`; `step` uses `bevertonHolt r_i K_i`, `r_i K_i N / (K_i + (r_i - 1) N)`,
  which is the same map for `K_i ≠ 0` (`bevertonHolt_eq_div`).
* **Growth factors.** The source states Lemmas 1 and 2 for `1 < r_B ≤ r_A`; the results here do
  not need the ordering of the growth factors.
* **The endpoints.** The source's Lemma 1 also states convergence from every nonzero initial
  point of `[0, ∞)²` at `δ = 0` and `δ = 1`; `endpoint_orbits` shows that it fails there for the
  initial point `(K_A, 0)`. At `δ = 1` the orbit from `(K_A, 0)` passes through `(0, K_A)` and
  returns to `(K_A, 0)` after two steps only when `K_A = K_B`.
* **Proofs.** The proofs are derived here; the source proves Lemma 1 with a theorem of Kirkland,
  Li and Schreiber (2006) on the spectral radius at the origin. On `[0, ∞)²` the map is monotone
  in both coordinates and strictly subhomogeneous: `c • F(x) < F(c • x)` coordinatewise for
  `0 < c < 1` and `x` with positive coordinates. Comparing two positive fixed points through the
  largest `c` with `c • y ≤ x` gives uniqueness. Existence and convergence come from monotone
  iteration: from below, starting at `c • x*` or at `(min K_A K_B, min K_A K_B)`, and from
  above, starting at `C • x*` for `C ≥ 1`, which squeezes every orbit from `(0, ∞)²`; for
  `0 < δ < 1` one step takes every nonzero point of `[0, ∞)²` into `(0, ∞)²`.

## References

* C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, *The effect of dispersal on
  asymptotic total population size in discrete- and continuous-time two-patch models*, Journal of
  Mathematical Biology 87 (2023), 60, doi:10.1007/s00285-023-01984-8, PMC10514157: Methods,
  Equations (1) and (2); Section 3.1, Lemmas 1 and 2, proved in Appendix A.1.
-/

@[expose] public section

open Filter Topology Set
open Domains.Biology.Ecology.BevertonHoltCushingHenson (bevertonHolt)

namespace Domains.Biology.Ecology.TwoPatchBevertonHolt

/-- **Parameters of the two-patch Beverton–Holt model.** Growth factors $r_A, r_B > 1$ and
carrying capacities $K_A, K_B > 0$ of the patches $A$ and $B$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Methods, Equation (2) and the paragraph
after Equation (4) (both patches are sources, $r_i > 1$). -/
structure Params where
  rA : ℝ
  rB : ℝ
  KA : ℝ
  KB : ℝ
  one_lt_rA : 1 < rA
  one_lt_rB : 1 < rB
  KA_pos : 0 < KA
  KB_pos : 0 < KB

/-- **Two-patch Beverton–Holt map with symmetric dispersal.** For parameters $p$ and a real
number $\delta$, the map sends a pair $(N_A, N_B)$ of real numbers to

$$\bigl((1 - \delta) f_A(N_A) + \delta f_B(N_B),\ (1 - \delta) f_B(N_B) + \delta f_A(N_A)\bigr),$$

with $f_i(N) = r_i K_i N / (K_i + (r_i - 1) N)$ the Beverton–Holt map of patch $i$ and $a/0$
read as $0$.

Source: introduced here, for the two-patch model of C. Grumbach, F. N. Reurik, J. Segura,
D. Franco and F. M. Hilker, "The effect of dispersal on asymptotic total population size in
discrete- and continuous-time two-patch models", Journal of Mathematical Biology 87 (2023), 60
(Methods, Equations (1) and (2)), which is stated there for a dispersal rate
$0 \le \delta \le 1$ (Methods, the paragraph after Equation (4)) and population sizes
$N_A, N_B \ge 0$ (Section 3.1, where Lemma 1 takes its initial conditions in
$[0, \infty)^2 \setminus \{(0, 0)\}$). -/
noncomputable def step (p : Params) (δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - δ) * bevertonHolt p.rA p.KA x.1 + δ * bevertonHolt p.rB p.KB x.2,
    (1 - δ) * bevertonHolt p.rB p.KB x.2 + δ * bevertonHolt p.rA p.KA x.1)

/-! ### The one-patch Beverton–Holt map -/

section OnePatch

variable {ν K : ℝ}

private theorem den_pos (hν : 1 < ν) (hK : 0 < K) {x : ℝ} (hx : 0 ≤ x) :
    0 < K + (ν - 1) * x := by
  have : 0 ≤ (ν - 1) * x := mul_nonneg (by linarith) hx
  linarith

private theorem bh_nonneg (hν : 1 < ν) (hK : 0 < K) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bevertonHolt ν K x :=
  div_nonneg (mul_nonneg (mul_nonneg (by linarith) hK.le) hx) (den_pos hν hK hx).le

private theorem bh_pos (hν : 1 < ν) (hK : 0 < K) {x : ℝ} (hx : 0 < x) :
    0 < bevertonHolt ν K x :=
  div_pos (mul_pos (mul_pos (by linarith) hK) hx) (den_pos hν hK hx.le)

private theorem bh_zero : bevertonHolt ν K 0 = 0 := by
  simp [bevertonHolt]

private theorem bh_self (hν : 1 < ν) (hK : 0 < K) : bevertonHolt ν K K = K := by
  unfold bevertonHolt
  rw [div_eq_iff (den_pos hν hK hK.le).ne']
  ring

private theorem bh_mono (hν : 1 < ν) (hK : 0 < K) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    bevertonHolt ν K x ≤ bevertonHolt ν K y := by
  unfold bevertonHolt
  rw [div_le_div_iff₀ (den_pos hν hK hx) (den_pos hν hK (hx.trans hxy))]
  have key : ν * K * y * (K + (ν - 1) * x) - ν * K * x * (K + (ν - 1) * y) =
      ν * K * K * (y - x) := by ring
  have : 0 ≤ ν * K * K * (y - x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hK.le) hK.le) (by linarith)
  linarith

-- `c f(x) ≤ f(c x)` for `0 ≤ c ≤ 1`.
private theorem smul_bh_le (hν : 1 < ν) (hK : 0 < K) {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : 0 ≤ x) : c * bevertonHolt ν K x ≤ bevertonHolt ν K (c * x) := by
  unfold bevertonHolt
  rw [mul_div_assoc', div_le_div_iff₀ (den_pos hν hK hx) (den_pos hν hK (mul_nonneg hc0 hx))]
  have key : ν * K * (c * x) * (K + (ν - 1) * x) - c * (ν * K * x) * (K + (ν - 1) * (c * x)) =
      c * (ν * K * x) * ((ν - 1) * x) * (1 - c) := by ring
  have : 0 ≤ c * (ν * K * x) * ((ν - 1) * x) * (1 - c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc0 (mul_nonneg (mul_nonneg (by linarith) hK.le) hx))
      (mul_nonneg (by linarith) hx)) (by linarith)
  linarith

-- `c f(x) < f(c x)` for `0 < c < 1` and `x > 0`.
private theorem smul_bh_lt (hν : 1 < ν) (hK : 0 < K) {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx : 0 < x) : c * bevertonHolt ν K x < bevertonHolt ν K (c * x) := by
  unfold bevertonHolt
  rw [mul_div_assoc', div_lt_div_iff₀ (den_pos hν hK hx.le)
    (den_pos hν hK (mul_pos hc0 hx).le)]
  have key : ν * K * (c * x) * (K + (ν - 1) * x) - c * (ν * K * x) * (K + (ν - 1) * (c * x)) =
      c * (ν * K * x) * ((ν - 1) * x) * (1 - c) := by ring
  have : 0 < c * (ν * K * x) * ((ν - 1) * x) * (1 - c) :=
    mul_pos (mul_pos (mul_pos hc0 (mul_pos (mul_pos (by linarith) hK) hx))
      (mul_pos (by linarith) hx)) (by linarith)
  linarith

-- `f(C x) ≤ C f(x)` for `C ≥ 1`.
private theorem bh_smul_le (hν : 1 < ν) (hK : 0 < K) {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    bevertonHolt ν K (c * x) ≤ c * bevertonHolt ν K x := by
  unfold bevertonHolt
  rw [mul_div_assoc', div_le_div_iff₀ (den_pos hν hK (mul_nonneg (by linarith) hx))
    (den_pos hν hK hx)]
  have key : c * (ν * K * x) * (K + (ν - 1) * (c * x)) - ν * K * (c * x) * (K + (ν - 1) * x) =
      c * (ν * K * x) * ((ν - 1) * x) * (c - 1) := by ring
  have : 0 ≤ c * (ν * K * x) * ((ν - 1) * x) * (c - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (by linarith) hK.le) hx)) (mul_nonneg (by linarith) hx))
      (by linarith)
  linarith

private theorem le_bh (hν : 1 < ν) (hK : 0 < K) {x : ℝ} (hx : 0 ≤ x) (hxK : x ≤ K) :
    x ≤ bevertonHolt ν K x := by
  unfold bevertonHolt
  rw [le_div_iff₀ (den_pos hν hK hx)]
  have key : ν * K * x - x * (K + (ν - 1) * x) = (ν - 1) * x * (K - x) := by ring
  have : 0 ≤ (ν - 1) * x * (K - x) := mul_nonneg (mul_nonneg (by linarith) hx) (by linarith)
  linarith

private theorem bh_le (hν : 1 < ν) (hK : 0 < K) {x : ℝ} (hx : 0 ≤ x) (hKx : K ≤ x) :
    bevertonHolt ν K x ≤ x := by
  unfold bevertonHolt
  rw [div_le_iff₀ (den_pos hν hK hx)]
  have key : x * (K + (ν - 1) * x) - ν * K * x = (ν - 1) * x * (x - K) := by ring
  have : 0 ≤ (ν - 1) * x * (x - K) := mul_nonneg (mul_nonneg (by linarith) hx) (by linarith)
  linarith

private theorem continuousAt_bh (hν : 1 < ν) (hK : 0 < K) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (bevertonHolt ν K) x := by
  have h : ContinuousAt (fun y => ν * K * y / (K + (ν - 1) * y)) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (den_pos hν hK hx).ne'
  exact h

end OnePatch

/-- **Beverton–Holt recruitment in the source's form.** For $K \ne 0$ and $\xi = (r - 1)/K$, the
Beverton–Holt map satisfies

$$\frac{r K N}{K + (r - 1) N} = \frac{r N}{1 + \xi N}$$

for every $N$, with $a/0$ read as $0$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Methods, Equation (2) and
$\xi_i = (r_i - 1)/K_i$; derived here. -/
theorem bevertonHolt_eq_div {r K : ℝ} (hK : K ≠ 0) (N : ℝ) :
    bevertonHolt r K N = r * N / (1 + (r - 1) / K * N) := by
  unfold bevertonHolt
  have h : 1 + (r - 1) / K * N = (K + (r - 1) * N) / K := by
    field_simp
  rw [h, div_div_eq_mul_div]
  ring

/-- **The carrying capacity is the unique positive fixed point.** For $r > 1$ and $K > 0$, a
population $N > 0$ is a fixed point of the Beverton–Holt map,
$r K N / (K + (r - 1) N) = N$, exactly when $N = K$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Methods (the carrying capacity $K_i$, "the
positive fixed point of $f_i$"); derived here. -/
theorem bevertonHolt_eq_self_iff {r K N : ℝ} (hr : 1 < r) (hK : 0 < K) (hN : 0 < N) :
    bevertonHolt r K N = N ↔ N = K := by
  constructor
  · intro h
    unfold bevertonHolt at h
    rw [div_eq_iff (den_pos hr hK hN.le).ne'] at h
    have key : (r - 1) * N * (K - N) = 0 := by linear_combination h
    rcases mul_eq_zero.1 key with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · linarith
    · linarith
  · rintro rfl
    exact bh_self hr hK

/-! ### The two-patch map -/

private theorem le_def' {x y : ℝ × ℝ} : x ≤ y ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2 := Prod.le_def

private theorem nonneg_def' {x : ℝ × ℝ} : 0 ≤ x ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := Prod.le_def

section Step

variable (p : Params) {δ : ℝ}

private theorem step_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x : ℝ × ℝ} (hx : 0 ≤ x) :
    0 ≤ step p δ x := by
  obtain ⟨hx1, hx2⟩ := nonneg_def'.1 hx
  have hA := bh_nonneg p.one_lt_rA p.KA_pos hx1
  have hB := bh_nonneg p.one_lt_rB p.KB_pos hx2
  exact nonneg_def'.2 ⟨add_nonneg (mul_nonneg (by linarith) hA) (mul_nonneg hδ0 hB),
    add_nonneg (mul_nonneg (by linarith) hB) (mul_nonneg hδ0 hA)⟩

private theorem step_mono (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x y : ℝ × ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : step p δ x ≤ step p δ y := by
  obtain ⟨hx1, hx2⟩ := nonneg_def'.1 hx
  obtain ⟨h1, h2⟩ := le_def'.1 hxy
  have hA := bh_mono p.one_lt_rA p.KA_pos hx1 h1
  have hB := bh_mono p.one_lt_rB p.KB_pos hx2 h2
  have hδ1' : 0 ≤ 1 - δ := by linarith
  exact le_def'.2
    ⟨add_le_add (mul_le_mul_of_nonneg_left hA hδ1') (mul_le_mul_of_nonneg_left hB hδ0),
      add_le_add (mul_le_mul_of_nonneg_left hB hδ1') (mul_le_mul_of_nonneg_left hA hδ0)⟩

private theorem smul_step_le (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x : ℝ × ℝ} (hx : 0 ≤ x) : c • step p δ x ≤ step p δ (c • x) := by
  obtain ⟨hx1, hx2⟩ := nonneg_def'.1 hx
  have hA := smul_bh_le p.one_lt_rA p.KA_pos hc0 hc1 hx1
  have hB := smul_bh_le p.one_lt_rB p.KB_pos hc0 hc1 hx2
  have hδ1' : 0 ≤ 1 - δ := by linarith
  refine le_def'.2 ⟨?_, ?_⟩
  · simp only [step, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hA hδ1', mul_le_mul_of_nonneg_left hB hδ0]
  · simp only [step, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB hδ1', mul_le_mul_of_nonneg_left hA hδ0]

private theorem smul_step_lt (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    c * (step p δ x).1 < (step p δ (c • x)).1 ∧ c * (step p δ x).2 < (step p δ (c • x)).2 := by
  have hA := smul_bh_lt p.one_lt_rA p.KA_pos hc0 hc1 hx1
  have hB := smul_bh_lt p.one_lt_rB p.KB_pos hc0 hc1 hx2
  simp only [step, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hδ1.lt_or_eq with hlt | rfl
  · have hδ1' : 0 < 1 - δ := by linarith
    constructor
    · nlinarith [mul_lt_mul_of_pos_left hA hδ1', mul_le_mul_of_nonneg_left hB.le hδ0]
    · nlinarith [mul_lt_mul_of_pos_left hB hδ1', mul_le_mul_of_nonneg_left hA.le hδ0]
  · constructor <;> linarith

private theorem step_smul_le (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {c : ℝ} (hc : 1 ≤ c) {x : ℝ × ℝ}
    (hx : 0 ≤ x) : step p δ (c • x) ≤ c • step p δ x := by
  obtain ⟨hx1, hx2⟩ := nonneg_def'.1 hx
  have hA := bh_smul_le p.one_lt_rA p.KA_pos hc hx1
  have hB := bh_smul_le p.one_lt_rB p.KB_pos hc hx2
  have hδ1' : 0 ≤ 1 - δ := by linarith
  refine le_def'.2 ⟨?_, ?_⟩
  · simp only [step, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hA hδ1', mul_le_mul_of_nonneg_left hB hδ0]
  · simp only [step, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB hδ1', mul_le_mul_of_nonneg_left hA hδ0]

private theorem step_pos (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℝ × ℝ} (hx1 : 0 ≤ x.1)
    (hx2 : 0 ≤ x.2) (hx : x ≠ 0) : 0 < (step p δ x).1 ∧ 0 < (step p δ x).2 := by
  have hA := bh_nonneg p.one_lt_rA p.KA_pos hx1
  have hB := bh_nonneg p.one_lt_rB p.KB_pos hx2
  have hδ1' : 0 < 1 - δ := by linarith
  simp only [step]
  rcases hx1.lt_or_eq with h1 | h1
  · have hA' := bh_pos p.one_lt_rA p.KA_pos h1
    exact ⟨by nlinarith [mul_pos hδ1' hA', mul_nonneg hδ0.le hB],
      by nlinarith [mul_pos hδ0 hA', mul_nonneg hδ1'.le hB]⟩
  · rcases hx2.lt_or_eq with h2 | h2
    · have hB' := bh_pos p.one_lt_rB p.KB_pos h2
      exact ⟨by nlinarith [mul_pos hδ0 hB', mul_nonneg hδ1'.le hA],
        by nlinarith [mul_pos hδ1' hB', mul_nonneg hδ0.le hA]⟩
    · exact absurd (Prod.ext h1.symm h2.symm) hx

private theorem continuousAt_step (δ : ℝ) {x : ℝ × ℝ} (hx : 0 ≤ x) :
    ContinuousAt (step p δ) x := by
  obtain ⟨hx1, hx2⟩ := nonneg_def'.1 hx
  have hA : ContinuousAt (fun y : ℝ × ℝ => bevertonHolt p.rA p.KA y.1) x :=
    (continuousAt_bh p.one_lt_rA p.KA_pos hx1).comp continuous_fst.continuousAt
  have hB : ContinuousAt (fun y : ℝ × ℝ => bevertonHolt p.rB p.KB y.2) x :=
    (continuousAt_bh p.one_lt_rB p.KB_pos hx2).comp continuous_snd.continuousAt
  exact ((continuousAt_const.mul hA).add (continuousAt_const.mul hB)).prodMk
    ((continuousAt_const.mul hB).add (continuousAt_const.mul hA))

private theorem iterate_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x : ℝ × ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (step p δ)^[n] x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_nonneg p hδ0 hδ1 ih

private theorem iterate_mono (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x y : ℝ × ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (n : ℕ) : (step p δ)^[n] x ≤ (step p δ)^[n] y := by
  induction n with
  | zero => simpa using hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_mono p hδ0 hδ1 (iterate_nonneg p hδ0 hδ1 hx n) ih

private theorem monotone_iterate (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {a : ℝ × ℝ} (ha : 0 ≤ a)
    (hle : a ≤ step p δ a) : Monotone fun n => (step p δ)^[n] a := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply]
  exact iterate_mono p hδ0 hδ1 ha hle n

private theorem antitone_iterate (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {b : ℝ × ℝ} (hb : 0 ≤ b)
    (hge : step p δ b ≤ b) : Antitone fun n => (step p δ)^[n] b := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [Function.iterate_succ_apply]
  exact iterate_mono p hδ0 hδ1 (step_nonneg p hδ0 hδ1 hb) hge n

end Step

/-! ### Monotone sequences and limits of orbits -/

private theorem exists_tendsto_of_monotone {s : ℕ → ℝ × ℝ} (hs : Monotone s) {b : ℝ × ℝ}
    (hb : ∀ n, s n ≤ b) : ∃ l, Tendsto s atTop (𝓝 l) ∧ ∀ n, s n ≤ l := by
  have h1 : Monotone fun n => (s n).1 := fun m n h => (le_def'.1 (hs h)).1
  have h2 : Monotone fun n => (s n).2 := fun m n h => (le_def'.1 (hs h)).2
  have b1 : BddAbove (range fun n => (s n).1) :=
    ⟨b.1, by rintro _ ⟨n, rfl⟩; exact (le_def'.1 (hb n)).1⟩
  have b2 : BddAbove (range fun n => (s n).2) :=
    ⟨b.2, by rintro _ ⟨n, rfl⟩; exact (le_def'.1 (hb n)).2⟩
  exact ⟨(⨆ n, (s n).1, ⨆ n, (s n).2),
    (tendsto_atTop_ciSup h1 b1).prodMk_nhds (tendsto_atTop_ciSup h2 b2),
    fun n => le_def'.2 ⟨le_ciSup b1 n, le_ciSup b2 n⟩⟩

private theorem exists_tendsto_of_antitone {s : ℕ → ℝ × ℝ} (hs : Antitone s) {b : ℝ × ℝ}
    (hb : ∀ n, b ≤ s n) : ∃ l, Tendsto s atTop (𝓝 l) ∧ ∀ n, l ≤ s n := by
  have h1 : Antitone fun n => (s n).1 := fun m n h => (le_def'.1 (hs h)).1
  have h2 : Antitone fun n => (s n).2 := fun m n h => (le_def'.1 (hs h)).2
  have b1 : BddBelow (range fun n => (s n).1) :=
    ⟨b.1, by rintro _ ⟨n, rfl⟩; exact (le_def'.1 (hb n)).1⟩
  have b2 : BddBelow (range fun n => (s n).2) :=
    ⟨b.2, by rintro _ ⟨n, rfl⟩; exact (le_def'.1 (hb n)).2⟩
  exact ⟨(⨅ n, (s n).1, ⨅ n, (s n).2),
    (tendsto_atTop_ciInf h1 b1).prodMk_nhds (tendsto_atTop_ciInf h2 b2),
    fun n => le_def'.2 ⟨ciInf_le b1 n, ciInf_le b2 n⟩⟩

private theorem fixed_of_tendsto {F : ℝ × ℝ → ℝ × ℝ} {x l : ℝ × ℝ}
    (h : Tendsto (fun n => F^[n] x) atTop (𝓝 l)) (hF : ContinuousAt F l) : F l = l := by
  have h1 : Tendsto (fun n => F^[n + 1] x) atTop (𝓝 l) := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => F^[n + 1] x) atTop (𝓝 (F l)) := by
    simp_rw [Function.iterate_succ_apply']
    exact hF.tendsto.comp h
  exact tendsto_nhds_unique h2 h1

/-! ### The positive fixed point -/

-- Of two fixed points with positive coordinates, each lies below the other.
private theorem le_of_fixed (p : Params) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x y : ℝ × ℝ}
    (hx : 0 < x.1 ∧ 0 < x.2 ∧ step p δ x = x) (hy : 0 < y.1 ∧ 0 < y.2 ∧ step p δ y = y) :
    y ≤ x := by
  obtain ⟨hx1, hx2, hFx⟩ := hx
  obtain ⟨hy1, hy2, hFy⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, c = min (x.1 / y.1) (x.2 / y.2) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min (div_pos hx1 hy1) (div_pos hx2 hy2)
  have hcy1 : c * y.1 ≤ x.1 := by
    have : c ≤ x.1 / y.1 := hc ▸ min_le_left _ _
    rwa [le_div_iff₀ hy1] at this
  have hcy2 : c * y.2 ≤ x.2 := by
    have : c ≤ x.2 / y.2 := hc ▸ min_le_right _ _
    rwa [le_div_iff₀ hy2] at this
  have hc1 : 1 ≤ c := by
    refine not_lt.1 fun hlt => ?_
    have hcy0 : 0 ≤ c • y := nonneg_def'.2
      ⟨by simp only [Prod.smul_fst, smul_eq_mul]; positivity,
        by simp only [Prod.smul_snd, smul_eq_mul]; positivity⟩
    have hmono := step_mono p hδ0 hδ1 hcy0 (le_def'.2 ⟨by simpa using hcy1, by simpa using hcy2⟩)
    rw [hFx] at hmono
    have hstrict := smul_step_lt p hδ0 hδ1 hc0 hlt hy1 hy2
    rw [hFy] at hstrict
    obtain ⟨hm1, hm2⟩ := le_def'.1 hmono
    rcases min_choice (x.1 / y.1) (x.2 / y.2) with h | h
    · have : c * y.1 = x.1 := by rw [hc, h]; field_simp
      linarith [hstrict.1]
    · have : c * y.2 = x.2 := by rw [hc, h]; field_simp
      linarith [hstrict.2]
  exact le_def'.2 ⟨(le_mul_of_one_le_left hy1.le hc1).trans hcy1,
    (le_mul_of_one_le_left hy2.le hc1).trans hcy2⟩

/-- **A unique positive fixed point.** For parameters with $r_A, r_B > 1$ and $K_A, K_B > 0$ and
every dispersal fraction $\delta \in [0, 1]$, the two-patch map has exactly one fixed point
$(N_A(\delta), N_B(\delta))$ with $N_A(\delta) > 0$ and $N_B(\delta) > 0$.

Source's version: the source assumes $1 < r_B \le r_A$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Section 3.1, Lemma 1; the proof is
derived here. -/
theorem existsUnique_fixedPoint (p : Params) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    ∃! x : ℝ × ℝ, 0 < x.1 ∧ 0 < x.2 ∧ step p δ x = x := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hm : 0 < min p.KA p.KB := lt_min p.KA_pos p.KB_pos
  have hM : 0 < max p.KA p.KB := lt_max_of_lt_left p.KA_pos
  have ha : (0 : ℝ × ℝ) ≤ (min p.KA p.KB, min p.KA p.KB) := nonneg_def'.2 ⟨hm.le, hm.le⟩
  have hab : ((min p.KA p.KB, min p.KA p.KB) : ℝ × ℝ) ≤ (max p.KA p.KB, max p.KA p.KB) :=
    le_def'.2 ⟨min_le_max, min_le_max⟩
  have hle : ((min p.KA p.KB, min p.KA p.KB) : ℝ × ℝ) ≤
      step p δ (min p.KA p.KB, min p.KA p.KB) := by
    have hA := le_bh p.one_lt_rA p.KA_pos hm.le (min_le_left p.KA p.KB)
    have hB := le_bh p.one_lt_rB p.KB_pos hm.le (min_le_right p.KA p.KB)
    refine le_def'.2 ⟨?_, ?_⟩ <;> simp only [step] <;>
      nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 - δ),
        mul_le_mul_of_nonneg_left hB hδ0,
        mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 1 - δ),
        mul_le_mul_of_nonneg_left hA hδ0]
  have hge : step p δ (max p.KA p.KB, max p.KA p.KB) ≤
      ((max p.KA p.KB, max p.KA p.KB) : ℝ × ℝ) := by
    have hA := bh_le p.one_lt_rA p.KA_pos hM.le (le_max_left p.KA p.KB)
    have hB := bh_le p.one_lt_rB p.KB_pos hM.le (le_max_right p.KA p.KB)
    refine le_def'.2 ⟨?_, ?_⟩ <;> simp only [step] <;>
      nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 - δ),
        mul_le_mul_of_nonneg_left hB hδ0,
        mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 1 - δ),
        mul_le_mul_of_nonneg_left hA hδ0]
  have hbound : ∀ n, (step p δ)^[n] (min p.KA p.KB, min p.KA p.KB) ≤
      ((max p.KA p.KB, max p.KA p.KB) : ℝ × ℝ) := by
    intro n
    induction n with
    | zero => exact hab
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_mono p hδ0 hδ1 (iterate_nonneg p hδ0 hδ1 ha n) ih).trans hge
  obtain ⟨l, hl, hll⟩ :=
    exists_tendsto_of_monotone (monotone_iterate p hδ0 hδ1 ha hle) hbound
  have hal := hll 0
  simp only [Function.iterate_zero, id_eq] at hal
  obtain ⟨hal1, hal2⟩ := le_def'.1 hal
  have hfix : step p δ l = l :=
    fixed_of_tendsto hl (continuousAt_step p δ (ha.trans hal))
  have hlpos : 0 < l.1 ∧ 0 < l.2 ∧ step p δ l = l :=
    ⟨hm.trans_le hal1, hm.trans_le hal2, hfix⟩
  refine ⟨l, hlpos, fun y hy => le_antisymm (le_of_fixed p hδ0 hδ1 hlpos hy)
    (le_of_fixed p hδ0 hδ1 hy hlpos)⟩

-- The positive fixed point attracts every orbit from `(0, ∞)²`.
private theorem tendsto_of_pos (p : Params) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x : ℝ × ℝ}
    (hx : 0 < x.1 ∧ 0 < x.2 ∧ step p δ x = x) {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) :
    Tendsto (fun t => (step p δ)^[t] x₀) atTop (𝓝 x) := by
  obtain ⟨hx1, hx2, hFx⟩ := hx
  have hx0 : (0 : ℝ × ℝ) ≤ x := nonneg_def'.2 ⟨hx1.le, hx2.le⟩
  have hx₀0 : (0 : ℝ × ℝ) ≤ x₀ := nonneg_def'.2 ⟨h1.le, h2.le⟩
  -- the lower comparison point `c • x`
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (min (x₀.1 / x.1) (x₀.2 / x.2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (lt_min (div_pos h1 hx1) (div_pos h2 hx2))
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have hcx : c • x ≤ x₀ := by
    have e1 : c ≤ x₀.1 / x.1 := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
    have e2 : c ≤ x₀.2 / x.2 := hc ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hx1] at e1
    rw [le_div_iff₀ hx2] at e2
    exact le_def'.2 ⟨by simpa using e1, by simpa using e2⟩
  have hcx0 : 0 ≤ c • x := smul_nonneg hc0.le hx0
  -- the upper comparison point `C • x`
  obtain ⟨C, hC⟩ : ∃ C, C = max 1 (max (x₀.1 / x.1) (x₀.2 / x.2)) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_left _ _
  have hxC : x₀ ≤ C • x := by
    have e1 : x₀.1 / x.1 ≤ C := hC ▸ (le_max_left _ _).trans (le_max_right _ _)
    have e2 : x₀.2 / x.2 ≤ C := hC ▸ (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hx1] at e1
    rw [div_le_iff₀ hx2] at e2
    exact le_def'.2 ⟨by simpa using e1, by simpa using e2⟩
  have hCx0 : 0 ≤ C • x := smul_nonneg (by linarith) hx0
  -- the orbit from below
  have hlow : c • x ≤ step p δ (c • x) := by
    have := smul_step_le p hδ0 hδ1 hc0.le hc1 hx0
    rwa [hFx] at this
  have hlowb : ∀ n, (step p δ)^[n] (c • x) ≤ x := fun n => by
    have := iterate_mono p hδ0 hδ1 hcx0 (smul_le_of_le_one_left hx0 hc1) n
    rwa [Function.iterate_fixed hFx] at this
  obtain ⟨l, hl, hll⟩ := exists_tendsto_of_monotone (monotone_iterate p hδ0 hδ1 hcx0 hlow) hlowb
  have hcl : c • x ≤ l := by simpa using hll 0
  have hlfix : step p δ l = l := fixed_of_tendsto hl (continuousAt_step p δ (hcx0.trans hcl))
  have hlpos : 0 < l.1 ∧ 0 < l.2 ∧ step p δ l = l := by
    obtain ⟨e1, e2⟩ := le_def'.1 hcl
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    exact ⟨(mul_pos hc0 hx1).trans_le e1, (mul_pos hc0 hx2).trans_le e2, hlfix⟩
  have hlx : l = x :=
    le_antisymm (le_of_fixed p hδ0 hδ1 ⟨hx1, hx2, hFx⟩ hlpos)
      (le_of_fixed p hδ0 hδ1 hlpos ⟨hx1, hx2, hFx⟩)
  -- the orbit from above
  have hupp : step p δ (C • x) ≤ C • x := by
    have := step_smul_le p hδ0 hδ1 hC1 hx0
    rwa [hFx] at this
  have huppb : ∀ n, x ≤ (step p δ)^[n] (C • x) := fun n => by
    have := iterate_mono p hδ0 hδ1 hx0 (le_smul_of_one_le_left hx0 hC1) n
    rwa [Function.iterate_fixed hFx] at this
  obtain ⟨u, hu, huu⟩ := exists_tendsto_of_antitone (antitone_iterate p hδ0 hδ1 hCx0 hupp) huppb
  have hxu : x ≤ u := by
    obtain ⟨e1, e2⟩ := le_def'.1 (huppb 0)
    refine le_def'.2 ⟨ge_of_tendsto' ((continuous_fst.tendsto u).comp hu) fun n => ?_,
      ge_of_tendsto' ((continuous_snd.tendsto u).comp hu) fun n => ?_⟩
    · exact (le_def'.1 (huppb n)).1
    · exact (le_def'.1 (huppb n)).2
  have hufix : step p δ u = u := fixed_of_tendsto hu (continuousAt_step p δ (hx0.trans hxu))
  have hupos : 0 < u.1 ∧ 0 < u.2 ∧ step p δ u = u := by
    obtain ⟨e1, e2⟩ := le_def'.1 hxu
    exact ⟨hx1.trans_le e1, hx2.trans_le e2, hufix⟩
  have hux : u = x :=
    le_antisymm (le_of_fixed p hδ0 hδ1 ⟨hx1, hx2, hFx⟩ hupos)
      (le_of_fixed p hδ0 hδ1 hupos ⟨hx1, hx2, hFx⟩)
  rw [hlx] at hl
  rw [hux] at hu
  -- squeeze each coordinate
  have hlo : ∀ n, (step p δ)^[n] (c • x) ≤ (step p δ)^[n] x₀ := iterate_mono p hδ0 hδ1 hcx0 hcx
  have hhi : ∀ n, (step p δ)^[n] x₀ ≤ (step p δ)^[n] (C • x) := iterate_mono p hδ0 hδ1 hx₀0 hxC
  have t1 : Tendsto (fun n => ((step p δ)^[n] x₀).1) atTop (𝓝 x.1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ((continuous_fst.tendsto x).comp hl)
      ((continuous_fst.tendsto x).comp hu) (fun n => (le_def'.1 (hlo n)).1)
      (fun n => (le_def'.1 (hhi n)).1)
  have t2 : Tendsto (fun n => ((step p δ)^[n] x₀).2) atTop (𝓝 x.2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ((continuous_snd.tendsto x).comp hl)
      ((continuous_snd.tendsto x).comp hu) (fun n => (le_def'.1 (hlo n)).2)
      (fun n => (le_def'.1 (hhi n)).2)
  exact t1.prodMk_nhds t2

/-- **Global convergence.** For parameters with $r_A, r_B > 1$ and $K_A, K_B > 0$, a dispersal
fraction $\delta \in [0, 1]$ and the fixed point $x^*$ of the two-patch map with both coordinates
positive, the orbit $(N_{A,t}, N_{B,t})$ of the map converges to $x^*$ as $t \to \infty$ from
every initial point in $(0, \infty)^2$, and, when $0 < \delta < 1$, from every initial point in
$[0, \infty)^2 \setminus \{(0, 0)\}$.

Source's version: the source assumes $1 < r_B \le r_A$, and states the convergence from every
initial point in $[0, \infty)^2 \setminus \{(0, 0)\}$ for every $\delta \in [0, 1]$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Section 3.1, Lemma 1; the proof is
derived here. -/
theorem tendsto_fixedPoint (p : Params) {δ : ℝ} (hδ : δ ∈ Icc 0 1) {x : ℝ × ℝ}
    (hx : 0 < x.1 ∧ 0 < x.2 ∧ step p δ x = x) :
    (∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 →
      Tendsto (fun t => (step p δ)^[t] x₀) atTop (𝓝 x)) ∧
    (δ ∈ Ioo 0 1 → ∀ x₀ : ℝ × ℝ, 0 ≤ x₀.1 → 0 ≤ x₀.2 → x₀ ≠ 0 →
      Tendsto (fun t => (step p δ)^[t] x₀) atTop (𝓝 x)) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  refine ⟨fun x₀ h1 h2 => tendsto_of_pos p hδ0 hδ1 hx h1 h2, ?_⟩
  rintro ⟨hδ0', hδ1'⟩ x₀ h1 h2 h0
  obtain ⟨hp1, hp2⟩ := step_pos p hδ0' hδ1' h1 h2 h0
  have h := tendsto_of_pos p hδ0 hδ1 hx hp1 hp2
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Function.iterate_succ_apply] using h

/-! ### The endpoints and equal capacities -/

/-- **Orbits from an axis at the endpoints.** For parameters with $r_A, r_B > 1$ and
$K_A, K_B > 0$, consider the orbit of the two-patch map from $(K_A, 0)$. With $\delta = 0$ it
stays at $(K_A, 0)$. With $\delta = 1$ its points at even times have $N_B = 0$ and its points at
odd times have $N_A = 0$; its point at time $1$ is $(0, K_A)$, and the map sends $(0, K_A)$ to
$(K_A, 0)$ exactly when $K_A = K_B$. For $\delta = 0$ and for $\delta = 1$, the orbit converges to
no point with positive second coordinate, and in particular not to the fixed point with both
coordinates positive.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Methods, Equations (1) and (2), for the
model; derived here. -/
theorem endpoint_orbits (p : Params) :
    (∀ t, (step p 0)^[t] (p.KA, 0) = (p.KA, 0)) ∧
    (∀ t, ((step p 1)^[2 * t] (p.KA, 0)).2 = 0 ∧ ((step p 1)^[2 * t + 1] (p.KA, 0)).1 = 0) ∧
    step p 1 (p.KA, 0) = (0, p.KA) ∧
    (step p 1 (0, p.KA) = (p.KA, 0) ↔ p.KA = p.KB) ∧
    ∀ δ ∈ ({0, 1} : Set ℝ), ∀ x : ℝ × ℝ, 0 < x.2 →
      ¬Tendsto (fun t => (step p δ)^[t] (p.KA, 0)) atTop (𝓝 x) := by
  have hKA := bh_self p.one_lt_rA p.KA_pos
  have h0 : step p 0 (p.KA, 0) = (p.KA, 0) := by
    simp [step, hKA, bh_zero]
  have hiter0 : ∀ t, (step p 0)^[t] (p.KA, 0) = (p.KA, 0) := fun t => Function.iterate_fixed h0 t
  have hs1 : ∀ a : ℝ, step p 1 (a, 0) = (0, bevertonHolt p.rA p.KA a) := fun a => by
    simp [step, bh_zero]
  have hs1' : ∀ b : ℝ, step p 1 (0, b) = (bevertonHolt p.rB p.KB b, 0) := fun b => by
    simp [step, bh_zero]
  have heven : ∀ t, ∃ a, (step p 1)^[2 * t] (p.KA, 0) = (a, 0) := by
    intro t
    induction t with
    | zero => exact ⟨p.KA, rfl⟩
    | succ t ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨bevertonHolt p.rB p.KB (bevertonHolt p.rA p.KA a), ?_⟩
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ha, hs1, hs1']
  refine ⟨hiter0, fun t => ?_, by rw [hs1, hKA], ?_, ?_⟩
  · obtain ⟨a, ha⟩ := heven t
    refine ⟨by rw [ha], ?_⟩
    rw [Function.iterate_succ_apply', ha, hs1]
  · rw [hs1']
    constructor
    · intro h
      have h' : bevertonHolt p.rB p.KB p.KA = p.KA := congrArg Prod.fst h
      exact (bevertonHolt_eq_self_iff p.one_lt_rB p.KB_pos p.KA_pos).1 h'
    · intro h
      rw [(bevertonHolt_eq_self_iff p.one_lt_rB p.KB_pos p.KA_pos).2 h]
  · intro δ hδ x hx hT
    rcases hδ with rfl | hδ
    · simp_rw [hiter0] at hT
      have := tendsto_nhds_unique tendsto_const_nhds hT
      rw [← this] at hx
      exact lt_irrefl _ hx
    · rw [Set.mem_singleton_iff] at hδ
      subst hδ
      have hsub : Tendsto (fun t => (step p 1)^[2 * t] (p.KA, 0)) atTop (𝓝 x) :=
        hT.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id)
      have h2 := (continuous_snd.tendsto x).comp hsub
      have hzero : (fun t => ((step p 1)^[2 * t] (p.KA, 0)).2) = fun _ => (0 : ℝ) := by
        funext t
        obtain ⟨a, ha⟩ := heven t
        rw [ha]
      have : Tendsto (fun t => ((step p 1)^[2 * t] (p.KA, 0)).2) atTop (𝓝 0) := by
        rw [hzero]
        exact tendsto_const_nhds
      have hx0 := tendsto_nhds_unique h2 this
      linarith

/-- **Neutrality for equal capacities.** For parameters with $r_A, r_B > 1$ and
$K_A = K_B > 0$ and every dispersal fraction $\delta \in [0, 1]$, the fixed point of the two-patch
map with both coordinates positive is $(K_A, K_B)$, so its total is
$N_A(\delta) + N_B(\delta) = K_A + K_B$.

Source's version: the source states the total for $\delta \in (0, 1]$ and assumes
$1 < r_B \le r_A$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Section 3.1, Lemma 2, and its proof in
Appendix A.1. -/
theorem fixedPoint_eq_of_capacity_eq (p : Params) (hK : p.KA = p.KB) {δ : ℝ}
    (hδ : δ ∈ Icc 0 1) {x : ℝ × ℝ} (hx : 0 < x.1 ∧ 0 < x.2 ∧ step p δ x = x) :
    x = (p.KA, p.KB) ∧ x.1 + x.2 = p.KA + p.KB := by
  have hfix : step p δ (p.KA, p.KB) = (p.KA, p.KB) := by
    have hA := bh_self p.one_lt_rA p.KA_pos
    have hB := bh_self p.one_lt_rB p.KB_pos
    simp only [step, hA, hB]
    rw [hK]
    ext <;> ring
  have h := (existsUnique_fixedPoint p hδ).unique hx ⟨p.KA_pos, p.KB_pos, hfix⟩
  exact ⟨h, by rw [h]⟩

/-- **Isolated, mixed and exchanged patches.** For parameters $p$ and populations
$(N_A, N_B)$: with $\delta = 0$ the two-patch map gives $(f_A(N_A), f_B(N_B))$, each patch
growing on its own; with $\delta = 1/2$ both patches hold $(f_A(N_A) + f_B(N_B))/2$ after one step;
and with $\delta = 1$ it gives $(f_B(N_B), f_A(N_A))$, the two grown populations exchanged. Here
$f_i(N) = r_i K_i N / (K_i + (r_i - 1) N)$ is the Beverton–Holt map of patch $i$, with $a/0$ read
as $0$.

Source: C. Grumbach, F. N. Reurik, J. Segura, D. Franco and F. M. Hilker, "The effect of
dispersal on asymptotic total population size in discrete- and continuous-time two-patch
models", Journal of Mathematical Biology 87 (2023), 60, Methods, the paragraph after
Equation (4) ($\delta = 0$ "leads to no exchange between the patches"; for $\delta = 0.5$ "the
population sizes in patch A and B are equal after one iteration"; and "if $\delta = 1$, the two
patches completely exchange their populations each time step"); derived here. -/
theorem step_special (p : Params) (x : ℝ × ℝ) :
    step p 0 x = (bevertonHolt p.rA p.KA x.1, bevertonHolt p.rB p.KB x.2) ∧
    step p (1 / 2) x =
      ((bevertonHolt p.rA p.KA x.1 + bevertonHolt p.rB p.KB x.2) / 2,
        (bevertonHolt p.rA p.KA x.1 + bevertonHolt p.rB p.KB x.2) / 2) ∧
    step p 1 x = (bevertonHolt p.rB p.KB x.2, bevertonHolt p.rA p.KA x.1) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp only [step] <;> ring

end Domains.Biology.Ecology.TwoPatchBevertonHolt
