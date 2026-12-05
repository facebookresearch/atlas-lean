/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Domains.Biology.Ecology.RockPaperScissorsStability
import MathlibExt.Analysis.Convex.ConstrainedOptimization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rock–paper–scissors: convergence to the heteroclinic cycle when `det A < 0`

For losses `aᵢ > 0` and wins `bᵢ > 0`, let `A = rpsMatrix a b` and let `z` be the interior rest
point of the replicator equation `xᵢ' = xᵢ ((A x)ᵢ - xᵀ A x)` on the simplex `S₃`. After Zeeman
(1980), Hofbauer and Sigmund (2003, Theorem 2) state that for `det A < 0` the ω-limit of every
orbit in the interior of `S₃` other than `z` is the heteroclinic cycle formed by the vertices
`e₁, e₂, e₃` and the edges joining them, that is, the boundary of `S₃`. This module proves this for
the solutions on `[0, ∞)` of the library's replicator equation
(`MathlibExt.Biology.Dynamics.Replicator.IsSolution` with the fitness `y ↦ A y`), in the form of
the wanted statement it replaces: `∏ᵢ xᵢ(t) → 0`, and every point of the boundary is a cluster
point of `x(t)` as `t → ∞`.

## Main definitions

* `InBoundary z`: `z` is in the boundary of `S₃`.

## Main results

* `omegaLimit_heteroclinic_of_det_neg`: for `aᵢ, bᵢ > 0` and `det A < 0`, along every solution
  starting in the interior of `S₃` at a point other than `z`, `∏ᵢ xᵢ(t) → 0`, and every point of
  the boundary of `S₃` is a cluster point of `x(t)` as `t → ∞`.

## Implementation notes

For `aᵢ, bᵢ > 0` and `det A < 0`, the function `V = lyapunovFunction a b` of
`Domains.Biology.Ecology.RockPaperScissorsStability` increases along solutions in the interior of
`S₃`, at the rate `-(det A / 2) (∑ⱼ xⱼ / uⱼ) ∑ᵢ (T(x)ᵢ - T(n)ᵢ)²`
(`hasDerivAt_lyapunovFunction`), a continuous function on `S₃` that is positive at every point of
`S₃` other than `z`. A solution
with `x(0) ≠ z` stays at a positive distance from `z`, where by compactness this rate is at least
some `η > 0`, so `V(x(t)) ≥ V(x(0)) + η t`. As `V` is bounded on each compact set
`{y ∈ S₃ | ∏ᵢ yᵢ ≥ ε}` with `ε > 0`, `∏ᵢ xᵢ(t) → 0`.

For the cluster points, let `j` be the strategy that beats `i` and `k` the third one, so that the
edge `xₖ = 0` runs from `eᵢ` to `eⱼ` (`e₁ → e₂ → e₃ → e₁`; Lean indices `0 → 1 → 2 → 0`). Let
`c > 0` be at most every `aᵢ` and `bᵢ`, `M = ∑ᵢ (aᵢ + bᵢ)` and `r = c / (4 M)`. On `S₃`:

* where `xₖ ≤ r`, `log xⱼ - log xᵢ` grows at the rate `(A x)ⱼ - (A x)ᵢ ≥ c / 2`, while the rate
  of `log xₖ` is at most `2 M` in absolute value. So if a point inside the edge is a cluster point,
  then, by the intermediate value theorem, so is every point inside the edge, and, as the cluster
  points form a closed set, so is every point of the edge;
* where `xⱼ ≤ r` and `xₖ ≤ r`, near `eᵢ`, moreover `xₖ / xᵢ` does not increase, so each time the
  solution comes close to `eᵢ` it leaves that region through `xⱼ = r`, with `xₖ` small. So if `eᵢ`
  is a cluster point, then so is a point inside the edge from `eᵢ` to `eⱼ`, hence every point of
  that edge, `eⱼ` included.

A cluster point exists by compactness of `S₃`, and it lies in the boundary as `∏ᵢ xᵢ(t) → 0`: it
is a vertex or lies inside an edge, so some vertex is a cluster point, and then every vertex and
every point of every edge is one. Hofbauer and Sigmund (2003) state the theorem without proof,
citing Zeeman (1980), which was not read; this proof is derived here.

## References

* E. C. Zeeman, *Population dynamics from game theory*, in *Global Theory of Dynamical Systems*,
  Lecture Notes in Math. 819, Springer (1980).
* J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40
  (2003), 479–519, doi:10.1090/S0273-0979-03-00988-1, §2.4 and Theorem 2.
-/

@[expose] public section

namespace Domains.Biology.Ecology.RockPaperScissors

open Matrix Filter Topology Set
open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

variable {a b : Fin 3 → ℝ}

/-- **Boundary of the simplex.** `z` is in the boundary of the simplex `S₃`: it is a point of the
simplex (`IsMixed z`: every `zᵢ ≥ 0` and `∑ zᵢ = 1`) and some coordinate vanishes. For `S₃` this
is the heteroclinic cycle `e₁ → e₂ → e₃ → e₁`. -/
def InBoundary (z : Fin 3 → ℝ) : Prop := IsMixed z ∧ ∃ i, z i = 0

/-! ### The product of the frequencies tends to `0` -/

-- For `aᵢ, bᵢ > 0` and `det A ≤ 0`, `lyapunovRate a b` is nonpositive on `S₃`.
private lemma lyapunovRate_nonpos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det ≤ 0) {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) : lyapunovRate a b x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (sum_div_lyapunovWeight_pos_of_mem ha hb hx0 hx1).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

-- For `aᵢ, bᵢ > 0` and `det A < 0`, `lyapunovRate a b` is negative at every point of `S₃` other
-- than `n / ∑ⱼ nⱼ`.
private lemma lyapunovRate_neg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det < 0) {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hne : x ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) : lyapunovRate a b x < 0 := by
  have hS := sum_div_lyapunovWeight_pos_of_mem ha hb hx0 hx1
  obtain ⟨i, hi⟩ : ∃ i, lyapunovPoint a b x i ≠ lyapunovPoint a b (restWeight a b) i := by
    by_contra h
    push Not at h
    exact hne (eq_of_lyapunovPoint_eq ha hb hx1 hS.ne' (funext h))
  have hQ : 0 < ∑ i, (lyapunovPoint a b x i - lyapunovPoint a b (restWeight a b) i) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.2 hi)⟩
  have hd : (rpsMatrix a b).det / 2 < 0 := by linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hS) hQ

-- For `aᵢ, bᵢ > 0`, along a solution in the positive orthant on `[0, ∞)`, if `lyapunovRate a b` is
-- at most `-c` at all times `s ≥ 0`, then `V(x(s)) - c s` is nondecreasing on `[0, ∞)`.
private lemma monotoneOn_lyapunovFunction_sub (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x)
    (hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i) (c : ℝ)
    (hc : ∀ s, 0 ≤ s → lyapunovRate a b (x s) ≤ -c) :
    MonotoneOn (fun s => lyapunovFunction a b (x s) - c * s) (Ici 0) := by
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => lyapunovFunction a b (x s) - c * s)
      (-lyapunovRate a b (x s) - c) s := fun s hs => by
    have := (hasDerivAt_lyapunovFunction ha hb hx hs (hpos s hs)).fun_sub
      ((hasDerivAt_id' s).const_mul c)
    convert this using 1
    simp only [lyapunovRate]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
  have := hc s (interior_subset hs)
  linarith

-- For `aᵢ, bᵢ > 0` and `det A < 0`, along every solution starting in the interior of `S₃` at a
-- point other than the interior rest point `z`, `∏ᵢ xᵢ(t) → 0`: `V(x(t))` grows at least linearly,
-- and `V` is bounded on each compact set `{y ∈ S₃ | ∏ yᵢ ≥ ε}` of the positive orthant.
private lemma tendsto_prod_of_det_neg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det < 0) {z : Fin 3 → ℝ} (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) {x : ℝ → Fin 3 → ℝ}
    (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x) (hx0 : InInterior (x 0))
    (hne : x 0 ≠ z) : Tendsto (fun t => ∏ i, x t i) atTop (𝓝 0) := by
  have hzeq := eq_restWeight_div_of_isRestPoint ha hb hz hrest
  have hf := Replicator.continuous_mulVec_fitness (rpsMatrix a b)
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i => hx.pos_of_pos hf (hx0.1 i) hs
  have hsimp : ∀ s, 0 ≤ s → (∀ i, 0 ≤ x s i) ∧ ∑ i, x s i = 1 := fun s hs =>
    hx.mem_simplex hf (fun i => (hx0.1 i).le) hx0.2 hs
  have hVz : lyapunovFunction a b z = 0 := by
    rw [hzeq]
    exact lyapunovFunction_restWeight_div ha hb
  have hV0 : 0 < lyapunovFunction a b (x 0) :=
    lyapunovFunction_pos ha hb hx0.1 hx0.2 (hzeq ▸ hne)
  -- `V(x(s))` does not decrease, so the solution stays outside a ball around `z` on which
  -- `V < V(x(0))`.
  have hmono := monotoneOn_lyapunovFunction_sub ha hb hx hpos 0 fun s hs => by
    rw [neg_zero]
    exact lyapunovRate_nonpos ha hb hdet.le (hsimp s hs).1 (hsimp s hs).2
  obtain ⟨ρ, hρ, hρV⟩ :=
    Metric.continuousAt_iff.1 (continuousAt_lyapunovFunction ha hb hz.1) _ hV0
  have hfar : ∀ s, 0 ≤ s → ρ ≤ ‖x s - z‖ := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have h1 := hρV (x := x s) (by rwa [dist_eq_norm])
    rw [hVz, Real.dist_eq, sub_zero] at h1
    have h2 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simp only [zero_mul, sub_zero] at h2
    linarith [le_abs_self (lyapunovFunction a b (x s))]
  -- On the points of `S₃` at distance at least `ρ` from `z`, `lyapunovRate a b ≤ -η` for some
  -- `η > 0`.
  have hK : IsCompact ({y : Fin 3 → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} ∩ {y | ρ ≤ ‖y - z‖}) :=
    (MathlibExt.Analysis.Convex.ConstrainedOptimization.isCompact_simplex 3).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le'
    ((continuousOn_lyapunovRate ha hb).neg.mono inter_subset_left) fun y hy =>
      neg_pos.2 (lyapunovRate_neg ha hb hdet hy.1.1 hy.1.2 fun h => by
        have hyρ : ρ ≤ ‖y - z‖ := hy.2
        rw [h, ← hzeq, sub_self, norm_zero] at hyρ
        exact hρ.not_ge hyρ)
  have hlin := monotoneOn_lyapunovFunction_sub ha hb hx hpos η fun s hs => by
    have := hηK (x s) ⟨hsimp s hs, hfar s hs⟩
    simp only [Pi.neg_apply] at this
    linarith
  -- On `{y ∈ S₃ | ∏ yᵢ ≥ ε}`, a compact subset of the positive orthant, `V` is at most some `L`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hKε : IsCompact ({y : Fin 3 → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} ∩
      {y | ε ≤ ∏ i, y i}) :=
    (MathlibExt.Analysis.Convex.ConstrainedOptimization.isCompact_simplex 3).inter_right
      (isClosed_le continuous_const (continuous_finsetProd _ fun i _ => continuous_apply i))
  have hKpos : {y : Fin 3 → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} ∩ {y | ε ≤ ∏ i, y i} ⊆
      {y | ∀ i, 0 < y i} := by
    intro y hy i
    refine lt_of_le_of_ne (hy.1.1 i) fun h => ?_
    have hy2 : ε ≤ ∏ i, y i := hy.2
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at hy2
    exact hε.not_ge hy2
  obtain ⟨L, hL⟩ := hKε.bddAbove_image ((continuousOn_lyapunovFunction ha hb).mono hKpos)
  refine ⟨max 0 ((L - lyapunovFunction a b (x 0)) / η + 1), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htL : (L - lyapunovFunction a b (x 0)) / η + 1 ≤ t := (le_max_right _ _).trans ht
  have hgrow := hlin (mem_Ici.2 le_rfl) (mem_Ici.2 ht0) ht0
  simp only [mul_zero, sub_zero] at hgrow
  have hηt : L - lyapunovFunction a b (x 0) + η ≤ η * t := by
    have := mul_le_mul_of_nonneg_left htL hη.le
    rwa [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at this
  have hVt : L < lyapunovFunction a b (x t) := by linarith
  have hprod_pos : 0 < ∏ i, x t i := Finset.prod_pos fun i _ => hpos t ht0 i
  have hlt : ∏ i, x t i < ε := by
    by_contra hge
    push Not at hge
    exact hVt.not_ge (hL ⟨x t, ⟨hsimp t ht0, hge⟩, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_pos hprod_pos]
  exact hlt

/-! ### Cluster points near the edges and vertices of `S₃` -/

-- Three distinct indices exhaust `Fin 3`.
private lemma eq_or_eq_or_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all

-- For three distinct indices, `∑ₘ yₘ = yᵢ + yⱼ + yₖ`.
private lemma sum_eq_add_add_of_ne {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (y : Fin 3 → ℝ) : ∑ m, y m = y i + y j + y k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring

-- `q` is a cluster point of `x(t)` as `t → ∞` exactly when, for every `ε > 0` and every `T`, some
-- `t ≥ T` has `‖x(t) - q‖ < ε` (sup norm).
private lemma mapClusterPt_atTop_iff {x : ℝ → Fin 3 → ℝ} {q : Fin 3 → ℝ} :
    MapClusterPt q atTop x ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t ≥ T, ‖x t - q‖ < ε := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  simp only [frequently_atTop, Metric.mem_ball, dist_eq_norm]

-- For any fitness `f`, along a solution of the replicator equation, at a time `t ≥ 0` with
-- `xᵢ(t) > 0`, `log xᵢ` has derivative `fᵢ(x(t)) - f̄(x(t))`.
private lemma hasDerivAt_log_of_isSolution {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : Replicator.IsSolution f x) {t : ℝ} (ht : 0 ≤ t) {i : Fin 3} (hpos : 0 < x t i) :
    HasDerivAt (fun s => Real.log (x s i)) (f (x t) i - Replicator.meanFitness f (x t)) t := by
  have := (hx.hasDerivAt i t ht).log hpos.ne'
  convert this using 1
  field_simp

-- Edge step. For any fitness `f` and distinct indices `i, j, k`, let `x` solve the replicator
-- equation with every `xₘ(t) > 0` and `∑ₘ xₘ(t) = 1` for `t ≥ 0`. Suppose that for `t ≥ 0`,
-- `|fₖ(x(t)) - f̄(x(t))| ≤ K`, and `fⱼ(x(t)) - fᵢ(x(t)) ≥ κ > 0` whenever `xₖ(t) ≤ δ`, for some
-- `δ > 0`. If a point `q` with `qₖ = 0` and `qᵢ, qⱼ > 0` is a cluster point of `x(t)` as `t → ∞`,
-- then so is every point `q'` with `q'ₖ = 0`, `q'ᵢ, q'ⱼ > 0` and `q'ᵢ + q'ⱼ = 1`: near `q`, the
-- coordinate `xₖ` stays small for a bounded time, during which `log xⱼ - log xᵢ` sweeps past its
-- value at `q'`.
private lemma mapClusterPt_of_mapClusterPt_edge {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : Replicator.IsSolution f x) (hpos : ∀ t, 0 ≤ t → ∀ m, 0 < x t m)
    (hsum : ∀ t, 0 ≤ t → ∑ m, x t m = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {K κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hK : ∀ t, 0 ≤ t → |f (x t) k - Replicator.meanFitness f (x t)| ≤ K)
    (hrate : ∀ t, 0 ≤ t → x t k ≤ δ → κ ≤ f (x t) j - f (x t) i)
    {q : Fin 3 → ℝ} (hq : MapClusterPt q atTop x) (hqk : q k = 0) (hqi : 0 < q i)
    (hqj : 0 < q j) {q' : Fin 3 → ℝ} (hq'k : q' k = 0) (hq'i : 0 < q' i) (hq'j : 0 < q' j)
    (hq'1 : q' i + q' j = 1) : MapClusterPt q' atTop x := by
  rw [mapClusterPt_atTop_iff] at hq ⊢
  intro ε hε T
  set c := Real.log (q j) - Real.log (q i) with hc
  set c' := Real.log (q' j) - Real.log (q' i) with hc'
  set τ := (|c' - c| + 1) / κ with hτdef
  have hτ : 0 < τ := div_pos (by positivity) hκ
  have hτκ : κ * τ = |c' - c| + 1 := by
    rw [hτdef]
    field_simp
  set δ' := min ε δ with hδ'def
  have hδ' : 0 < δ' := lt_min hε hδ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 le_rfl)
  set η := δ' * Real.exp (-(K * τ)) with hηdef
  have hη : 0 < η := mul_pos hδ' (Real.exp_pos _)
  have hψ : ContinuousAt (fun y : Fin 3 → ℝ => Real.log (y j) - Real.log (y i)) q :=
    ((Real.continuousAt_log hqj.ne').comp (f := fun y : Fin 3 → ℝ => y j)
      (continuous_apply j).continuousAt).sub
      ((Real.continuousAt_log hqi.ne').comp (f := fun y : Fin 3 → ℝ => y i)
        (continuous_apply i).continuousAt)
  obtain ⟨θ, hθ, hθψ⟩ := Metric.continuousAt_iff.1 hψ 1 one_pos
  obtain ⟨t, ht, hxt⟩ := hq (min θ η) (lt_min hθ hη) (max T 0 + τ)
  have ht0 : 0 ≤ t - τ := by linarith [le_max_right T 0]
  have htT : T ≤ t - τ := by linarith [le_max_left T 0]
  -- At time `t`, `log xⱼ - log xᵢ` is within `1` of `c`, and `xₖ(t) < η`.
  have hψt : |Real.log (x t j) - Real.log (x t i) - c| < 1 := by
    have := hθψ (x := x t) (by rw [dist_eq_norm]; exact hxt.trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hkt : x t k < η := by
    have h1 : ‖(x t - q) k‖ ≤ ‖x t - q‖ := norm_le_pi_norm (x t - q) k
    rw [Pi.sub_apply, hqk, sub_zero, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans_lt (h1.trans_lt (hxt.trans_le (min_le_right _ _)))
  -- On `[t - τ, t + τ]`, `log xₖ` moves by at most `K τ`, so `xₖ < δ'`.
  have hk : ∀ s ∈ Icc (t - τ) (t + τ), x s k < δ' := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans hs.1
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Real.log (x s k))
      (f' := fun s => f (x s) k - Replicator.meanFitness f (x s)) (s := Ici 0)
      (fun u hu => (hasDerivAt_log_of_isSolution hx hu (hpos u hu k)).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact hK u hu) (convex_Ici 0)
      (mem_Ici.2 (by linarith : (0 : ℝ) ≤ t)) (mem_Ici.2 hs0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hst : |s - t| ≤ τ := abs_sub_le_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hlog : Real.log (x s k) ≤ Real.log (x t k) + K * τ := by
      have h1 := (le_abs_self _).trans hmv
      have h2 := mul_le_mul_of_nonneg_left hst hK0
      linarith
    calc x s k = Real.exp (Real.log (x s k)) := (Real.exp_log (hpos s hs0 k)).symm
      _ ≤ Real.exp (Real.log (x t k) + K * τ) := Real.exp_le_exp.2 hlog
      _ = x t k * Real.exp (K * τ) := by
        rw [Real.exp_add, Real.exp_log (hpos t (by linarith) k)]
      _ < η * Real.exp (K * τ) := mul_lt_mul_of_pos_right hkt (Real.exp_pos _)
      _ = δ' := by rw [hηdef, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- There `log xⱼ - log xᵢ` grows at rate at least `κ`.
  have hψd : ∀ s, 0 ≤ s → HasDerivAt (fun s => Real.log (x s j) - Real.log (x s i))
      (f (x s) j - f (x s) i) s := fun s hs => by
    have := (hasDerivAt_log_of_isSolution hx hs (hpos s hs j)).sub
      (hasDerivAt_log_of_isSolution hx hs (hpos s hs i))
    convert this using 1
    ring
  have hd : ∀ s ∈ Icc (t - τ) (t + τ), HasDerivAt
      (fun s => Real.log (x s j) - Real.log (x s i) - κ * s) (f (x s) j - f (x s) i - κ) s :=
    fun s hs => ((hψd s (ht0.trans hs.1)).sub ((hasDerivAt_id' s).const_mul κ)).congr_deriv
      (by ring)
  have hmono : MonotoneOn (fun s => Real.log (x s j) - Real.log (x s i) - κ * s)
      (Icc (t - τ) (t + τ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    have := hrate s (ht0.trans hs'.1) ((hk s hs').le.trans (min_le_right _ _))
    linarith
  have h1 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : t - τ ≤ t)
  have h2 := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t ≤ t + τ)
  simp only at h1 h2
  have hψt' := abs_lt.1 hψt
  have hlo : Real.log (x (t - τ) j) - Real.log (x (t - τ) i) ≤ c' := by
    linarith [neg_abs_le (c' - c)]
  have hhi : c' ≤ Real.log (x (t + τ) j) - Real.log (x (t + τ) i) := by
    linarith [le_abs_self (c' - c)]
  have hcont : ContinuousOn (fun s => Real.log (x s j) - Real.log (x s i))
      (Icc (t - τ) (t + τ)) :=
    fun s hs => (hψd s (ht0.trans hs.1)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hhi⟩
  refine ⟨s, by linarith [hs.1], ?_⟩
  -- At time `s`, `xⱼ / xᵢ = q'ⱼ / q'ᵢ`, so `‖x(s) - q'‖ ≤ xₖ(s) < δ' ≤ ε`.
  have hs0 : 0 ≤ s := ht0.trans hs.1
  have hxs := hpos s hs0
  have hsum3 : x s i + x s j + x s k = 1 := by
    rw [← sum_eq_add_add_of_ne hij hjk hik]
    exact hsum s hs0
  have hratio : x s j * q' i = x s i * q' j := by
    refine Real.log_injOn_pos (mem_Ioi.2 (mul_pos (hxs j) hq'i))
      (mem_Ioi.2 (mul_pos (hxs i) hq'j)) ?_
    simp only at hψs
    rw [Real.log_mul (hxs j).ne' hq'i.ne', Real.log_mul (hxs i).ne' hq'j.ne']
    linarith
  have hi' : x s i - q' i = -(q' i * x s k) := by
    linear_combination (q' i) * hsum3 - (x s i) * hq'1 - hratio
  have hj' : x s j - q' j = -(q' j * x s k) := by
    linear_combination (q' j) * hsum3 - (x s j) * hq'1 + hratio
  have hq'i1 : q' i ≤ 1 := by linarith
  have hq'j1 : q' j ≤ 1 := by linarith
  have hnorm : ‖x s - q'‖ ≤ x s k := by
    refine (pi_norm_le_iff_of_nonneg (hxs k).le).2 fun m => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases eq_or_eq_or_eq_of_ne hij hjk hik m with rfl | rfl | rfl
    · rw [hi', abs_neg, abs_of_nonneg (mul_nonneg hq'i.le (hxs _).le)]
      exact mul_le_of_le_one_left (hxs _).le hq'i1
    · rw [hj', abs_neg, abs_of_nonneg (mul_nonneg hq'j.le (hxs _).le)]
      exact mul_le_of_le_one_left (hxs _).le hq'j1
    · rw [hq'k, sub_zero, abs_of_pos (hxs _)]
  exact hnorm.trans_lt ((hk s hs).trans_le (min_le_left _ _))

-- Vertex step. For any fitness `f` and distinct indices `i, j, k`, let `x` solve the replicator
-- equation with every `xₘ(t) > 0` and `∑ₘ xₘ(t) = 1` for `t ≥ 0`, and let `0 < r ≤ 1/4`. Suppose
-- that for `t ≥ 0` with `xⱼ(t) ≤ r` and `xₖ(t) ≤ r` (near the vertex `eᵢ`),
-- `fⱼ(x(t)) - fᵢ(x(t)) ≥ κ > 0` and `fₖ(x(t)) - fᵢ(x(t)) ≤ 0`. If the vertex `e` with `eᵢ = 1`,
-- `eⱼ = eₖ = 0` is a cluster point of `x(t)` as `t → ∞`, then so is a point `q` with `qₖ = 0` and
-- `qᵢ, qⱼ > 0`: each time the solution comes close to `e`, it leaves the region where `xⱼ, xₖ < r`
-- through `xⱼ = r`, with `xₖ / xᵢ` no larger than on arrival.
private lemma exists_mapClusterPt_of_mapClusterPt_vertex {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution f x) (hpos : ∀ t, 0 ≤ t → ∀ m, 0 < x t m)
    (hsum : ∀ t, 0 ≤ t → ∑ m, x t m = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hrate : ∀ t, 0 ≤ t → x t j ≤ r → x t k ≤ r →
      κ ≤ f (x t) j - f (x t) i ∧ f (x t) k - f (x t) i ≤ 0)
    {e : Fin 3 → ℝ} (he : MapClusterPt e atTop x) (hei : e i = 1) (hej : e j = 0)
    (hek : e k = 0) :
    ∃ q : Fin 3 → ℝ, MapClusterPt q atTop x ∧ q k = 0 ∧ 0 < q i ∧ 0 < q j ∧ q i + q j = 1 := by
  set q : Fin 3 → ℝ := fun m => if m = i then 1 - r else if m = j then r else 0 with hqdef
  have hqi : q i = 1 - r := by simp [hqdef]
  have hqj : q j = r := by simp [hqdef, hij.symm]
  have hqk : q k = 0 := by simp [hqdef, hik.symm, hjk.symm]
  refine ⟨q, ?_, hqk, by rw [hqi]; linarith, by rw [hqj]; exact hr, by rw [hqi, hqj]; ring⟩
  have hcontAt : ∀ s, 0 ≤ s → ContinuousAt x s := fun s hs =>
    continuousAt_pi.2 fun m => (hx.hasDerivAt m s hs).continuousAt
  have hsum3 : ∀ s, 0 ≤ s → x s i + x s j + x s k = 1 := fun s hs => by
    rw [← sum_eq_add_add_of_ne hij hjk hik]
    exact hsum s hs
  rw [mapClusterPt_atTop_iff] at he ⊢
  intro ε hε T
  set η := min ε r / 4 with hηdef
  have hη : 0 < η := by positivity
  have hηr : η ≤ r / 4 := by rw [hηdef]; linarith [min_le_right ε r]
  have hηε : η ≤ ε / 4 := by rw [hηdef]; linarith [min_le_left ε r]
  obtain ⟨t, ht, hxt⟩ := he η hη (max T 0)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hcoord : ∀ m, |x t m - e m| < η := fun m => by
    have := norm_le_pi_norm (x t - e) m
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt hxt
  have hjt : x t j < η := by
    have := hcoord j
    rw [hej, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hkt : x t k < η := by
    have := hcoord k
    rw [hek, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hit : 1 / 2 < x t i := by
    have := hcoord i
    rw [hei] at this
    linarith [neg_abs_le (x t i - 1)]
  -- The times `s ≥ t` at which the solution is outside the region `xⱼ, xₖ < r`.
  set S := Ici t ∩ {s | r ≤ x s j ∨ r ≤ x s k} with hSdef
  have hSclosed : IsClosed S := by
    have hc : ContinuousOn x (Ici t) := fun s hs => (hcontAt s (ht0.trans hs)).continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed isClosed_Ici
      ((isClosed_le continuous_const (continuous_apply j)).union
        (isClosed_le continuous_const (continuous_apply k)))
  have hψd : ∀ s, 0 ≤ s → HasDerivAt (fun s => Real.log (x s j) - Real.log (x s i))
      (f (x s) j - f (x s) i) s := fun s hs => by
    have := (hasDerivAt_log_of_isSolution hx hs (hpos s hs j)).sub
      (hasDerivAt_log_of_isSolution hx hs (hpos s hs i))
    convert this using 1
    ring
  -- The solution leaves that region: inside it `log xⱼ - log xᵢ < 0` grows at rate at least `κ`.
  have hSne : S.Nonempty := by
    by_contra hS
    have hin : ∀ s, t ≤ s → x s j < r ∧ x s k < r := fun s hs => by
      by_contra h
      rw [not_and_or, not_lt, not_lt] at h
      exact hS ⟨s, hs, h⟩
    have hd : ∀ s ∈ Ici t, HasDerivAt
        (fun s => Real.log (x s j) - Real.log (x s i) - κ * s) (f (x s) j - f (x s) i - κ) s :=
      fun s hs => ((hψd s (ht0.trans hs)).sub ((hasDerivAt_id' s).const_mul κ)).congr_deriv
        (by ring)
    have hmono : MonotoneOn (fun s => Real.log (x s j) - Real.log (x s i) - κ * s) (Ici t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
      have hs' : t ≤ s := interior_subset hs
      have := (hrate s (ht0.trans hs') (hin s hs').1.le (hin s hs').2.le).1
      linarith
    set s₁ := t + |Real.log (x t j) - Real.log (x t i)| / κ + 1 with hs₁def
    have hts₁ : t ≤ s₁ := by
      have : 0 ≤ |Real.log (x t j) - Real.log (x t i)| / κ := by positivity
      linarith
    have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hts₁) hts₁
    simp only at h1
    have hκs : κ * (s₁ - t) = |Real.log (x t j) - Real.log (x t i)| + κ := by
      rw [hs₁def]
      field_simp
      ring
    have hneg : Real.log (x s₁ j) - Real.log (x s₁ i) < 0 := by
      have hs₁0 : 0 ≤ s₁ := ht0.trans hts₁
      have h3 := hsum3 s₁ hs₁0
      have h4 := hin s₁ hts₁
      have hlt : x s₁ j < x s₁ i := by linarith [(hpos s₁ hs₁0 k)]
      linarith [Real.log_lt_log (hpos s₁ hs₁0 j) hlt]
    linarith [neg_abs_le (Real.log (x t j) - Real.log (x t i))]
  -- The first such time `s₁`.
  have hSbdd : BddBelow S := ⟨t, fun s hs => hs.1⟩
  set s₁ := sInf S with hs₁def
  have hs₁S : s₁ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hts₁ : t ≤ s₁ := hs₁S.1
  have hs₁0 : 0 ≤ s₁ := ht0.trans hts₁
  have hbefore : ∀ s, t ≤ s → s < s₁ → x s j < r ∧ x s k < r := fun s hts hs => by
    by_contra h
    rw [not_and_or, not_lt, not_lt] at h
    exact (csInf_le hSbdd ⟨hts, h⟩).not_gt hs
  have hts₁' : t < s₁ := by
    refine lt_of_le_of_ne hts₁ fun h => ?_
    have h' := hs₁S.2
    rw [← h] at h'
    rcases h' with h' | h' <;> linarith
  -- Before `s₁`, `log xₖ - log xᵢ` does not increase.
  have hφd : ∀ s, 0 ≤ s → HasDerivAt (fun s => Real.log (x s k) - Real.log (x s i))
      (f (x s) k - f (x s) i) s := fun s hs => by
    have := (hasDerivAt_log_of_isSolution hx hs (hpos s hs k)).sub
      (hasDerivAt_log_of_isSolution hx hs (hpos s hs i))
    convert this using 1
    ring
  have hanti : AntitoneOn (fun s => Real.log (x s k) - Real.log (x s i)) (Icc t s₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hφd s (ht0.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => (hφd s (ht0.trans (interior_subset hs).1)).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have h := hbefore s hs.1.le hs.2
    exact (hrate s (ht0.trans hs.1.le) h.1.le h.2.le).2
  have hφ := hanti ⟨le_rfl, hts₁⟩ ⟨hts₁, le_rfl⟩ hts₁
  simp only at hφ
  -- So `xₖ(s₁) ≤ xₖ(t) / xᵢ(t) < 2 η`.
  have hxs := hpos s₁ hs₁0
  have hxi1 : x s₁ i ≤ 1 := by linarith [hsum3 s₁ hs₁0, hxs j, hxs k]
  have hks₁ : x s₁ k < 2 * η := by
    have hlogi : Real.log (x s₁ i) ≤ 0 := Real.log_nonpos (hxs i).le hxi1
    have hle : Real.log (x s₁ k) ≤ Real.log (x t k / x t i) := by
      rw [Real.log_div (hpos t ht0 k).ne' (hpos t ht0 i).ne']
      linarith
    have h1 : x s₁ k ≤ x t k / x t i := by
      rwa [Real.log_le_log_iff (hxs k) (div_pos (hpos t ht0 k) (hpos t ht0 i))] at hle
    have h2 : x t k / x t i < 2 * η := by
      rw [div_lt_iff₀ (hpos t ht0 i)]
      nlinarith
    exact h1.trans_lt h2
  -- And `xⱼ(s₁) = r`: at least `r` since `s₁ ∈ S` and `xₖ(s₁) < r`, at most `r` by continuity.
  have hjle : x s₁ j ≤ r := by
    have hlim : Tendsto (fun s => x s j) (𝓝[<] s₁) (𝓝 (x s₁ j)) :=
      ((hx.hasDerivAt j s₁ hs₁0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hts₁'] with s hs
    exact (hbefore s hs.1.le hs.2).1.le
  have hjge : r ≤ x s₁ j := by
    rcases hs₁S.2 with h | h
    · exact h
    · linarith
  have hj : x s₁ j = r := le_antisymm hjle hjge
  refine ⟨s₁, (le_max_left _ _).trans (ht.trans hts₁), ?_⟩
  have hnorm : ‖x s₁ - q‖ ≤ x s₁ k := by
    refine (pi_norm_le_iff_of_nonneg (hxs k).le).2 fun m => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases eq_or_eq_or_eq_of_ne hij hjk hik m with rfl | rfl | rfl
    · have h3 := hsum3 s₁ hs₁0
      rw [hqi, show x s₁ m - (1 - r) = -x s₁ k by linarith, abs_neg, abs_of_pos (hxs k)]
    · rw [hqj, hj, sub_self, abs_zero]
      exact (hxs k).le
    · rw [hqk, sub_zero, abs_of_pos (hxs _)]
  calc ‖x s₁ - q‖ ≤ x s₁ k := hnorm
    _ < 2 * η := hks₁
    _ < ε := by linarith

-- For distinct indices `i, j, k`: if every point `q'` with `q'ₖ = 0`, `q'ᵢ, q'ⱼ > 0` and
-- `q'ᵢ + q'ⱼ = 1` is a cluster point of `x(t)` as `t → ∞`, then so is every point `y` of `S₃` with
-- `yₖ = 0`, as the cluster points form a closed set.
private lemma mapClusterPt_of_forall_edge {x : ℝ → Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k)
    (hopen : ∀ q' : Fin 3 → ℝ, q' k = 0 → 0 < q' i → 0 < q' j → q' i + q' j = 1 →
      MapClusterPt q' atTop x)
    {y : Fin 3 → ℝ} (hy : IsMixed y) (hyk : y k = 0) : MapClusterPt y atTop x := by
  set m : Fin 3 → ℝ := fun l => if l = k then 0 else 1 / 2 with hmdef
  have hmi : m i = 1 / 2 := by simp [hmdef, hik]
  have hmj : m j = 1 / 2 := by simp [hmdef, hjk]
  have hmk : m k = 0 := by simp [hmdef]
  have hyij : y i + y j = 1 := by
    have := sum_eq_add_add_of_ne hij hjk hik y
    rw [hy.2, hyk] at this
    linarith
  have hlim : Tendsto (fun s : ℝ => (1 - s) • y + s • m) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous fun s : ℝ => (1 - s) • y + s • m := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  refine (isClosed_setOfPred_clusterPt (f := map x atTop)).mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  refine hopen _ ?_ ?_ ?_ ?_
  · simp [hyk, hmk]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmi]
    nlinarith [hy.1 i, hs.1, hs.2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmj]
    nlinarith [hy.1 j, hs.1, hs.2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmi, hmj]
    linear_combination (1 - s) * hyij

-- The edge step and the closedness of the set of cluster points together, under the hypotheses of
-- the edge step with `δ = r`: if a point `q` with `qₖ = 0` and `qᵢ, qⱼ > 0` is a cluster point,
-- every point `y` of `S₃` with `yₖ = 0` is one.
private lemma mapClusterPt_of_mapClusterPt_openEdge {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution f x) (hpos : ∀ t, 0 ≤ t → ∀ m, 0 < x t m)
    (hsum : ∀ t, 0 ≤ t → ∑ m, x t m = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {K κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hK : ∀ t, 0 ≤ t → |f (x t) k - Replicator.meanFitness f (x t)| ≤ K)
    (hE : ∀ t, 0 ≤ t → x t k ≤ r → κ ≤ f (x t) j - f (x t) i)
    {q : Fin 3 → ℝ} (hq : MapClusterPt q atTop x) (hqk : q k = 0) (hqi : 0 < q i)
    (hqj : 0 < q j) {y : Fin 3 → ℝ} (hy : IsMixed y) (hyk : y k = 0) :
    MapClusterPt y atTop x :=
  mapClusterPt_of_forall_edge hij hjk hik (fun _ hq'k hq'i hq'j hq'1 =>
    mapClusterPt_of_mapClusterPt_edge hx hpos hsum hij hjk hik hκ hr hK hE hq hqk hqi hqj hq'k
      hq'i hq'j hq'1) hy hyk

-- With the vertex step: if moreover `fₖ - fᵢ ≤ 0` near the vertex `eᵢ` (where `xⱼ, xₖ ≤ r ≤ 1/4`)
-- and `eᵢ` is a cluster point, every point `y` of `S₃` with `yₖ = 0` is one.
private lemma mapClusterPt_of_mapClusterPt_vertex {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution f x) (hpos : ∀ t, 0 ≤ t → ∀ m, 0 < x t m)
    (hsum : ∀ t, 0 ≤ t → ∑ m, x t m = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {K κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hK : ∀ t, 0 ≤ t → |f (x t) k - Replicator.meanFitness f (x t)| ≤ K)
    (hE : ∀ t, 0 ≤ t → x t k ≤ r → κ ≤ f (x t) j - f (x t) i)
    (hV : ∀ t, 0 ≤ t → x t j ≤ r → x t k ≤ r → f (x t) k - f (x t) i ≤ 0)
    {e : Fin 3 → ℝ} (he : MapClusterPt e atTop x) (hei : e i = 1) (hej : e j = 0)
    (hek : e k = 0) {y : Fin 3 → ℝ} (hy : IsMixed y) (hyk : y k = 0) :
    MapClusterPt y atTop x := by
  obtain ⟨q, hq, hqk, hqi, hqj, -⟩ := exists_mapClusterPt_of_mapClusterPt_vertex hx hpos hsum hij
    hjk hik hκ hr hr4 (fun t ht hj hk => ⟨hE t ht hk, hV t ht hj hk⟩) he hei hej hek
  exact mapClusterPt_of_mapClusterPt_openEdge hx hpos hsum hij hjk hik hκ hr hK hE hq hqk hqi hqj
    hy hyk

/-! ### The rock–paper–scissors rates near the boundary -/

-- For `aᵢ, bᵢ > 0`, some `c > 0` is at most every `aᵢ` and every `bᵢ`.
private lemma exists_pos_le_forall (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ c > 0, ∀ i, c ≤ a i ∧ c ≤ b i := by
  refine ⟨min (min (a 0) (min (a 1) (a 2))) (min (b 0) (min (b 1) (b 2))),
    lt_min (lt_min (ha 0) (lt_min (ha 1) (ha 2))) (lt_min (hb 0) (lt_min (hb 1) (hb 2))),
    fun i => ?_⟩
  fin_cases i <;> simp

-- Near an edge: for `c > 0`, `p, q ≥ c`, `0 ≤ s ≤ M`, `c ≤ M` and `y₁, y₂, y₃ ≥ 0` with
-- `y₁ + y₂ + y₃ = 1` and `y₃ ≤ c / (4 M)`, `p y₁ + q y₂ - s y₃ ≥ c / 2`.
private lemma edge_rate_arith {c M p q s y₁ y₂ y₃ : ℝ} (hc : 0 < c) (hcM : c ≤ M) (hp : c ≤ p)
    (hq : c ≤ q) (hsM : s ≤ M) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hy₃ : 0 ≤ y₃)
    (hsum : y₁ + y₂ + y₃ = 1) (hsmall : y₃ ≤ c / (4 * M)) :
    c / 2 ≤ p * y₁ + q * y₂ - s * y₃ := by
  have hM : 0 < M := hc.trans_le hcM
  have h1 : c * y₁ ≤ p * y₁ := mul_le_mul_of_nonneg_right hp hy₁
  have h2 : c * y₂ ≤ q * y₂ := mul_le_mul_of_nonneg_right hq hy₂
  have h3 : s * y₃ ≤ M * y₃ := mul_le_mul_of_nonneg_right hsM hy₃
  have h4 : M * y₃ ≤ c / 4 := by
    have := mul_le_mul_of_nonneg_left hsmall hM.le
    rwa [show M * (c / (4 * M)) = c / 4 by field_simp] at this
  have h5 : c * y₃ ≤ M * y₃ := mul_le_mul_of_nonneg_right hcM hy₃
  have h6 : c * y₁ + c * y₂ + c * y₃ = c := by rw [← mul_add, ← mul_add, hsum, mul_one]
  linarith

-- Near a vertex: for `c > 0`, `p ≥ c`, `s ≤ M`, `u ≥ 0`, `c ≤ M` and `y₁, y₂, y₃ ≥ 0` with
-- `y₁ + y₂ + y₃ = 1` and `y₂, y₃ ≤ c / (4 M)`, `-p y₁ + s y₂ - u y₃ ≤ 0`.
private lemma vertex_rate_arith {c M p s u y₁ y₂ y₃ : ℝ} (hc : 0 < c) (hcM : c ≤ M) (hp : c ≤ p)
    (hsM : s ≤ M) (hu : 0 ≤ u) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hy₃ : 0 ≤ y₃)
    (hsum : y₁ + y₂ + y₃ = 1) (hsmall₂ : y₂ ≤ c / (4 * M)) (hsmall₃ : y₃ ≤ c / (4 * M)) :
    -(p * y₁) + s * y₂ - u * y₃ ≤ 0 := by
  have hM : 0 < M := hc.trans_le hcM
  have hcM4 : M * (c / (4 * M)) = c / 4 := by field_simp
  have h1 : c * y₁ ≤ p * y₁ := mul_le_mul_of_nonneg_right hp hy₁
  have h2 : s * y₂ ≤ M * y₂ := mul_le_mul_of_nonneg_right hsM hy₂
  have h3 : M * y₂ ≤ c / 4 := hcM4 ▸ mul_le_mul_of_nonneg_left hsmall₂ hM.le
  have h4 : M * y₃ ≤ c / 4 := hcM4 ▸ mul_le_mul_of_nonneg_left hsmall₃ hM.le
  have h5 : c * y₂ ≤ M * y₂ := mul_le_mul_of_nonneg_right hcM hy₂
  have h6 : c * y₃ ≤ M * y₃ := mul_le_mul_of_nonneg_right hcM hy₃
  have h7 : 0 ≤ u * y₃ := mul_nonneg hu hy₃
  have h8 : c * y₁ + c * y₂ + c * y₃ = c := by rw [← mul_add, ← mul_add, hsum, mul_one]
  linarith

-- For `aᵢ, bᵢ > 0` and `y ∈ S₃`, every payoff satisfies `|(A y)ₘ| ≤ ∑ᵢ (aᵢ + bᵢ)`.
private lemma abs_rpsMatrix_mulVec_le (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {y : Fin 3 → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) (m : Fin 3) :
    |(rpsMatrix a b *ᵥ y) m| ≤ ∑ i, (a i + b i) := by
  have hle : ∀ i, y i ≤ 1 := fun i =>
    hy1 ▸ Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
  have hA : ∀ i j, a i * y j ≤ a i := fun i j => mul_le_of_le_one_right (ha i).le (hle j)
  have hB : ∀ i j, b i * y j ≤ b i := fun i j => mul_le_of_le_one_right (hb i).le (hle j)
  have hA0 : ∀ i j, 0 ≤ a i * y j := fun i j => mul_nonneg (ha i).le (hy0 j)
  have hB0 : ∀ i j, 0 ≤ b i * y j := fun i j => mul_nonneg (hb i).le (hy0 j)
  have := ha 0; have := ha 1; have := ha 2; have := hb 0; have := hb 1; have := hb 2
  rw [rpsMatrix_mulVec, Fin.sum_univ_three, abs_le]
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    constructor <;>
    linarith [hA 0 0, hA 1 1, hA 2 2, hB 0 0, hB 1 1, hB 2 2, hA0 0 0, hA0 1 1, hA0 2 2,
      hB0 0 0, hB0 1 1, hB0 2 2]

-- For `aᵢ, bᵢ > 0` and `y ∈ S₃`, `|(A y)ₘ - yᵀ A y| ≤ 2 ∑ᵢ (aᵢ + bᵢ)`.
private lemma abs_rpsMatrix_mulVec_sub_meanFitness_le (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {y : Fin 3 → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) (m : Fin 3) :
    |(rpsMatrix a b *ᵥ y) m - Replicator.meanFitness (fun y => rpsMatrix a b *ᵥ y) y| ≤
      2 * ∑ i, (a i + b i) := by
  have hmean : |Replicator.meanFitness (fun y => rpsMatrix a b *ᵥ y) y| ≤ ∑ i, (a i + b i) := by
    unfold Replicator.meanFitness
    calc |∑ i, y i * (rpsMatrix a b *ᵥ y) i| ≤ ∑ i, |y i * (rpsMatrix a b *ᵥ y) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, y i * ∑ i, (a i + b i) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hy0 i)]
          exact mul_le_mul_of_nonneg_left (abs_rpsMatrix_mulVec_le ha hb hy0 hy1 i) (hy0 i)
      _ = ∑ i, (a i + b i) := by rw [← Finset.sum_mul, hy1, one_mul]
  have h := abs_rpsMatrix_mulVec_le ha hb hy0 hy1 m
  calc _ ≤ |(rpsMatrix a b *ᵥ y) m| + |Replicator.meanFitness (fun y => rpsMatrix a b *ᵥ y) y| :=
        abs_sub _ _
    _ ≤ _ := by linarith

/-! ### Convergence to the heteroclinic cycle -/

/-- **Convergence to the heteroclinic cycle when `det A < 0`.** Let `aᵢ > 0`, `bᵢ > 0` with
`det A < 0`, and let `z` be the interior rest point. Then every solution `x` on `[0, ∞)` with
`x(0)` in the interior of `S₃` and `x(0) ≠ z` has the boundary of `S₃` (the heteroclinic cycle
through `e₁, e₂, e₃`) as ω-limit set: `∏ᵢ xᵢ(t) → 0`, and every point of the boundary is a
cluster point of `x(t)` as `t → ∞`.

Sources: Zeeman (1980); Hofbauer and Sigmund (2003), Theorem 2; the proof, by the function
`lyapunovFunction a b` and estimates near the edges and vertices of `S₃`, is derived here. -/
theorem omegaLimit_heteroclinic_of_det_neg (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hdet : (rpsMatrix a b).det < 0) (z : Fin 3 → ℝ)
    (hz : InInterior z) (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z)
    (x : ℝ → Fin 3 → ℝ) (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x)
    (hx₀ : InInterior (x 0)) (hne : x 0 ≠ z) :
    Tendsto (fun t => ∏ i, x t i) atTop (𝓝 0) ∧
      ∀ q, InBoundary q → MapClusterPt q atTop x := by
  have hprod := tendsto_prod_of_det_neg ha hb hdet hz hrest hx hx₀ hne
  refine ⟨hprod, ?_⟩
  have hf := Replicator.continuous_mulVec_fitness (rpsMatrix a b)
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i => hx.pos_of_pos hf (hx₀.1 i) hs
  have hsimp : ∀ s, 0 ≤ s → (∀ i, 0 ≤ x s i) ∧ ∑ i, x s i = 1 := fun s hs =>
    hx.mem_simplex hf (fun i => (hx₀.1 i).le) hx₀.2 hs
  have hsum : ∀ s, 0 ≤ s → ∑ i, x s i = 1 := fun s hs => (hsimp s hs).2
  -- The constants: `c ≤ aᵢ, bᵢ`, `M = ∑ᵢ (aᵢ + bᵢ)`, the width `r = c / (4 M) ≤ 1/4` of the
  -- regions near the edges and vertices, the rate `c / 2` and the bound `2 M` on
  -- `|(A x)ₖ - xᵀ A x|`.
  obtain ⟨c, hc, hcab⟩ := exists_pos_le_forall ha hb
  set M := ∑ i, (a i + b i) with hMdef
  have hM3 : M = a 0 + b 0 + (a 1 + b 1) + (a 2 + b 2) := by rw [hMdef, Fin.sum_univ_three]
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  have hcM : c ≤ M := by linarith [(hcab 0).1]
  have hs0 : a 0 + b 0 ≤ M := by linarith
  have hs1 : a 1 + b 1 ≤ M := by linarith
  have hs2 : a 2 + b 2 ≤ M := by linarith
  set r := c / (4 * M) with hrdef
  have hMpos : 0 < M := hc.trans_le hcM
  have hr0 : 0 < r := div_pos hc (by linarith)
  have hr4 : r ≤ 1 / 4 := by
    rw [hrdef, div_le_iff₀ (by linarith)]
    linarith
  have hK : ∀ k t, 0 ≤ t → |(rpsMatrix a b *ᵥ x t) k -
      Replicator.meanFitness (fun y => rpsMatrix a b *ᵥ y) (x t)| ≤ 2 * M := fun k t ht =>
    abs_rpsMatrix_mulVec_sub_meanFitness_le ha hb (hsimp t ht).1 (hsimp t ht).2 k
  -- The rates near the three edges (`xₖ ≤ r`) and the three vertices (`xⱼ, xₖ ≤ r`).
  have hcoords : ∀ t, 0 ≤ t → 0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧ 0 ≤ x t 2 ∧ x t 0 + x t 1 + x t 2 = 1 :=
    fun t ht => by
      obtain ⟨h0, h1⟩ := hsimp t ht
      rw [Fin.sum_univ_three] at h1
      exact ⟨h0 0, h0 1, h0 2, h1⟩
  have hE₂ : ∀ t, 0 ≤ t → x t 2 ≤ r → c / 2 ≤
      (rpsMatrix a b *ᵥ x t) 1 - (rpsMatrix a b *ᵥ x t) 0 := fun t ht h => by
    obtain ⟨h0, h1, h2, h3⟩ := hcoords t ht
    have := edge_rate_arith hc hcM (hcab 0).2 (hcab 1).1 hs2 h0 h1 h2 h3 h
    simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hV₀ : ∀ t, 0 ≤ t → x t 1 ≤ r → x t 2 ≤ r →
      (rpsMatrix a b *ᵥ x t) 2 - (rpsMatrix a b *ᵥ x t) 0 ≤ 0 := fun t ht h h' => by
    obtain ⟨h0, h1, h2, h3⟩ := hcoords t ht
    have := vertex_rate_arith hc hcM (hcab 0).1 hs1 hb2.le h0 h1 h2 h3 h h'
    simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  have hE₀ : ∀ t, 0 ≤ t → x t 0 ≤ r → c / 2 ≤
      (rpsMatrix a b *ᵥ x t) 2 - (rpsMatrix a b *ᵥ x t) 1 := fun t ht h => by
    obtain ⟨h0, h1, h2, h3⟩ := hcoords t ht
    have := edge_rate_arith hc hcM (hcab 1).2 (hcab 2).1 hs0 h1 h2 h0 (by linarith) h
    simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hV₁ : ∀ t, 0 ≤ t → x t 2 ≤ r → x t 0 ≤ r →
      (rpsMatrix a b *ᵥ x t) 0 - (rpsMatrix a b *ᵥ x t) 1 ≤ 0 := fun t ht h h' => by
    obtain ⟨h0, h1, h2, h3⟩ := hcoords t ht
    have := vertex_rate_arith hc hcM (hcab 1).1 hs2 hb0.le h1 h2 h0 (by linarith) h h'
    simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hE₁ : ∀ t, 0 ≤ t → x t 1 ≤ r → c / 2 ≤
      (rpsMatrix a b *ᵥ x t) 0 - (rpsMatrix a b *ᵥ x t) 2 := fun t ht h => by
    obtain ⟨h0, h1, h2, h3⟩ := hcoords t ht
    have := edge_rate_arith hc hcM (hcab 2).2 (hcab 0).1 hs1 h2 h0 h1 (by linarith) h
    simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  have hV₂ : ∀ t, 0 ≤ t → x t 0 ≤ r → x t 1 ≤ r →
      (rpsMatrix a b *ᵥ x t) 1 - (rpsMatrix a b *ᵥ x t) 2 ≤ 0 := fun t ht h h' => by
    obtain ⟨h0, h1, h2, h3⟩ := hcoords t ht
    have := vertex_rate_arith hc hcM (hcab 2).1 hs0 hb1.le h2 h0 h1 (by linarith) h h'
    simp only [rpsMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  -- If a vertex is a cluster point, so is every point of its outgoing edge, the next vertex
  -- included: `e₁ → e₂ → e₃ → e₁` (Lean indices `0 → 1 → 2 → 0`).
  have hκ : (0 : ℝ) < c / 2 := half_pos hc
  have E₂ : MapClusterPt ![1, 0, 0] atTop x → ∀ y, IsMixed y → y 2 = 0 →
      MapClusterPt y atTop x := fun he y hy hyk =>
    mapClusterPt_of_mapClusterPt_vertex (i := 0) (j := 1) (k := 2) hx hpos hsum (by decide)
      (by decide) (by decide) hκ hr0 hr4 (hK 2) hE₂ hV₀ he rfl rfl rfl hy hyk
  have E₀ : MapClusterPt ![0, 1, 0] atTop x → ∀ y, IsMixed y → y 0 = 0 →
      MapClusterPt y atTop x := fun he y hy hyk =>
    mapClusterPt_of_mapClusterPt_vertex (i := 1) (j := 2) (k := 0) hx hpos hsum (by decide)
      (by decide) (by decide) hκ hr0 hr4 (hK 0) hE₀ hV₁ he rfl rfl rfl hy hyk
  have E₁ : MapClusterPt ![0, 0, 1] atTop x → ∀ y, IsMixed y → y 1 = 0 →
      MapClusterPt y atTop x := fun he y hy hyk =>
    mapClusterPt_of_mapClusterPt_vertex (i := 2) (j := 0) (k := 1) hx hpos hsum (by decide)
      (by decide) (by decide) hκ hr0 hr4 (hK 1) hE₁ hV₂ he rfl rfl rfl hy hyk
  have hmix₀ : IsMixed (![1, 0, 0] : Fin 3 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hmix₁ : IsMixed (![0, 1, 0] : Fin 3 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hmix₂ : IsMixed (![0, 0, 1] : Fin 3 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have v₀₁ := fun h => E₂ h _ hmix₁ rfl
  have v₁₂ := fun h => E₀ h _ hmix₂ rfl
  have v₂₀ := fun h => E₁ h _ hmix₀ rfl
  -- Some vertex is a cluster point: `x(t)` has a cluster point `q₀` in the compact set `S₃`, with
  -- `∏ᵢ q₀ᵢ = 0`; it is a vertex, or it lies inside an edge, all of whose points are then cluster
  -- points.
  obtain ⟨q₀, hq₀S, hq₀⟩ :=
    (MathlibExt.Analysis.Convex.ConstrainedOptimization.isCompact_simplex 3).exists_mapClusterPt
      (f := atTop) (u := x) (by
        rw [le_principal_iff, mem_map]
        exact mem_atTop_sets.2 ⟨0, fun s hs => hsimp s hs⟩)
  have hq₀mix : IsMixed q₀ := hq₀S
  have hq₀prod : ∏ i, q₀ i = 0 := by
    have h := hq₀.continuousAt_comp (f := fun y : Fin 3 → ℝ => ∏ i, y i)
      (continuous_finsetProd _ fun i _ => continuous_apply i).continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono h hprod)
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 hq₀prod
  have hsum₀ := hq₀mix.2
  rw [Fin.sum_univ_three] at hsum₀
  have hnn := hq₀mix.1
  have hvertex : MapClusterPt ![1, 0, 0] atTop x ∨ MapClusterPt ![0, 1, 0] atTop x ∨
      MapClusterPt ![0, 0, 1] atTop x := by
    fin_cases k
    · -- `q₀` is on the edge `x₁ = 0` from `e₂` to `e₃`.
      change q₀ 0 = 0 at hk
      by_cases h1 : q₀ 1 = 0
      · refine Or.inr (Or.inr ?_)
        convert hq₀ using 1
        ext m
        fin_cases m <;> simp [hk, h1]
        linarith
      by_cases h2 : q₀ 2 = 0
      · refine Or.inr (Or.inl ?_)
        convert hq₀ using 1
        ext m
        fin_cases m <;> simp [hk, h2]
        linarith
      exact Or.inr (Or.inl (mapClusterPt_of_mapClusterPt_openEdge (i := 1) (j := 2) (k := 0) hx
        hpos hsum (by decide) (by decide) (by decide) hκ hr0 (hK 0) hE₀ hq₀ hk
        (lt_of_le_of_ne (hnn 1) (Ne.symm h1)) (lt_of_le_of_ne (hnn 2) (Ne.symm h2)) hmix₁ rfl))
    · -- `q₀` is on the edge `x₂ = 0` from `e₃` to `e₁`.
      change q₀ 1 = 0 at hk
      by_cases h2 : q₀ 2 = 0
      · refine Or.inl ?_
        convert hq₀ using 1
        ext m
        fin_cases m <;> simp [hk, h2]
        linarith
      by_cases h0 : q₀ 0 = 0
      · refine Or.inr (Or.inr ?_)
        convert hq₀ using 1
        ext m
        fin_cases m <;> simp [hk, h0]
        linarith
      exact Or.inr (Or.inr (mapClusterPt_of_mapClusterPt_openEdge (i := 2) (j := 0) (k := 1) hx
        hpos hsum (by decide) (by decide) (by decide) hκ hr0 (hK 1) hE₁ hq₀ hk
        (lt_of_le_of_ne (hnn 2) (Ne.symm h2)) (lt_of_le_of_ne (hnn 0) (Ne.symm h0)) hmix₂ rfl))
    · -- `q₀` is on the edge `x₃ = 0` from `e₁` to `e₂`.
      change q₀ 2 = 0 at hk
      by_cases h0 : q₀ 0 = 0
      · refine Or.inr (Or.inl ?_)
        convert hq₀ using 1
        ext m
        fin_cases m <;> simp [hk, h0]
        linarith
      by_cases h1 : q₀ 1 = 0
      · refine Or.inl ?_
        convert hq₀ using 1
        ext m
        fin_cases m <;> simp [hk, h1]
        linarith
      exact Or.inl (mapClusterPt_of_mapClusterPt_openEdge (i := 0) (j := 1) (k := 2) hx
        hpos hsum (by decide) (by decide) (by decide) hκ hr0 (hK 2) hE₂ hq₀ hk
        (lt_of_le_of_ne (hnn 0) (Ne.symm h0)) (lt_of_le_of_ne (hnn 1) (Ne.symm h1)) hmix₀ rfl)
  -- Hence every vertex, and so every point of every edge, is a cluster point.
  have h₀ : MapClusterPt ![1, 0, 0] atTop x := by
    rcases hvertex with h | h | h
    exacts [h, v₂₀ (v₁₂ h), v₂₀ h]
  have h₁ := v₀₁ h₀
  have h₂ := v₁₂ h₁
  rintro q ⟨hq, k, hqk⟩
  fin_cases k
  · exact E₀ h₁ q hq hqk
  · exact E₁ h₂ q hq hqk
  · exact E₂ h₀ q hq hqk

end Domains.Biology.Ecology.RockPaperScissors
