/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Sequence forms of the Arzelà–Ascoli theorem

This file proves the sequence statements of Lebl's section on equicontinuity and the
Arzelà–Ascoli theorem (J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*,
version 6.3, 2026, §11.6, https://www.jirka.org/ra/). Mathlib states the Arzelà–Ascoli theorem
for sets of bounded continuous functions (`BoundedContinuousFunction.arzela_ascoli`); the
textbook forms here are about sequences of functions and their subsequences.

Lebl works with complex-valued functions on a compact metric space. The functions here take
values in a proper normed additive group `E` (closed balls are compact, as in `ℂ`, `ℝ` or `ℝⁿ`),
and the domain is a compact pseudometric space.

## Main results

* `exists_subseq_tendsto_of_countable`: a pointwise bounded sequence on a countable set has a
  pointwise convergent subsequence (Lebl, Proposition 11.6.5).
* `uniformEquicontinuous_of_tendstoUniformly`: a uniformly convergent sequence of continuous
  functions on a compact space is uniformly equicontinuous (Lebl, Proposition 11.6.7).
* `exists_norm_le_of_uniformEquicontinuous`: a pointwise bounded uniformly equicontinuous
  sequence on a compact space is uniformly bounded (first part of Lebl, Theorem 11.6.9).
* `arzela_ascoli_seq`: the Arzelà–Ascoli theorem for sequences (Lebl, Theorem 11.6.9).
* `isCompact_of_isClosed_of_isBounded_of_uniformEquicontinuous`: a closed, bounded, uniformly
  equicontinuous set of continuous functions is compact (Lebl, Corollary 11.6.10).
* `exists_subseq_tendstoUniformlyOn_of_hasDerivWithinAt`: functions on `[a, b]` with uniformly
  bounded derivatives that are bounded at one point have a uniformly convergent subsequence
  (Lebl, Corollary 11.6.11).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal BoundedContinuousFunction

namespace MathlibExt.ArzelaAscoliSequences

variable {X E : Type*}

/-- **A pointwise bounded sequence on a countable set has a pointwise convergent subsequence.**
Let $X$ be a countable set (finite or empty sets included) and let $E$ be a normed additive group
in which every closed ball is compact (for instance $\mathbb{C}$, $\mathbb{R}$ or
$\mathbb{R}^m$). Let $f_n \colon X \to E$ ($n \in \mathbb{N}$) be functions that are pointwise
bounded: for every $x \in X$ there is a real $M_x$ with $\|f_n(x)\| \le M_x$ for all $n$. Then
there are indices $n_1 < n_2 < \cdots$ and a function $g \colon X \to E$ such that
$f_{n_k}(x) \to g(x)$ as $k \to \infty$ for every $x \in X$.

Lebl, Basic Analysis II, v6.3, Proposition 11.6.5, §11.6, p. 172, for $E = \mathbb{C}$; the
statement for a general $E$ with compact closed balls is derived here. -/
theorem exists_subseq_tendsto_of_countable [Countable X] [NormedAddCommGroup E] [ProperSpace E]
    (f : ℕ → X → E) (hf : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → E,
      ∀ x, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := by
  choose M hM using hf
  have hK : IsCompact (Set.pi univ fun x => closedBall (0 : E) (M x)) :=
    isCompact_univ_pi fun x => isCompact_closedBall 0 (M x)
  have hmem : ∀ n, f n ∈ Set.pi univ fun x => closedBall (0 : E) (M x) := fun n x _ => by
    simpa [mem_closedBall, dist_zero_right] using hM x n
  obtain ⟨g, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨φ, hφ, g, fun x => (continuous_apply x).continuousAt.tendsto.comp hlim⟩

/-- **A uniformly convergent sequence of continuous functions on a compact space is uniformly
equicontinuous.** Let $X$ be a compact pseudometric space (distinct points may be at distance
zero; every compact metric space is one) and let $E$ be a pseudometric space. Let
$f_n \colon X \to E$ ($n \in \mathbb{N}$) be continuous functions converging uniformly on $X$ to
a function $g \colon X \to E$: for every $\varepsilon > 0$ there is $N$ with
$d(g(x), f_n(x)) < \varepsilon$ for all $n \ge N$ and all $x \in X$. Then the sequence is
uniformly equicontinuous: for every $\varepsilon > 0$ there is $\delta > 0$ such that
$d(f_n(x), f_n(y)) < \varepsilon$ for all $n$ and all $x, y \in X$ with $d(x, y) < \delta$.

Lebl, Basic Analysis II, v6.3, Proposition 11.6.7, §11.6, p. 173, for $X$ a compact metric space
and $E = \mathbb{C}$; the statement for pseudometric $X$ and $E$ is derived here. -/
theorem uniformEquicontinuous_of_tendstoUniformly [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace E] (f : ℕ → X → E) (hf : ∀ n, Continuous (f n)) (g : X → E)
    (hfg : TendstoUniformly f g atTop) : UniformEquicontinuous f := by
  refine CompactSpace.uniformEquicontinuous_of_equicontinuous fun x₀ => ?_
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hfg (ε / 3) hε3)
  have hg : Continuous g := hfg.continuous (Frequently.of_forall hf)
  have hgx : ∀ᶠ x in 𝓝 x₀, dist (g x₀) (g x) < ε / 3 := by
    have := (hg.tendsto x₀) (ball_mem_nhds (g x₀) hε3)
    filter_upwards [this] with x hx
    rw [dist_comm]
    exact hx
  have hfin : ∀ᶠ x in 𝓝 x₀, ∀ n ∈ Finset.range N, dist (f n x₀) (f n x) < ε := by
    rw [Finset.eventually_all]
    intro n _
    have := ((hf n).tendsto x₀) (ball_mem_nhds (f n x₀) hε)
    filter_upwards [this] with x hx
    rw [dist_comm]
    exact hx
  filter_upwards [hgx, hfin] with x hx hxfin n
  by_cases hn : n < N
  · exact hxfin n (Finset.mem_range.2 hn)
  · have hn' : N ≤ n := not_lt.1 hn
    calc dist (f n x₀) (f n x)
        ≤ dist (f n x₀) (g x₀) + dist (g x₀) (g x) + dist (g x) (f n x) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          gcongr
          · rw [dist_comm]; exact hN n hn' x₀
          · exact hN n hn' x
      _ = ε := by ring

/-- **A pointwise bounded, uniformly equicontinuous sequence on a compact space is uniformly
bounded.** Let $X$ be a compact pseudometric space (every compact metric space is one) and let
$E$ be a seminormed additive group. Let $f_n \colon X \to E$ ($n \in \mathbb{N}$) be functions
such that
* the sequence is pointwise bounded: for every $x \in X$ there is a real $M_x$ with
  $\|f_n(x)\| \le M_x$ for all $n$;
* the sequence is uniformly equicontinuous: for every $\varepsilon > 0$ there is $\delta > 0$
  with $\|f_n(x) - f_n(y)\| < \varepsilon$ for all $n$ and all $x, y \in X$ with
  $d(x, y) < \delta$.

Then the sequence is uniformly bounded: there is a real $M$ with $\|f_n(x)\| \le M$ for all $n$
and all $x \in X$.

This is the first assertion of Lebl, Basic Analysis II, v6.3, Theorem 11.6.9 (Arzelà–Ascoli),
§11.6, p. 174, stated there for continuous $f_n \colon X \to \mathbb{C}$ on a compact metric
space $X$. Each $f_n$ is continuous by uniform equicontinuity, so continuity is not assumed
separately; the statement for pseudometric $X$ and seminormed $E$ is derived here. -/
theorem exists_norm_le_of_uniformEquicontinuous [PseudoMetricSpace X] [CompactSpace X]
    [SeminormedAddCommGroup E] (f : ℕ → X → E) (hb : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M)
    (he : UniformEquicontinuous f) : ∃ M : ℝ, ∀ n x, ‖f n x‖ ≤ M := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformEquicontinuous_iff.1 he 1 one_pos
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  choose M hM using hb
  obtain ⟨B, hB⟩ := (ht.image M).bddAbove
  refine ⟨B + 1, fun n x => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcover (mem_univ x))
  have h1 : dist (f n y) (f n x) < 1 := hδf y x (by rw [dist_comm]; exact hxy) n
  have h2 : M y ≤ B := hB (mem_image_of_mem M hyt)
  calc ‖f n x‖ ≤ ‖f n y‖ + dist (f n y) (f n x) := by
        rw [dist_eq_norm]
        calc ‖f n x‖ = ‖f n y - (f n y - f n x)‖ := by abel_nf
          _ ≤ ‖f n y‖ + ‖f n y - f n x‖ := norm_sub_le _ _
    _ ≤ B + 1 := by linarith [hM y n]

/-- **Arzelà–Ascoli theorem for sequences.** Let $X$ be a compact pseudometric space (every
compact metric space is one) and let $E$ be a normed additive group in which every closed ball
is compact (for instance $\mathbb{C}$, $\mathbb{R}$ or $\mathbb{R}^m$). Let
$f_n \colon X \to E$ ($n \in \mathbb{N}$) be functions such that
* the sequence is pointwise bounded: for every $x \in X$ there is a real $M_x$ with
  $\|f_n(x)\| \le M_x$ for all $n$;
* the sequence is uniformly equicontinuous: for every $\varepsilon > 0$ there is $\delta > 0$
  with $\|f_n(x) - f_n(y)\| < \varepsilon$ for all $n$ and all $x, y \in X$ with
  $d(x, y) < \delta$.

Then the sequence is uniformly bounded, that is, there is a real $M$ with $\|f_n(x)\| \le M$
for all $n$ and all $x \in X$, and it has a uniformly convergent subsequence: there are indices
$n_1 < n_2 < \cdots$ and a function $g \colon X \to E$ such that for every $\varepsilon > 0$
there is $K$ with $\|g(x) - f_{n_k}(x)\| < \varepsilon$ for all $k \ge K$ and all $x \in X$.

Lebl, Basic Analysis II, v6.3, Theorem 11.6.9 (Arzelà–Ascoli), §11.6, p. 174, stated there for
continuous $f_n \colon X \to \mathbb{C}$ on a compact metric space $X$. Each $f_n$ is continuous
by uniform equicontinuity, so continuity is not assumed separately; the statement for
pseudometric $X$ and general $E$ with compact closed balls is derived here. -/
theorem arzela_ascoli_seq [PseudoMetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [ProperSpace E] (f : ℕ → X → E) (hb : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M)
    (he : UniformEquicontinuous f) :
    (∃ M : ℝ, ∀ n x, ‖f n x‖ ≤ M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → E, TendstoUniformly (fun k => f (φ k)) g atTop := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_uniformEquicontinuous f hb he
  refine ⟨⟨M, hM⟩, ?_⟩
  let F : ℕ → X →ᵇ E := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨f n, (he.uniformContinuous n).continuous⟩
  have hF : ∀ n, ⇑(F n) = f n := fun n => rfl
  let A : Set (X →ᵇ E) := range F
  have hin : ∀ (h : X →ᵇ E) (x : X), h ∈ A → h x ∈ closedBall (0 : E) M := by
    rintro h x ⟨n, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hM n x
  have hequi : Equicontinuous ((↑) : A → X → E) := by
    have hu : ∀ a : A, ∃ n, F n = a.1 := fun a => a.2
    choose u hu using hu
    have h := he.equicontinuous.comp u
    have hfun : (f ∘ u) = fun a : A => ⇑a.1 := by
      funext a
      simp only [Function.comp_apply, ← hF, hu a]
    rw [hfun] at h
    exact h
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) M) (isCompact_closedBall 0 M)
      A hin hequi
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨φ, hφ, ⇑g, ?_⟩
  have := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim
  simpa [Function.comp_def, hF] using this

/-- **A closed, bounded, uniformly equicontinuous set of continuous functions is compact.** Let
$X$ be a compact pseudometric space (every compact metric space is one) and let $E$ be a normed
additive group in which every closed ball is compact (for instance $\mathbb{C}$, $\mathbb{R}$ or
$\mathbb{R}^m$). Give the space $C(X, E)$ of continuous functions $X \to E$ the uniform metric
$d(f, g) = \sup_{x \in X} \|f(x) - g(x)\|$ (taken to be $0$ when $X$ is empty). Let
$S \subseteq C(X, E)$ be a set that is closed and bounded for this metric and uniformly
equicontinuous: for every $\varepsilon > 0$ there is $\delta > 0$ with
$\|f(x) - f(y)\| < \varepsilon$ for all $f \in S$ and all $x, y \in X$ with $d(x, y) < \delta$.
Then $S$ is compact.

Lebl, Basic Analysis II, v6.3, Corollary 11.6.10, §11.6, p. 175, for $X$ a compact metric space
and $E = \mathbb{C}$; the statement for pseudometric $X$ and general $E$ with compact closed balls
is derived here. -/
theorem isCompact_of_isClosed_of_isBounded_of_uniformEquicontinuous [PseudoMetricSpace X]
    [CompactSpace X] [NormedAddCommGroup E] [ProperSpace E] (S : Set C(X, E)) (hc : IsClosed S)
    (hb : Bornology.IsBounded S) (he : UniformEquicontinuous ((↑) : S → X → E)) :
    IsCompact S := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X E
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  have hcl : IsClosed (e '' S) := e.toHomeomorph.isClosedMap S hc
  have hin : ∀ (h : X →ᵇ E) (x : X), h ∈ e '' S → h x ∈ closedBall (0 : E) R := by
    rintro h x ⟨g, hg, rfl⟩
    have hx : ‖g x‖ ≤ R := (ContinuousMap.norm_coe_le_norm g x).trans (hR g hg)
    rw [mem_closedBall, dist_zero_right]
    exact hx
  have hequi : Equicontinuous ((↑) : (e '' S) → X → E) := by
    have hu : ∀ a : (e '' S), ∃ g ∈ S, e g = a.1 := fun a => a.2
    choose u hu hue using hu
    have h := he.equicontinuous.comp (fun a : (e '' S) => (⟨u a, hu a⟩ : S))
    have hfun : (((↑) : S → X → E) ∘ fun a : (e '' S) => (⟨u a, hu a⟩ : S)) =
        fun a : (e '' S) => ⇑a.1 := by
      funext a
      rw [Function.comp_apply, ← hue a]
      rfl
    rw [hfun] at h
    exact h
  have hK : IsCompact (e '' S) :=
    BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0 : E) R) (isCompact_closedBall 0 R)
      (e '' S) hcl hin hequi
  have himg : e.symm '' (e '' S) = S := e.toEquiv.symm_image_image S
  rw [← himg]
  exact hK.image e.symm.continuous

/-- **Functions with uniformly bounded derivatives have a uniformly convergent subsequence.**
Let $a, b$ be real numbers and let $E$ be a real normed space in which every closed ball is
compact (for instance $\mathbb{C}$, $\mathbb{R}$ or $\mathbb{R}^m$). Let
$f_n, f'_n \colon \mathbb{R} \to E$ ($n \in \mathbb{N}$) be functions such that
* for every $n$ and every $x \in [a, b]$, $f_n$ restricted to $[a, b]$ is differentiable at $x$
  with derivative $f'_n(x)$ (a one-sided derivative at an endpoint of $[a, b]$);
* the derivatives are uniformly bounded: there is a real $M$ with $\|f'_n(x)\| \le M$ for all
  $n$ and all $x \in [a, b]$;
* there is a point $x_0 \in [a, b]$ at which the sequence is bounded: there is a real $M_0$
  with $\|f_n(x_0)\| \le M_0$ for all $n$.

Then there are indices $n_1 < n_2 < \cdots$ and a function $g \colon \mathbb{R} \to E$ such that
$f_{n_k}$ converges to $g$ uniformly on $[a, b]$: for every $\varepsilon > 0$ there is $K$ with
$\|g(x) - f_{n_k}(x)\| < \varepsilon$ for all $k \ge K$ and all $x \in [a, b]$. Only the values
of the functions on $[a, b]$ matter. When $a = b$ the differentiability condition holds for every
choice of the $f'_n$, and when $a > b$ there is no point $x_0 \in [a, b]$, so the hypotheses
cannot all hold.

Lebl, Basic Analysis II, v6.3, Corollary 11.6.11, §11.6, p. 175, for differentiable
$f_n \colon [a, b] \to \mathbb{C}$; the statement for a general $E$ with compact closed balls is
derived here. -/
theorem exists_subseq_tendstoUniformlyOn_of_hasDerivWithinAt [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {a b : ℝ} (f f' : ℕ → ℝ → E)
    (hf : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (f n) (f' n x) (Icc a b) x)
    (hf' : ∃ M : ℝ, ∀ n, ∀ x ∈ Icc a b, ‖f' n x‖ ≤ M) (x₀ : ℝ) (hx₀ : x₀ ∈ Icc a b)
    (h₀ : ∃ M₀ : ℝ, ∀ n, ‖f n x₀‖ ≤ M₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → E,
      TendstoUniformlyOn (fun k => f (φ k)) g atTop (Icc a b) := by
  obtain ⟨M, hM⟩ := hf'
  obtain ⟨M₀, hM₀⟩ := h₀
  set K : ℝ≥0 := Real.toNNReal M
  have hMK : ∀ n, ∀ x ∈ Icc a b, ‖f' n x‖ ≤ K := fun n x hx =>
    (hM n x hx).trans (Real.le_coe_toNNReal M)
  have hlip : ∀ n, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f n y - f n x‖ ≤ K * ‖y - x‖ :=
    fun n x hx y hy =>
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (hf n) (hMK n) hx hy
  let F : ℕ → Icc a b → E := fun n x => f n x
  have hFlip : ∀ n, LipschitzWith K (F n) := fun n => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, ← Real.norm_eq_abs]
    exact hlip n y y.2 x x.2
  have he : UniformEquicontinuous F := LipschitzWith.uniformEquicontinuous F K hFlip
  have hb : ∀ x, ∃ C : ℝ, ∀ n, ‖F n x‖ ≤ C := fun x =>
    ⟨M₀ + K * ‖(x : ℝ) - x₀‖, fun n => by
      have h1 := hlip n x₀ hx₀ x x.2
      calc ‖F n x‖ = ‖f n x₀ + (f n x - f n x₀)‖ := by simp [F]
        _ ≤ ‖f n x₀‖ + ‖f n x - f n x₀‖ := norm_add_le _ _
        _ ≤ M₀ + K * ‖(x : ℝ) - x₀‖ := add_le_add (hM₀ n) h1⟩
  obtain ⟨-, φ, hφ, G, hG⟩ := arzela_ascoli_seq F hb he
  classical
  refine ⟨φ, hφ, fun x => if hx : x ∈ Icc a b then G ⟨x, hx⟩ else 0, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hcomp : ((fun x => if hx : x ∈ Icc a b then G ⟨x, hx⟩ else 0) ∘ ((↑) : Icc a b → ℝ)) =
      G := by
    funext x
    simp only [Function.comp_apply, Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta]
  rw [hcomp]
  exact hG

end MathlibExt.ArzelaAscoliSequences
