/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.SpecificLimits.QuadraticDecrease
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endemic equilibria of the SIS epidemic under game-theoretic activation

The degree-based mean-field (DBMF) approximation of the activity-driven SIS epidemic follows the
infected fraction `x_d` of the nodes of each degree class `d`, of degree `deg_d` and fraction
`m_d` of the nodes, with prevalence `x̄ = ∑_t m_t x_t`. When nodes decide whether to activate by
comparing the benefit of activation with the expected loss `L` upon infection, fully rational
susceptible nodes of class `d` activate when `x̄ ≤ 1 / (L β deg_d)`, and infected nodes never
activate. The resulting closed-loop dynamics (`ActivationParams.closedLoopMap`) is a
variable-structure system: `x_d ↦ (1 - δ) x_d + (1 - x_d) β deg_d x̄` when `x̄ ≤ 1 / (L β deg_d)`,
and `x_d ↦ (1 - δ) x_d` otherwise. This file studies its equilibria and their stability, through
the always-active dynamics on a set `S` of classes (`ActivationParams.alwaysActiveMap`) and the
prevalence `x̄**(S)` of its endemic equilibrium (`ActivationParams.endemicPrevalence`).

## Main results

* `homogeneous_closedLoop`: for a single class of degree `d` and mass `1`, with `0 < δ ≤ 1`,
  `β > 0`, `L > 0`, `d > 0` and `β d ≤ 1`: if `δ ≥ β d`, `0` is the only equilibrium in `[0, 1]`
  and attracts it stably; if `δ < β d` and `x* = 1 - δ / (β d)` is at most the threshold
  `θ = 1 / (L β d)`, the equilibria are `0` and `x*`, which attracts `(0, 1]`, is locally
  asymptotically stable if `x* < θ` and is not Lyapunov stable if `x* = θ`; if `δ < β d` and
  `x* > θ`, every orbit from `(0, 1]` oscillates around `θ`, eventually in `((1 - δ) θ, x*)`, and
  does not converge.
* `closedLoop_disease_free`: for classes with `∑_d m_d = 1`, `0 < δ ≤ 1`, `β > 0`, positive
  degrees with `β deg_d ≤ 1` and positive `m_d`: if `δ ≥ β ∑_d m_d deg_d`, then `0` is the only
  equilibrium in the box `[0, 1]^ι`, and it is Lyapunov stable and attracts the box.
* `closedLoop_endemic_iff`: for classes ordered by strictly increasing positive degrees
  `d_1 < ⋯ < d_p`, with `δ, β, L > 0`, positive `m_d` and `δ < β ∑_d m_d deg_d`, and `d_r` the
  largest class with `x̄**(D_r) ≤ 1 / (L β d_r)`: there is an equilibrium other than `0` in the box
  exactly when `d_r = d_p` or `x̄**(D_r) > 1 / (L β d_{r+1})`; it is then unique, it is an
  equilibrium of the always-active dynamics on `D_r = {d_1, …, d_r}`, and it vanishes above `d_r`.
* `closedLoop_eq_zero_of_forall_lt`: when no class `d_r` as above exists, `0` is the only
  equilibrium in the box.
* `alwaysActive_equilibria` and `endemicPrevalence_mono`: the equilibria of the always-active
  dynamics, and the growth of `x̄**(S)` with `S`.

## Implementation notes

* **The model.** The closed-loop dynamics is not an instance of the DBMF map of
  `Domains.Biology.Epidemiology.ActivityDrivenSIS`. It is the dynamics (4.9) that the source adopts
  after its limit `λ → ∞`: it sets the activation probabilities of the infected nodes to `0`,
  replaces `n / (n - 1)` by `1`, and makes the activation of the susceptible nodes depend on the
  state. At `x̄ = 1 / (L β deg_d)` the class activates, as in (4.9); the source's limit (4.8)
  activates with probability `1/2` there.
* **Hypotheses compared with the source.** The degrees are positive reals, where the source's are
  integers in `{1, …, d_max}`, and `β ≤ 1` is never assumed. The disease-free result allows classes
  with equal degrees and holds for every `L`. The endemic results and Propositions 4.7 and 4.8 need
  neither `δ ≤ 1` nor `β d_p ≤ 1`. The ordered statements take a linearly ordered type of classes
  with strictly increasing degrees, and `D_j` is `classesUpTo j`.
* **Stability.** The source does not define stability. "Asymptotically stable with domain of
  attraction `A`" is read as Lyapunov stability relative to the box, in the sense of
  `MathlibExt.Dynamics.FixedPointStability`, together with the convergence of every orbit from
  `A`. The asymptotic stability statements of Proposition 4.7 are not formalized here.
* **The always-active dynamics.** On `S` it is a map of all of `ℝ^ι`, with the classes outside `S`
  inactive, so that its equilibria vanish off `S` and restrict to those of the source's dynamics on
  `S` alone. The prevalence `x̄**(S)` is defined as the largest prevalence of an equilibrium in the
  box. For positive parameters it is `0` or the prevalence of the endemic equilibrium, the unique
  positive root `s` of `∑_{t ∈ S} m_t β deg_t / (δ + β deg_t s) = 1` (`alwaysActive_equilibria`).
* **Proofs.** The disease-free result uses the prevalence as a Lyapunov function: whatever the
  activation decisions, it drops by at least `β d_min x̄²` in one step, where `d_min` is the
  smallest degree, so it tends to `0` by `tendsto_zero_of_le_sub_mul_sq`.

## References

* A. R. Hota, T. Sneh and K. Gupta, "Impacts of game-theoretic activation on epidemic spread over
  dynamical networks", SIAM Journal on Control and Optimization 60 (2022), S92–S118, numbering of
  arXiv:2011.00445v2 (the version read): Section 4.3.2, equations (4.9)–(4.11),
  Propositions 4.6–4.8, Theorem 4.9 and Appendix A.3.
-/

@[expose] public section

open Finset Filter Set Function
open MathlibExt.Dynamics.FixedPointStability
open scoped Topology

namespace Domains.Biology.Epidemiology.GameTheoreticActivationSIS

/-- **Parameters of the activity-driven SIS epidemic under game-theoretic activation.** For a type
`ι` of degree classes: the parameters `β` and `δ`, read as the infection probability along an edge
and the recovery probability; the parameter `L`, read as the loss upon infection; and, for each
class $d$, the degree `deg d` of its nodes and the parameter `m d`, read as the fraction of the
nodes in class $d$. Any values are allowed.

Source: introduced here, for the parameters of the closed-loop dynamics (4.9) of A. R. Hota, T. Sneh
and K. Gupta, "Impacts of game-theoretic activation on epidemic spread over dynamical networks",
SIAM Journal on Control and Optimization 60 (2022), S92–S118, numbering of arXiv:2011.00445v2 (the
version read), §4.3.2, which are stated there for $\beta, \delta \in [0, 1]$ (Definition 4.1), a
loss $L \in \mathbb{R}_+$ upon infection (Section 3), the set
$D \subset \{1, 2, \dots, d_{\max}\}$ of the degrees of the nodes, and the proportions $m_d$ of the
nodes of degree $d$, with $\sum_d m_d = 1$ (Section 2). -/
structure ActivationParams (ι : Type*) where
  /-- The parameter `β`, read as the infection probability along an edge. -/
  β : ℝ
  /-- The parameter `δ`, read as the recovery probability. -/
  δ : ℝ
  /-- The parameter `L`, read as the loss upon infection. -/
  L : ℝ
  /-- The degree of the nodes of each class. -/
  deg : ι → ℝ
  /-- The parameter `m_d` of each class, read as the fraction of the nodes in it. -/
  m : ι → ℝ

-- The classes `D_j = {t | t ≤ j}` up to class `j`, for linearly ordered classes.
def classesUpTo {ι : Type*} [Fintype ι] [LinearOrder ι] (j : ι) : Finset ι := {t | t ≤ j}

namespace ActivationParams

variable {ι : Type*} (P : ActivationParams ι)

-- The prevalence `x̄ = ∑_t m_t x_t`.
def prevalence [Fintype ι] (x : ι → ℝ) : ℝ := ∑ t, P.m t * x t

-- The activation threshold `1 / (L β deg_d)` of class `d`, with `x / 0` read as `0`.
noncomputable def threshold (d : ι) : ℝ := 1 / (P.L * P.β * P.deg d)

/-- **The closed-loop DBMF dynamics under game-theoretic activation.** For parameters `P` and
$x : \iota \to \mathbb{R}$, read as the infected fractions $x_d$ of the classes, with prevalence
$\bar x = \sum_t m_t x_t$, the next state has entries
$(1 - \delta) x_d + (1 - x_d) \beta \deg_d \bar x$ if $\bar x \le 1 / (L \beta \deg_d)$ and
$(1 - \delta) x_d$ otherwise, with $x / 0$ read as $0$: the susceptible nodes of class $d$ activate
exactly when the prevalence is at most $1 / (L \beta \deg_d)$, and infected nodes never activate.
The map is defined on all of $\mathbb{R}^\iota$.

Source: introduced here, for the closed-loop dynamics (4.9) of A. R. Hota, T. Sneh and K. Gupta,
"Impacts of game-theoretic activation on epidemic spread over dynamical networks", SIAM Journal on
Control and Optimization 60 (2022), S92–S118, numbering of arXiv:2011.00445v2 (the version read),
§4.3.2, which is stated there for the infected proportions $x_d(k)$ of the nodes of each degree
$d \in D$, $\beta, \delta \in [0, 1]$ and $L \in \mathbb{R}_+$, as the dynamics the source adopts in
place of the limit (4.8) of its quantal response dynamics (4.6) as $\lambda \to \infty$, with an
activation cost $c > 1$ of the infected nodes; that limit activates with probability $1/2$ when
$\bar x(k) = 1 / (L \beta d)$. -/
noncomputable def closedLoopMap [Fintype ι] (x : ι → ℝ) : ι → ℝ := fun d =>
  (1 - P.δ) * x d +
    if P.prevalence x ≤ P.threshold d then (1 - x d) * (P.β * P.deg d * P.prevalence x) else 0

section DecidableEq

variable [DecidableEq ι]

/-- **The always-active DBMF dynamics on a set of classes.** For parameters `P`, a finite set $S$
of classes and $x : \iota \to \mathbb{R}$, the next state has entries
$(1 - \delta) x_d + (1 - x_d) \beta \deg_d \sum_{t \in S} m_t x_t$ for $d \in S$ and
$(1 - \delta) x_d$ for $d \notin S$: the susceptible nodes of the classes in $S$ always activate,
those of the other classes never do, and infected nodes never activate.

Source: introduced here, for the dynamics (4.10) of Hota, Sneh and Gupta (2022), SIAM Journal
on Control and Optimization 60, S92–S118, numbering of arXiv:2011.00445v2 (the version read),
§4.3.2, which is stated there on the infected proportions $x_d(k)$ of the degrees $d \in D'$
of a set $D' \subseteq D$ alone,
$x_d(k + 1) = (1 - \delta) x_d(k) + (1 - x_d(k)) \beta d \sum_{t \in D'} m_t x_t(k)$. -/
noncomputable def alwaysActiveMap (S : Finset ι) (x : ι → ℝ) : ι → ℝ := fun d =>
  (1 - P.δ) * x d + if d ∈ S then (1 - x d) * (P.β * P.deg d * ∑ t ∈ S, P.m t * x t) else 0

/-- **Endemic prevalence of the always-active dynamics on a set of classes.** For parameters `P` and
a finite set $S$ of classes, the largest prevalence $\sum_{t \in S} m_t x_t$ of an equilibrium $x$
in the box $[0, 1]^\iota$ of the always-active dynamics on $S$ (`alwaysActiveMap`).

Source: introduced here, for the prevalence $\bar x^{**}(D_j)$ of Hota, Sneh and Gupta (2022)
(not read; unverified), SIAM
Journal on Control and Optimization 60, S92–S118, numbering of arXiv:2011.00445v2 (the version
read), equation (4.11), which is stated there for the sets $D_j = \{d_1, \dots, d_j\}$ of the $j$
smallest degrees, as $0$ if $\delta \ge \beta \sum_{d \in D_j} m_d d$ and as the prevalence
$\bar x^*(D_j) = \sum_{d \in D_j} m_d x^*_d(D_j)$ of the endemic equilibrium $x^*(D_j)$ of (4.10)
otherwise, for $\delta, \beta \in (0, 1]$ and $\beta d \sum_{t \in D_j} m_t \le 1$ for $d \in D_j$
(Proposition 4.7). -/
noncomputable def endemicPrevalence (S : Finset ι) : ℝ :=
  sSup ((fun x => ∑ t ∈ S, P.m t * x t) '' {x | x ∈ Icc (0 : ι → ℝ) 1 ∧ P.alwaysActiveMap S x = x})

/-! ### Equilibria of the always-active dynamics -/

end DecidableEq

-- The left side of the scalar equation `∑_{t ∈ S} m_t β deg_t / (δ + β deg_t s) = 1` for the
-- prevalence `s` of an endemic equilibrium.
private noncomputable def φ (S : Finset ι) (s : ℝ) : ℝ :=
  ∑ t ∈ S, P.m t * (P.β * P.deg t) / (P.δ + P.β * P.deg t * s)

-- The equilibrium with prevalence `s`: `β deg_d s / (δ + β deg_d s)` on `S`, `0` elsewhere.
private noncomputable def eqm [DecidableEq ι] (S : Finset ι) (s : ℝ) : ι → ℝ := fun d =>
  if d ∈ S then P.β * P.deg d * s / (P.δ + P.β * P.deg d * s) else 0

-- The standing hypotheses of the equilibrium analysis.
private structure Pos : Prop where
  δ_pos : 0 < P.δ
  β_pos : 0 < P.β
  deg_pos : ∀ d, 0 < P.deg d
  m_pos : ∀ d, 0 < P.m d

variable {P}

private theorem Pos.c_pos (h : Pos P) (d : ι) : 0 < P.β * P.deg d := mul_pos h.β_pos (h.deg_pos d)

private theorem Pos.den_pos (h : Pos P) (d : ι) {s : ℝ} (hs : 0 ≤ s) :
    0 < P.δ + P.β * P.deg d * s := by
  have := mul_nonneg (h.c_pos d).le hs
  linarith [h.δ_pos]

private theorem sum_nonneg_of_box {S : Finset ι} {x : ι → ℝ} (h : Pos P)
    (hx : x ∈ Icc (0 : ι → ℝ) 1) : 0 ≤ ∑ t ∈ S, P.m t * x t :=
  sum_nonneg fun t _ => mul_nonneg (h.m_pos t).le (hx.1 t)

variable [DecidableEq ι]

/- A fixed point of the always-active dynamics on `S` vanishes off `S` and has
`x_d (δ + β deg_d s) = β deg_d s` on `S`, with `s = ∑_{t ∈ S} m_t x_t`. -/
private theorem fixed_spec (h : Pos P) {S : Finset ι} {x : ι → ℝ}
    (hx : P.alwaysActiveMap S x = x) (d : ι) :
    (d ∉ S → x d = 0) ∧
      (d ∈ S → x d * (P.δ + P.β * P.deg d * ∑ t ∈ S, P.m t * x t) =
        P.β * P.deg d * ∑ t ∈ S, P.m t * x t) := by
  have e := congrFun hx d
  simp only [alwaysActiveMap] at e
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [hd, ↓reduceIte] at e
    have : P.δ * x d = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h.δ_pos.ne'
  · simp only [hd, ↓reduceIte] at e
    linarith

private theorem fixed_eq_eqm (h : Pos P) {S : Finset ι} {x : ι → ℝ} (hbox : x ∈ Icc (0 : ι → ℝ) 1)
    (hx : P.alwaysActiveMap S x = x) : x = P.eqm S (∑ t ∈ S, P.m t * x t) := by
  funext d
  obtain ⟨hout, hin⟩ := fixed_spec h hx d
  simp only [eqm]
  split_ifs with hd
  · rw [eq_div_iff (h.den_pos d (sum_nonneg_of_box h hbox)).ne']
    exact hin hd
  · exact hout hd

private theorem eqm_zero (S : Finset ι) : P.eqm S 0 = 0 := by
  funext d
  simp [eqm]

/- The prevalence of `eqm S s` is `s φ(s)`. -/
private theorem sum_eqm (h : Pos P) (S : Finset ι) {s : ℝ} (hs : 0 ≤ s) :
    ∑ t ∈ S, P.m t * P.eqm S s t = s * P.φ S s := by
  rw [φ, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [eqm, ht, ↓reduceIte]
  have := (h.den_pos t hs).ne'
  field_simp

/- A nonzero fixed point in the box has a positive prevalence `s` with `φ(s) = 1`. -/
private theorem fixed_ne_zero (h : Pos P) {S : Finset ι} {x : ι → ℝ}
    (hbox : x ∈ Icc (0 : ι → ℝ) 1) (hx : P.alwaysActiveMap S x = x) (hx0 : x ≠ 0) :
    0 < ∑ t ∈ S, P.m t * x t ∧ P.φ S (∑ t ∈ S, P.m t * x t) = 1 := by
  set s := ∑ t ∈ S, P.m t * x t with hs_def
  have hs0 : 0 ≤ s := sum_nonneg_of_box h hbox
  have hxs := fixed_eq_eqm h hbox hx
  rcases hs0.eq_or_lt with hs | hs
  · refine absurd ?_ hx0
    calc x = P.eqm S (∑ t ∈ S, P.m t * x t) := hxs
      _ = P.eqm S 0 := by rw [← hs_def, ← hs]
      _ = 0 := eqm_zero S
  · refine ⟨hs, ?_⟩
    have e : s = s * P.φ S s := by
      calc s = ∑ t ∈ S, P.m t * x t := rfl
        _ = ∑ t ∈ S, P.m t * P.eqm S s t := by rw [← hxs]
        _ = s * P.φ S s := sum_eqm h S hs0
    have := mul_left_cancel₀ hs.ne' (e.symm.trans (mul_one s).symm)
    exact this

/- Conversely, a positive root of `φ = 1` gives a nonzero fixed point in the box. -/
private theorem eqm_fixed (h : Pos P) {S : Finset ι} {s : ℝ} (hs : 0 < s) (hφ : P.φ S s = 1) :
    P.eqm S s ∈ Icc (0 : ι → ℝ) 1 ∧ P.alwaysActiveMap S (P.eqm S s) = P.eqm S s ∧
      P.eqm S s ≠ 0 ∧ ∑ t ∈ S, P.m t * P.eqm S s t = s := by
  have hsum : ∑ t ∈ S, P.m t * P.eqm S s t = s := by rw [sum_eqm h S hs.le, hφ, mul_one]
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [φ, hS] at hφ
  obtain ⟨d₀, hd₀⟩ := hS
  refine ⟨⟨fun d => ?_, fun d => ?_⟩, ?_, fun h0 => ?_, hsum⟩
  · simp only [eqm, Pi.zero_apply]
    split_ifs
    · exact div_nonneg (mul_nonneg (h.c_pos d).le hs.le) (h.den_pos d hs.le).le
    · exact le_rfl
  · simp only [eqm, Pi.one_apply]
    split_ifs
    · rw [div_le_one (h.den_pos d hs.le)]
      linarith [h.δ_pos]
    · exact zero_le_one
  · funext d
    simp only [alwaysActiveMap, hsum]
    by_cases hd : d ∈ S
    · simp only [eqm, hd, ↓reduceIte]
      have := (h.den_pos d hs.le).ne'
      field_simp
      ring
    · simp [eqm, hd]
  · have := congrFun h0 d₀
    simp only [eqm, hd₀, ↓reduceIte, Pi.zero_apply] at this
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact (mul_pos (h.c_pos d₀) hs).ne' h1
    · exact (h.den_pos d₀ hs.le).ne' h1

omit [DecidableEq ι] in
/- `φ` is strictly decreasing on `[0, ∞)` when `S` is nonempty. -/
private theorem φ_strictAntiOn (h : Pos P) {S : Finset ι} (hS : S.Nonempty) :
    StrictAntiOn (P.φ S) (Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  refine sum_lt_sum (fun t _ => ?_) ?_
  · have h1 := h.den_pos t ha
    have h2 := h.den_pos t hb
    have hc := h.c_pos t
    rw [div_le_div_iff₀ h2 h1]
    have : P.β * P.deg t * a ≤ P.β * P.deg t * b := mul_le_mul_of_nonneg_left hab.le hc.le
    nlinarith [mul_pos (h.m_pos t) hc]
  · obtain ⟨t, ht⟩ := hS
    refine ⟨t, ht, ?_⟩
    have h1 := h.den_pos t ha
    have h2 := h.den_pos t hb
    have hc := h.c_pos t
    rw [div_lt_div_iff₀ h2 h1]
    have : P.β * P.deg t * a < P.β * P.deg t * b := mul_lt_mul_of_pos_left hab hc
    nlinarith [mul_pos (h.m_pos t) hc]

omit [DecidableEq ι] in
private theorem φ_zero (S : Finset ι) :
    P.φ S 0 = P.β * (∑ t ∈ S, P.m t * P.deg t) / P.δ := by
  rw [φ, mul_sum, Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_zero, add_zero]
  ring

omit [DecidableEq ι] in
/- A positive root of `φ = 1` exists exactly when `δ < β ∑_{t ∈ S} m_t deg_t`, and it is
unique. -/
private theorem exists_root_iff (h : Pos P) (S : Finset ι) :
    (∃ s, 0 < s ∧ P.φ S s = 1) ↔ P.δ < P.β * ∑ t ∈ S, P.m t * P.deg t := by
  constructor
  · rintro ⟨s, hs, hφ⟩
    have hS : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [φ, hS] at hφ
    have := φ_strictAntiOn h hS (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs
    rw [hφ, φ_zero, lt_div_iff₀ h.δ_pos, one_mul] at this
    exact this
  · intro hlt
    have hS : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [hS] at hlt
      linarith [h.δ_pos]
    set M := ∑ t ∈ S, P.m t with hM
    have hM0 : 0 < M := sum_pos (fun t _ => h.m_pos t) hS
    have hcont : ContinuousOn (P.φ S) (Icc 0 M) := by
      refine continuousOn_finsetSum _ fun t _ => ?_
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_
      exact (h.den_pos t hs.1).ne'
    have h0 : 1 < P.φ S 0 := by
      rw [φ_zero, lt_div_iff₀ h.δ_pos, one_mul]
      exact hlt
    have hMlt : P.φ S M < 1 := by
      have : P.φ S M < ∑ t ∈ S, P.m t / M := by
        refine sum_lt_sum_of_nonempty hS fun t _ => ?_
        have hc := h.c_pos t
        rw [div_lt_div_iff₀ (h.den_pos t hM0.le) hM0]
        nlinarith [mul_pos (h.m_pos t) hc, h.δ_pos, mul_pos (mul_pos (h.m_pos t) hc) h.δ_pos]
      rwa [← Finset.sum_div, ← hM, div_self hM0.ne'] at this
    obtain ⟨s, hsI, hs⟩ := intermediate_value_Icc' hM0.le hcont ⟨hMlt.le, h0.le⟩
    refine ⟨s, lt_of_le_of_ne hsI.1 fun h' => ?_, hs⟩
    rw [← h'] at hs
    linarith

omit [DecidableEq ι] in
private theorem root_unique (h : Pos P) {S : Finset ι} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h1 : P.φ S s = 1) (h2 : P.φ S s' = 1) : s = s' := by
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [φ, hS] at h1
  exact (φ_strictAntiOn h hS).injOn (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 hs'.le) (h1.trans h2.symm)

private theorem zero_mem_fixed (S : Finset ι) :
    (0 : ι → ℝ) ∈ {x | x ∈ Icc (0 : ι → ℝ) 1 ∧ P.alwaysActiveMap S x = x} := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  funext d
  simp [alwaysActiveMap]

private theorem endemicPrevalence_eq_zero (h : Pos P) {S : Finset ι}
    (hS : P.β * ∑ t ∈ S, P.m t * P.deg t ≤ P.δ) : P.endemicPrevalence S = 0 := by
  refine IsGreatest.csSup_eq ⟨⟨0, zero_mem_fixed S, by simp⟩, ?_⟩
  rintro _ ⟨x, ⟨hbox, hx⟩, rfl⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨hs, hφ⟩ := fixed_ne_zero h hbox hx hx0
    exact absurd ((exists_root_iff h S).1 ⟨_, hs, hφ⟩) (not_lt.2 hS)

private theorem endemicPrevalence_eq_root (h : Pos P) {S : Finset ι} {s : ℝ} (hs : 0 < s)
    (hφ : P.φ S s = 1) : P.endemicPrevalence S = s := by
  obtain ⟨hbox, hfix, -, hsum⟩ := eqm_fixed h hs hφ
  refine IsGreatest.csSup_eq ⟨⟨_, ⟨hbox, hfix⟩, hsum⟩, ?_⟩
  rintro _ ⟨x, ⟨hbox', hx⟩, rfl⟩
  by_cases hx0 : x = 0
  · simp [hx0, hs.le]
  · obtain ⟨hs', hφ'⟩ := fixed_ne_zero h hbox' hx hx0
    exact (root_unique h hs' hs hφ' hφ).le

private theorem endemicPrevalence_of_fixed (h : Pos P) {S : Finset ι} {x : ι → ℝ}
    (hbox : x ∈ Icc (0 : ι → ℝ) 1) (hx : P.alwaysActiveMap S x = x) (hx0 : x ≠ 0) :
    P.endemicPrevalence S = ∑ t ∈ S, P.m t * x t :=
  have hr := fixed_ne_zero h hbox hx hx0
  endemicPrevalence_eq_root h hr.1 hr.2

private theorem endemicPrevalence_pos_iff (h : Pos P) (S : Finset ι) :
    0 < P.endemicPrevalence S ↔ P.δ < P.β * ∑ t ∈ S, P.m t * P.deg t := by
  constructor
  · intro hpos
    by_contra hS
    rw [endemicPrevalence_eq_zero h (not_lt.1 hS)] at hpos
    exact lt_irrefl _ hpos
  · intro hS
    obtain ⟨s, hs, hφ⟩ := (exists_root_iff h S).2 hS
    rw [endemicPrevalence_eq_root h hs hφ]
    exact hs

private theorem endemicPrevalence_nonneg (h : Pos P) (S : Finset ι) :
    0 ≤ P.endemicPrevalence S := by
  by_cases hS : P.δ < P.β * ∑ t ∈ S, P.m t * P.deg t
  · exact ((endemicPrevalence_pos_iff h S).2 hS).le
  · rw [endemicPrevalence_eq_zero h (not_lt.1 hS)]

private theorem exists_fixed_iff (h : Pos P) (S : Finset ι) :
    (∃ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 ∧ P.alwaysActiveMap S x = x) ↔
      P.δ < P.β * ∑ t ∈ S, P.m t * P.deg t := by
  constructor
  · rintro ⟨x, hbox, hx0, hx⟩
    have hr := fixed_ne_zero h hbox hx hx0
    exact (exists_root_iff h S).1 ⟨_, hr.1, hr.2⟩
  · intro hS
    obtain ⟨s, hs, hφ⟩ := (exists_root_iff h S).2 hS
    obtain ⟨hbox, hfix, hne, -⟩ := eqm_fixed h hs hφ
    exact ⟨_, hbox, hne, hfix⟩

private theorem endemicPrevalence_le_of_subset (h : Pos P) {S T : Finset ι} (hST : S ⊆ T) :
    P.endemicPrevalence S ≤ P.endemicPrevalence T := by
  by_cases hS : P.δ < P.β * ∑ t ∈ S, P.m t * P.deg t
  · have hT : P.δ < P.β * ∑ t ∈ T, P.m t * P.deg t := by
      refine lt_of_lt_of_le hS (mul_le_mul_of_nonneg_left ?_ h.β_pos.le)
      exact sum_le_sum_of_subset_of_nonneg hST fun t _ _ => (mul_pos (h.m_pos t) (h.deg_pos t)).le
    obtain ⟨s, hs, hφ⟩ := (exists_root_iff h S).2 hS
    obtain ⟨s', hs', hφ'⟩ := (exists_root_iff h T).2 hT
    rw [endemicPrevalence_eq_root h hs hφ, endemicPrevalence_eq_root h hs' hφ']
    have hTne : T.Nonempty := by
      by_contra hT'
      rw [Finset.not_nonempty_iff_eq_empty] at hT'
      simp [φ, hT'] at hφ'
    by_contra hlt
    push Not at hlt
    have h1 : P.φ S s ≤ P.φ T s := sum_le_sum_of_subset_of_nonneg hST fun t _ _ =>
      div_nonneg (mul_nonneg (h.m_pos t).le (h.c_pos t).le) (h.den_pos t hs.le).le
    have h2 := φ_strictAntiOn h hTne (Set.mem_Ici.2 hs'.le) (Set.mem_Ici.2 hs.le) hlt
    linarith
  · rw [endemicPrevalence_eq_zero h (not_lt.1 hS)]
    exact endemicPrevalence_nonneg h T

/-! ### The closed-loop dynamics -/

section ClosedLoop

variable [Fintype ι]

omit [DecidableEq ι] in
private theorem prevalence_nonneg (h : Pos P) {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) :
    0 ≤ P.prevalence x :=
  sum_nonneg fun t _ => mul_nonneg (h.m_pos t).le (hx.1 t)

omit [DecidableEq ι] in
private theorem prevalence_le_one (h : Pos P) (hm1 : ∑ d, P.m d = 1) {x : ι → ℝ}
    (hx : x ∈ Icc (0 : ι → ℝ) 1) : P.prevalence x ≤ 1 :=
  calc P.prevalence x ≤ ∑ t, P.m t * 1 :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hx.2 t) (h.m_pos t).le
    _ = 1 := by simp [hm1]

omit [DecidableEq ι] in
private theorem closedLoop_mapsTo (h : Pos P) (hδ1 : P.δ ≤ 1) (hβdeg : ∀ d, P.β * P.deg d ≤ 1)
    (hm1 : ∑ d, P.m d = 1) : MapsTo P.closedLoopMap (Icc 0 1) (Icc 0 1) := by
  intro x hx
  have hs0 := prevalence_nonneg h hx
  have hs1 := prevalence_le_one h hm1 hx
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have hxd0 : 0 ≤ x d := hx.1 d
    have hxd1 : x d ≤ 1 := hx.2 d
    have h1 : 0 ≤ (1 - P.δ) * x d := mul_nonneg (by linarith) hxd0
    have h2 : 0 ≤ (1 - x d) * (P.β * P.deg d * P.prevalence x) :=
      mul_nonneg (by linarith) (mul_nonneg (h.c_pos d).le hs0)
    simp only [closedLoopMap, Pi.zero_apply]
    split_ifs <;> linarith
  · have hxd0 : 0 ≤ x d := hx.1 d
    have hxd1 : x d ≤ 1 := hx.2 d
    have hc : P.β * P.deg d * P.prevalence x ≤ 1 := by
      calc P.β * P.deg d * P.prevalence x ≤ 1 * 1 :=
            mul_le_mul (hβdeg d) hs1 hs0 zero_le_one
        _ = 1 := one_mul 1
    have h3 : (1 - x d) * (P.β * P.deg d * P.prevalence x) ≤ (1 - x d) * 1 :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    have h4 : 0 ≤ P.δ * x d := mul_nonneg h.δ_pos.le hxd0
    simp only [closedLoopMap, Pi.one_apply]
    split_ifs <;> nlinarith

omit [DecidableEq ι] in
/- Below the threshold `δ ≥ β ∑_d m_d deg_d` the prevalence drops by at least
`β x̄ ∑_d m_d deg_d x_d` in one step, whatever the activation decisions. -/
private theorem prevalence_closedLoop_le (h : Pos P) (hDF : P.β * ∑ d, P.m d * P.deg d ≤ P.δ)
    {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) :
    P.prevalence (P.closedLoopMap x) ≤
      P.prevalence x - P.β * P.prevalence x * ∑ d, P.m d * P.deg d * x d := by
  have hs0 := prevalence_nonneg h hx
  have key : ∀ d, P.m d * P.closedLoopMap x d ≤
      P.m d * ((1 - P.δ) * x d + (1 - x d) * (P.β * P.deg d * P.prevalence x)) := by
    intro d
    refine mul_le_mul_of_nonneg_left ?_ (h.m_pos d).le
    have hxd1 : x d ≤ 1 := hx.2 d
    have h2 : 0 ≤ (1 - x d) * (P.β * P.deg d * P.prevalence x) :=
      mul_nonneg (by linarith) (mul_nonneg (h.c_pos d).le hs0)
    simp only [closedLoopMap]
    split_ifs <;> linarith
  have e : ∀ s : ℝ, ∑ d, P.m d * ((1 - P.δ) * x d + (1 - x d) * (P.β * P.deg d * s)) =
      (1 - P.δ) * ∑ d, P.m d * x d + P.β * s * ∑ d, P.m d * P.deg d -
        P.β * s * ∑ d, P.m d * P.deg d * x d := fun s => by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hle := sum_le_sum fun d (_ : d ∈ Finset.univ) => key d
  rw [e] at hle
  have : P.prevalence x * (P.β * ∑ d, P.m d * P.deg d) ≤ P.prevalence x * P.δ :=
    mul_le_mul_of_nonneg_left hDF hs0
  calc P.prevalence (P.closedLoopMap x) = ∑ d, P.m d * P.closedLoopMap x d := rfl
    _ ≤ _ := hle
    _ = (1 - P.δ) * P.prevalence x + P.β * P.prevalence x * ∑ d, P.m d * P.deg d -
        P.β * P.prevalence x * ∑ d, P.m d * P.deg d * x d := rfl
    _ ≤ _ := by nlinarith

end ClosedLoop

end ActivationParams

/-! ### Main results -/

open ActivationParams

section General

variable {ι : Type*} [DecidableEq ι] (P : ActivationParams ι)

/-- **Equilibria of the always-active activity-driven SIS dynamics.** Let `P` have `δ > 0`, `β > 0`,
and `deg d > 0` and `m d > 0` for every class `d`, and let `S` be a finite set of classes. If
`δ ≥ β ∑_{t ∈ S} m_t deg_t`, then `0` is the only equilibrium of the always-active dynamics on `S`
(`alwaysActiveMap`) in the box `[0, 1]^ι`. Otherwise it has exactly one equilibrium `x*` in the box
other than `0`. Every such equilibrium `x*` has `0 < x*_d < 1` for `d ∈ S` and `x*_d = 0` for
`d ∉ S`, and its prevalence `∑_{t ∈ S} m_t x*_t` is `x̄**(S)` (`endemicPrevalence`).

Source: Hota, Sneh and Gupta (2022), SIAM Journal on Control and Optimization 60, S92–S118,
numbering of arXiv:2011.00445v2 (the version read), Proposition 4.7, for the dynamics (4.10) on the
classes of `D'` alone, with `δ, β ∈ (0, 1]` and `β d ∑_{t ∈ D'} m_t ≤ 1` for `d ∈ D'`, which states
`x*_t(D') > 0`; the bound `x*_d < 1` is derived here. -/
theorem alwaysActive_equilibria (hδ : 0 < P.δ) (hβ : 0 < P.β) (hdeg : ∀ d, 0 < P.deg d)
    (hm : ∀ d, 0 < P.m d) (S : Finset ι) :
    (P.β * ∑ t ∈ S, P.m t * P.deg t ≤ P.δ →
      ∀ x ∈ Icc (0 : ι → ℝ) 1, P.alwaysActiveMap S x = x ↔ x = 0) ∧
    (P.δ < P.β * ∑ t ∈ S, P.m t * P.deg t →
      ∃! xs, xs ∈ Icc (0 : ι → ℝ) 1 ∧ xs ≠ 0 ∧ P.alwaysActiveMap S xs = xs) ∧
    ∀ xs ∈ Icc (0 : ι → ℝ) 1, xs ≠ 0 → P.alwaysActiveMap S xs = xs →
      (∀ d ∈ S, 0 < xs d ∧ xs d < 1) ∧ (∀ d ∉ S, xs d = 0) ∧
      ∑ t ∈ S, P.m t * xs t = P.endemicPrevalence S := by
  have h : Pos P := ⟨hδ, hβ, hdeg, hm⟩
  refine ⟨fun hS x hx => ⟨fun hfix => ?_, fun hx0 => hx0 ▸ (zero_mem_fixed (P := P) S).2⟩,
    fun hS => ?_, fun xs hbox hx0 hfix => ?_⟩
  · by_contra hx0
    exact (not_lt.2 hS) ((exists_fixed_iff h S).1 ⟨x, hx, hx0, hfix⟩)
  · obtain ⟨s, hs, hφ⟩ := (exists_root_iff h S).2 hS
    obtain ⟨hbox, hfix, hne, -⟩ := eqm_fixed h hs hφ
    refine ⟨_, ⟨hbox, hne, hfix⟩, fun y ⟨hybox, hy0, hyfix⟩ => ?_⟩
    have hr := fixed_ne_zero h hybox hyfix hy0
    rw [fixed_eq_eqm h hybox hyfix, root_unique h hr.1 hs hr.2 hφ]
  · have hr := fixed_ne_zero h hbox hfix hx0
    have hxs := fixed_eq_eqm h hbox hfix
    refine ⟨fun d hd => ?_, fun d hd => (fixed_spec h hfix d).1 hd,
      (endemicPrevalence_of_fixed h hbox hfix hx0).symm⟩
    have hden := h.den_pos d hr.1.le
    have hnum := mul_pos (h.c_pos d) hr.1
    rw [hxs]
    simp only [eqm, hd, ↓reduceIte]
    exact ⟨div_pos hnum hden, (div_lt_one hden).2 (by linarith [h.δ_pos])⟩

/-- **The always-active endemic prevalence grows with the set of classes.** Let `P` have `δ > 0`,
`β > 0`, and `deg d > 0` and `m d > 0` for every class `d`, and let `S ⊆ T` be finite sets of
classes. If the always-active dynamics on `S` (`alwaysActiveMap`) has an equilibrium in the box
`[0, 1]^ι` other than `0`, so does the one on `T`; and `x̄**(S) ≤ x̄**(T)` (`endemicPrevalence`).

Source: Hota, Sneh and Gupta (2022), SIAM Journal on Control and Optimization 60, S92–S118,
numbering of arXiv:2011.00445v2 (the version read), Proposition 4.8, which states it for `D' ⊆ D`
when the dynamics (4.10) on `D'` has an endemic state, with `δ, β ∈ (0, 1]` and
`β d ∑_{t ∈ D} m_t ≤ 1` for `d ∈ D`. -/
theorem endemicPrevalence_mono (hδ : 0 < P.δ) (hβ : 0 < P.β) (hdeg : ∀ d, 0 < P.deg d)
    (hm : ∀ d, 0 < P.m d) {S T : Finset ι} (hST : S ⊆ T) :
    ((∃ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 ∧ P.alwaysActiveMap S x = x) →
      ∃ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 ∧ P.alwaysActiveMap T x = x) ∧
    P.endemicPrevalence S ≤ P.endemicPrevalence T := by
  have h : Pos P := ⟨hδ, hβ, hdeg, hm⟩
  refine ⟨fun hS => (exists_fixed_iff h T).2 ?_, endemicPrevalence_le_of_subset h hST⟩
  refine lt_of_lt_of_le ((exists_fixed_iff h S).1 hS) (mul_le_mul_of_nonneg_left ?_ hβ.le)
  exact sum_le_sum_of_subset_of_nonneg hST fun t _ _ => (mul_pos (hm t) (hdeg t)).le

end General

/-- **Disease-free equilibrium of the SIS epidemic under game-theoretic activation.** Let `P` have
`0 < δ ≤ 1`, `β > 0`, and `deg d > 0`, `β deg_d ≤ 1` and `m d > 0` for every class `d`, with
`∑_d m_d = 1`, and let `δ ≥ β ∑_d m_d deg_d`. Then, whatever `L`, `0` is the only equilibrium of the
closed-loop dynamics `g` (`closedLoopMap`) in the box `[0, 1]^ι`, and it is asymptotically stable
relative to the box with domain of attraction the box: it is Lyapunov stable relative to the box
(`IsLyapunovStableOn`), and every orbit `k ↦ g^[k] x` starting in the box tends to `0`.

Source: Hota, Sneh and Gupta (2022), SIAM Journal on Control and Optimization 60, S92–S118,
numbering of arXiv:2011.00445v2 (the version read), Theorem 4.9, item 1, for `β, δ ∈ (0, 1]` and
integer degrees `d_1 < ⋯ < d_p` with `β d_p ≤ 1`, which calls `0` asymptotically stable with region
of attraction `[0, 1]^p` without defining stability. -/
theorem closedLoop_disease_free {ι : Type*} [Fintype ι] (P : ActivationParams ι) (hδ : 0 < P.δ)
    (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β) (hdeg : ∀ d, 0 < P.deg d) (hβdeg : ∀ d, P.β * P.deg d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1)
    (hDF : P.β * ∑ d, P.m d * P.deg d ≤ P.δ) :
    (∀ x ∈ Icc (0 : ι → ℝ) 1, P.closedLoopMap x = x ↔ x = 0) ∧
      IsLyapunovStableOn P.closedLoopMap (Icc 0 1) 0 ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, Tendsto (fun k => P.closedLoopMap^[k] x) atTop (𝓝 0) := by
  classical
  have h : Pos P := ⟨hδ, hβ, hdeg, hm⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    simp [hc] at hm1
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_min_image Finset.univ P.deg hne
  obtain ⟨d₁, -, hd₁⟩ := Finset.exists_min_image Finset.univ P.m hne
  have hc : 0 < P.β * P.deg d₀ := h.c_pos d₀
  have hmaps := closedLoop_mapsTo h hδ1 hβdeg hm1
  -- one coordinate is at most the prevalence divided by its mass
  have hcoord : ∀ x ∈ Icc (0 : ι → ℝ) 1, ∀ d, P.m d * x d ≤ P.prevalence x := fun x hx d =>
    Finset.single_le_sum (f := fun t => P.m t * x t)
      (fun t _ => mul_nonneg (hm t).le (hx.1 t)) (Finset.mem_univ d)
  have hstep : ∀ x ∈ Icc (0 : ι → ℝ) 1, P.prevalence (P.closedLoopMap x) ≤
      P.prevalence x - P.β * P.deg d₀ * P.prevalence x ^ 2 := by
    intro x hx
    have hs0 := prevalence_nonneg h hx
    have hW : P.deg d₀ * P.prevalence x ≤ ∑ d, P.m d * P.deg d * x d := by
      rw [prevalence, mul_sum]
      refine sum_le_sum fun d _ => ?_
      have := mul_nonneg (hm d).le (hx.1 d)
      nlinarith [hd₀ d (Finset.mem_univ d)]
    have := prevalence_closedLoop_le h hDF hx
    nlinarith [mul_le_mul_of_nonneg_left hW (mul_nonneg hβ.le hs0)]
  have horbit : ∀ x ∈ Icc (0 : ι → ℝ) 1, ∀ k, P.closedLoopMap^[k] x ∈ Icc (0 : ι → ℝ) 1 :=
    fun x hx k => hmaps.iterate k hx
  have hsucc : ∀ x ∈ Icc (0 : ι → ℝ) 1, ∀ k, P.prevalence (P.closedLoopMap^[k + 1] x) ≤
      P.prevalence (P.closedLoopMap^[k] x) -
        P.β * P.deg d₀ * P.prevalence (P.closedLoopMap^[k] x) ^ 2 := fun x hx k => by
    rw [iterate_succ_apply']
    exact hstep _ (horbit x hx k)
  have hanti : ∀ x ∈ Icc (0 : ι → ℝ) 1, Antitone fun k => P.prevalence (P.closedLoopMap^[k] x) :=
    fun x hx => antitone_nat_of_succ_le fun k => by
      nlinarith [hsucc x hx k, sq_nonneg (P.prevalence (P.closedLoopMap^[k] x))]
  refine ⟨fun x hx => ⟨fun hfix => ?_, fun hx0 => ?_⟩, fun ε hε => ?_, fun x hx => ?_⟩
  · have h1 := hstep x hx
    rw [hfix] at h1
    have hsq : P.prevalence x ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hc hcon]
    have hs0 : P.prevalence x = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
    funext d
    have h2 := hcoord x hx d
    have h3 : 0 ≤ x d := hx.1 d
    rw [hs0] at h2
    have : P.m d * x d = 0 := le_antisymm h2 (mul_nonneg (hm d).le h3)
    exact (mul_eq_zero.1 this).resolve_left (hm d).ne'
  · subst hx0
    funext d
    simp [closedLoopMap, prevalence]
  · refine ⟨ε * P.m d₁, mul_pos hε (hm d₁), fun y hy hyd n => ?_⟩
    rw [dist_zero_right] at hyd ⊢
    have hy0 : P.prevalence y ≤ ‖y‖ := by
      calc P.prevalence y ≤ ∑ t, P.m t * ‖y‖ := sum_le_sum fun t _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hm t).le
            exact (le_abs_self (y t)).trans ((Real.norm_eq_abs (y t)).symm.le.trans
              (norm_le_pi_norm y t))
        _ = ‖y‖ := by rw [← sum_mul, hm1, one_mul]
    refine (pi_norm_lt_iff hε).2 fun d => ?_
    have hnd := horbit y hy n
    have h0 : 0 ≤ P.closedLoopMap^[n] y d := hnd.1 d
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have h1 := hcoord _ hnd d
    have h2 := hanti y hy (Nat.zero_le n)
    simp only [iterate_zero, id_eq] at h2
    have h3 : P.m d₁ * P.closedLoopMap^[n] y d ≤ P.m d * P.closedLoopMap^[n] y d :=
      mul_le_mul_of_nonneg_right (hd₁ d (Finset.mem_univ d)) h0
    by_contra hge
    push Not at hge
    nlinarith [mul_le_mul_of_nonneg_left hge (hm d₁).le]
  · have hs : Tendsto (fun k => P.prevalence (P.closedLoopMap^[k] x)) atTop (𝓝 0) :=
      tendsto_zero_of_le_sub_mul_sq hc (fun k => prevalence_nonneg h (horbit x hx k)) (hsucc x hx)
    refine tendsto_pi_nhds.2 fun d => ?_
    refine squeeze_zero (fun k => (horbit x hx k).1 d) (fun k => ?_)
      ((hs.div_const (P.m d)).congr' (Eventually.of_forall fun _ => rfl) |>.trans (by simp))
    rw [le_div_iff₀ (hm d), mul_comm]
    exact hcoord _ (horbit x hx k) d

section Ordered

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {P : ActivationParams ι}

omit [Fintype ι] [LinearOrder ι] in
private theorem threshold_pos (h : Pos P) (hL : 0 < P.L) (d : ι) : 0 < P.threshold d :=
  one_div_pos.2 (mul_pos (mul_pos hL h.β_pos) (h.deg_pos d))

omit [Fintype ι] in
private theorem threshold_lt (h : Pos P) (hL : 0 < P.L) (hmono : StrictMono P.deg) {i j : ι}
    (hij : i < j) : P.threshold j < P.threshold i :=
  one_div_lt_one_div_of_lt (mul_pos (mul_pos hL h.β_pos) (h.deg_pos i))
    (mul_lt_mul_of_pos_left (hmono hij) (mul_pos hL h.β_pos))

omit [Fintype ι] in
private theorem threshold_le (h : Pos P) (hL : 0 < P.L) (hmono : StrictMono P.deg) {i j : ι}
    (hij : i ≤ j) : P.threshold j ≤ P.threshold i := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (threshold_lt h hL hmono hij).le
  · exact le_rfl

private theorem mem_classesUpTo {j t : ι} : t ∈ classesUpTo j ↔ t ≤ j := by
  simp [classesUpTo]

/- At a state that vanishes off the set `A` of the classes that activate there, the closed-loop
map agrees with the always-active map on `A`. -/
private theorem closedLoop_eq_alwaysActive {A : Finset ι} {x : ι → ℝ}
    (hA : ∀ d, d ∈ A ↔ P.prevalence x ≤ P.threshold d) (hx : ∀ d ∉ A, x d = 0) :
    P.closedLoopMap x = P.alwaysActiveMap A x := by
  have hsum : ∑ t ∈ A, P.m t * x t = P.prevalence x :=
    Finset.sum_subset (Finset.subset_univ A) fun t _ ht => by rw [hx t ht, mul_zero]
  funext d
  simp only [closedLoopMap, alwaysActiveMap, hsum]
  by_cases hd : d ∈ A
  · simp only [hd, (hA d).1 hd, ↓reduceIte]
  · have : ¬ P.prevalence x ≤ P.threshold d := fun h' => hd ((hA d).2 h')
    simp only [hd, this, ↓reduceIte]

private theorem closedLoop_fixed_iff (h : Pos P) {A : Finset ι} {x : ι → ℝ}
    (hA : ∀ d, d ∈ A ↔ P.prevalence x ≤ P.threshold d) :
    P.closedLoopMap x = x ↔ P.alwaysActiveMap A x = x := by
  constructor
  · intro hfix
    have hx : ∀ d ∉ A, x d = 0 := fun d hd => by
      have e := congrFun hfix d
      have hn : ¬ P.prevalence x ≤ P.threshold d := fun h' => hd ((hA d).2 h')
      simp only [closedLoopMap, hn, ↓reduceIte, add_zero] at e
      have : P.δ * x d = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h.δ_pos.ne'
    rw [← closedLoop_eq_alwaysActive hA hx]
    exact hfix
  · intro hfix
    rw [closedLoop_eq_alwaysActive hA fun d hd => (fixed_spec h hfix d).1 hd]
    exact hfix

/- At an equilibrium other than `0`, the classes that activate are those up to some class. -/
private theorem exists_active_classesUpTo (h : Pos P) (hL : 0 < P.L) (hmono : StrictMono P.deg)
    {x : ι → ℝ} (hx0 : x ≠ 0) (hfix : P.closedLoopMap x = x) :
    ∃ k, ∀ d, d ∈ classesUpTo k ↔ P.prevalence x ≤ P.threshold d := by
  set A : Finset ι := {d | P.prevalence x ≤ P.threshold d} with hA_def
  have hA : ∀ d, d ∈ A ↔ P.prevalence x ≤ P.threshold d := fun d => by simp [hA_def]
  obtain ⟨d₀, hd₀⟩ := Function.ne_iff.1 hx0
  have hne : A.Nonempty := by
    refine ⟨d₀, (hA d₀).2 ?_⟩
    by_contra hc
    have hfix' := (closedLoop_fixed_iff h hA).1 hfix
    exact hd₀ ((fixed_spec h hfix' d₀).1 fun hmem => hc ((hA d₀).1 hmem))
  refine ⟨A.max' hne, fun d => ?_⟩
  rw [mem_classesUpTo]
  constructor
  · intro hd
    exact ((hA _).1 (A.max'_mem hne)).trans (threshold_le h hL hmono hd)
  · intro hd
    exact A.le_max' d ((hA d).2 hd)

/- An equilibrium other than `0` in the box is an equilibrium of the always-active dynamics on
the classes up to some class `k`, whose endemic prevalence is its prevalence `x̄`, with
`x̄ ≤ θ_k` and `θ_j < x̄` for `j > k`. -/
private theorem fixed_spec_ordered (h : Pos P) (hL : 0 < P.L) (hmono : StrictMono P.deg)
    {x : ι → ℝ} (hbox : x ∈ Icc (0 : ι → ℝ) 1) (hx0 : x ≠ 0) (hfix : P.closedLoopMap x = x) :
    ∃ k, P.alwaysActiveMap (classesUpTo k) x = x ∧
      P.endemicPrevalence (classesUpTo k) = P.prevalence x ∧
      P.prevalence x ≤ P.threshold k ∧ ∀ j, k < j → P.threshold j < P.prevalence x := by
  obtain ⟨k, hk⟩ := exists_active_classesUpTo h hL hmono hx0 hfix
  have hfix' := (closedLoop_fixed_iff h hk).1 hfix
  have hsum : ∑ t ∈ classesUpTo k, P.m t * x t = P.prevalence x :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
      rw [(fixed_spec h hfix' t).1 ht, mul_zero]
  refine ⟨k, hfix', (endemicPrevalence_of_fixed h hbox hfix' hx0).trans hsum,
    (hk k).1 (mem_classesUpTo.2 le_rfl), fun j hj => ?_⟩
  by_contra hc
  push Not at hc
  exact absurd (mem_classesUpTo.1 ((hk j).2 hc)) (not_le.2 hj)

/- Under the existence condition, an equilibrium other than `0` in the box of the always-active
dynamics on the classes up to `r` is one of the closed-loop dynamics. -/
private theorem closedLoop_fixed_of (h : Pos P) (hL : 0 < P.L) (hmono : StrictMono P.deg)
    {r : ι} (hr : P.endemicPrevalence (classesUpTo r) ≤ P.threshold r)
    (hcond : ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r))
    {x : ι → ℝ} (hbox : x ∈ Icc (0 : ι → ℝ) 1) (hx0 : x ≠ 0)
    (hfix : P.alwaysActiveMap (classesUpTo r) x = x) : P.closedLoopMap x = x := by
  have hsum : ∑ t ∈ classesUpTo r, P.m t * x t = P.prevalence x :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
      rw [(fixed_spec h hfix t).1 ht, mul_zero]
  have hprev : P.prevalence x = P.endemicPrevalence (classesUpTo r) :=
    hsum.symm.trans (endemicPrevalence_of_fixed h hbox hfix hx0).symm
  refine (closedLoop_fixed_iff h fun d => ?_).2 hfix
  rw [mem_classesUpTo, hprev]
  constructor
  · intro hd
    exact hr.trans (threshold_le h hL hmono hd)
  · intro hd
    by_contra hc
    push Not at hc
    exact absurd hd (not_le.2 (hcond d hc))

end Ordered

/-- **Endemic equilibrium of the SIS epidemic under game-theoretic activation.** Let `P` have
`δ > 0`, `β > 0`, `L > 0`, and `m d > 0` for every class `d`, and positive degrees strictly
increasing along the linearly ordered classes, `d_1 < ⋯ < d_p`; let `δ < β ∑_d m_d deg_d`. Write
`D_j` for the classes up to `d_j` (`classesUpTo`), `θ_d = 1 / (L β deg_d)` (`threshold`), and
`x̄**(D_j)` for the endemic prevalence of the always-active dynamics on `D_j` (`endemicPrevalence`).
Let `d_r` be the largest class with `x̄**(D_r) ≤ θ_{d_r}`. Then the closed-loop dynamics
(`closedLoopMap`) has an equilibrium other than `0` in the box `[0, 1]^ι` if and only if
`d_r = d_p`, or `θ_{d_j} < x̄**(D_r)` for every class `d_j > d_r`. In that case it has exactly
one such equilibrium `x*_cl`; the equilibria other than `0` in the box of the closed-loop dynamics
are those of the always-active dynamics on `D_r` (`alwaysActiveMap`); and `x*_cl` is positive on the
classes of `D_r` and `0` on the classes `d > d_r`.

Source: Hota, Sneh and Gupta (2022), SIAM Journal on Control and Optimization 60, S92–S118,
numbering of arXiv:2011.00445v2 (the version read), Theorem 4.9, item 2, for `β, δ ∈ (0, 1]`,
integer degrees and `β d_p ≤ 1`. -/
theorem closedLoop_endemic_iff {ι : Type*} [Fintype ι] [LinearOrder ι] (P : ActivationParams ι)
    (hδ : 0 < P.δ) (hβ : 0 < P.β) (hL : 0 < P.L) (hdeg : ∀ d, 0 < P.deg d)
    (hmono : StrictMono P.deg) (hm : ∀ d, 0 < P.m d)
    (hend : P.δ < P.β * ∑ d, P.m d * P.deg d) {r : ι}
    (hr : P.endemicPrevalence (classesUpTo r) ≤ P.threshold r)
    (hmax : ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo j)) :
    ((∃ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 ∧ P.closedLoopMap x = x) ↔
      (∀ j, j ≤ r) ∨ ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r)) ∧
    (((∀ j, j ≤ r) ∨ ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r)) →
      (∃! x, x ∈ Icc (0 : ι → ℝ) 1 ∧ x ≠ 0 ∧ P.closedLoopMap x = x) ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 →
        (P.closedLoopMap x = x ↔ P.alwaysActiveMap (classesUpTo r) x = x) ∧
        (P.closedLoopMap x = x → (∀ d, d ≤ r → 0 < x d) ∧ ∀ d, r < d → x d = 0)) := by
  have h : Pos P := ⟨hδ, hβ, hdeg, hm⟩
  have hcond_of : ((∀ j, j ≤ r) ∨
      ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r)) →
      ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r) := by
    rintro (hlast | hc) j hj
    · exact absurd (hlast j) (not_le.2 hj)
    · exact hc j hj
  have hnec : ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 → P.closedLoopMap x = x →
      P.alwaysActiveMap (classesUpTo r) x = x ∧
        ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r) := by
    intro x hbox hx0 hfix
    obtain ⟨k, hfixk, hek, hk, hkj⟩ := fixed_spec_ordered h hL hmono hbox hx0 hfix
    have hkr : k = r := by
      rcases lt_trichotomy k r with hlt | heq | hgt
      · have h1 := hkj r hlt
        have h2 := endemicPrevalence_le_of_subset h (S := classesUpTo k)
          (T := classesUpTo r) fun t ht =>
            mem_classesUpTo.2 ((mem_classesUpTo.1 ht).trans hlt.le)
        linarith
      · exact heq
      · have := hmax k hgt
        linarith
    subst hkr
    exact ⟨hfixk, fun j hj => by rw [hek]; exact hkj j hj⟩
  have hiff : ((∀ j, j ≤ r) ∨
      ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r)) →
      ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 →
        (P.closedLoopMap x = x ↔ P.alwaysActiveMap (classesUpTo r) x = x) :=
    fun hc x hbox hx0 => ⟨fun hfix => (hnec x hbox hx0 hfix).1,
      closedLoop_fixed_of h hL hmono hr (hcond_of hc) hbox hx0⟩
  have hexists : ((∀ j, j ≤ r) ∨
      ∀ j, r < j → P.threshold j < P.endemicPrevalence (classesUpTo r)) →
      ∃ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 ∧ P.closedLoopMap x = x := by
    intro hc
    have hpos : 0 < P.endemicPrevalence (classesUpTo r) := by
      by_cases hlast : ∀ j, j ≤ r
      · have huniv : classesUpTo r = Finset.univ :=
          Finset.eq_univ_of_forall fun t => mem_classesUpTo.2 (hlast t)
        rw [huniv]
        exact (endemicPrevalence_pos_iff h _).2 hend
      · push Not at hlast
        obtain ⟨j, hj⟩ := hlast
        exact (threshold_pos h hL j).trans (hcond_of hc j hj)
    obtain ⟨x, hbox, hx0, hfix⟩ :=
      (exists_fixed_iff h _).2 ((endemicPrevalence_pos_iff h _).1 hpos)
    exact ⟨x, hbox, hx0, closedLoop_fixed_of h hL hmono hr (hcond_of hc) hbox hx0 hfix⟩
  refine ⟨⟨fun ⟨x, hbox, hx0, hfix⟩ => Or.inr (hnec x hbox hx0 hfix).2, hexists⟩,
    fun hc => ?_⟩
  obtain ⟨x, hbox, hx0, hfix⟩ := hexists hc
  refine ⟨⟨x, ⟨hbox, hx0, hfix⟩, fun y ⟨hybox, hy0, hyfix⟩ => ?_⟩,
    fun y hybox hy0 => ⟨hiff hc y hybox hy0, fun hyfix => ?_⟩⟩
  · have hx' := (hiff hc x hbox hx0).1 hfix
    have hy' := (hiff hc y hybox hy0).1 hyfix
    rw [fixed_eq_eqm h hybox hy', fixed_eq_eqm h hbox hx',
      ← endemicPrevalence_of_fixed h hybox hy' hy0, ← endemicPrevalence_of_fixed h hbox hx' hx0]
  · have hy' := (hiff hc y hybox hy0).1 hyfix
    obtain ⟨hpos, hzero, -⟩ := (alwaysActive_equilibria P hδ hβ hdeg hm _).2.2 y hybox hy0 hy'
    exact ⟨fun d hd => (hpos d (mem_classesUpTo.2 hd)).1,
      fun d hd => hzero d fun hmem => absurd (mem_classesUpTo.1 hmem) (not_le.2 hd)⟩

/-- **No endemic equilibrium under game-theoretic activation without an activating class.** Let `P`
have `δ > 0`, `β > 0`, `L > 0`, and `m d > 0` for every class `d`, and positive degrees strictly
increasing along the linearly ordered classes. Write `D_d` for the classes up to `d`
(`classesUpTo`), `θ_d = 1 / (L β deg_d)` (`threshold`), and `x̄**(D_d)` for the endemic prevalence
of the always-active dynamics on `D_d` (`endemicPrevalence`), and let `θ_d < x̄**(D_d)` for every
class `d`, so that no class `d_r` has `x̄**(D_r) ≤ θ_{d_r}`. Then `0` is the only equilibrium in the
box `[0, 1]^ι` of the closed-loop dynamics (`closedLoopMap`).

Source: derived here, not stated in the source: Theorem 4.9 of Hota, Sneh and Gupta (2022), SIAM
Journal on Control and Optimization 60, S92–S118, numbering of arXiv:2011.00445v2 (the version
read), takes the largest degree `d_r` with `x̄**(D_r) ≤ 1/(Lβd_r)` without treating the case where
there is none. -/
theorem closedLoop_eq_zero_of_forall_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ActivationParams ι)
    (hδ : 0 < P.δ) (hβ : 0 < P.β) (hL : 0 < P.L) (hdeg : ∀ d, 0 < P.deg d)
    (hmono : StrictMono P.deg) (hm : ∀ d, 0 < P.m d)
    (hnone : ∀ j, P.threshold j < P.endemicPrevalence (classesUpTo j)) :
    ∀ x ∈ Icc (0 : ι → ℝ) 1, P.closedLoopMap x = x → x = 0 := by
  have h : Pos P := ⟨hδ, hβ, hdeg, hm⟩
  intro x hbox hfix
  by_contra hx0
  obtain ⟨k, -, hek, hk, -⟩ := fixed_spec_ordered h hL hmono hbox hx0 hfix
  have := hnone k
  linarith

/-! ### One class -/

section Homogeneous

-- The closed-loop map of a single class, `y ↦ (1 - δ) y + [y ≤ θ] (1 - y) c y`.
private noncomputable def hmap (δ c θ y : ℝ) : ℝ :=
  (1 - δ) * y + if y ≤ θ then (1 - y) * (c * y) else 0

variable {δ c θ : ℝ}

private theorem hmap_of_le {y : ℝ} (hy : y ≤ θ) :
    hmap δ c θ y = (1 - δ) * y + (1 - y) * (c * y) := by
  simp [hmap, hy]

private theorem hmap_of_lt {y : ℝ} (hy : θ < y) : hmap δ c θ y = (1 - δ) * y := by
  simp [hmap, not_le.2 hy]

private theorem hmap_sub (hc : c ≠ 0) {y : ℝ} (hy : y ≤ θ) :
    hmap δ c θ y - (1 - δ / c) = (y - (1 - δ / c)) * (1 - c * y) := by
  rw [hmap_of_le hy]
  field_simp
  ring

private theorem hmap_mem (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : hmap δ c θ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hy0, hy1⟩ := hy
  have h1 : 0 ≤ (1 - y) * (c * y) := mul_nonneg (by linarith) (mul_nonneg hc hy0)
  have h2 : c * y ≤ 1 := by nlinarith
  have h3 : (1 - y) * (c * y) ≤ (1 - y) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 0 ≤ δ * y := mul_nonneg hδ hy0
  unfold hmap
  split_ifs <;> constructor <;> nlinarith

private theorem hmap_pos (hδ1 : δ < 1) (hc : 0 ≤ c) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    0 < hmap δ c θ y := by
  obtain ⟨hy0, hy1⟩ := hy
  have h1 : 0 ≤ (1 - y) * (c * y) := mul_nonneg (by linarith) (mul_nonneg hc hy0.le)
  have h2 : 0 < (1 - δ) * y := mul_pos (by linarith) hy0
  unfold hmap
  split_ifs <;> linarith

private theorem hmap_iterate_mem (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) (k : ℕ) : (hmap δ c θ)^[k] y ∈ Ioc (0 : ℝ) 1 := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ⟨hmap_pos hδ1 hc ih, (hmap_mem hδ hδ1.le hc hc1 (Ioc_subset_Icc_self ih)).2⟩

/- Every orbit reaches `(-∞, θ]`: above `θ` it shrinks by the factor `1 - δ`. -/
private theorem exists_iterate_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) (y : ℝ) :
    ∃ k, (hmap δ c θ)^[k] y ≤ θ := by
  by_contra hcon
  push Not at hcon
  have hgeom : ∀ k, (hmap δ c θ)^[k] y = (1 - δ) ^ k * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', hmap_of_lt (hcon k), ih]
      ring
  have ht : Tendsto (fun k : ℕ => (1 - δ) ^ k * y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const y
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hθ)).exists
  have := hcon k
  rw [hgeom k] at this
  linarith

/- With `δ < c ≤ 1` and `x* = 1 - δ / c ≤ θ`, an orbit from `y ∈ (0, 1]` with `y ≤ θ` stays in
`[min y x*, θ]` and tends to `x*` geometrically. -/
private theorem tendsto_of_le_threshold (hδ : 0 < δ) (hc1 : c ≤ 1) (hdc : δ < c)
    (hxθ : 1 - δ / c ≤ θ) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (hyθ : y ≤ θ) :
    Tendsto (fun k => (hmap δ c θ)^[k] y) atTop (𝓝 (1 - δ / c)) := by
  have hc : 0 < c := hδ.trans hdc
  set xs := 1 - δ / c with hxs
  have hxs0 : 0 < xs := by
    rw [hxs, sub_pos, div_lt_one hc]
    exact hdc
  have hxs1 : xs < 1 := by
    have := div_pos hδ hc
    linarith
  set b := min y xs with hb
  have hb0 : 0 < b := lt_min hy.1 hxs0
  have hby : b ≤ y := min_le_left _ _
  have hbx : b ≤ xs := min_le_right _ _
  set q := 1 - c * b with hq
  have hq0 : 0 ≤ q := by nlinarith [hy.2]
  have hq1 : q < 1 := by nlinarith
  have key : ∀ k, (b ≤ (hmap δ c θ)^[k] y ∧ (hmap δ c θ)^[k] y ≤ θ ∧
      (hmap δ c θ)^[k] y ≤ 1) ∧ |(hmap δ c θ)^[k] y - xs| ≤ q ^ k * |y - xs| := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨hby, hyθ, hy.2⟩, ?_⟩
      simp
    | succ k ih =>
      obtain ⟨⟨hbz, hzθ, hz1⟩, hd⟩ := ih
      rw [iterate_succ_apply']
      set z := (hmap δ c θ)^[k] y
      have hid := hmap_sub (δ := δ) hc.ne' hzθ
      rw [← hxs] at hid
      have ht0 : 0 ≤ 1 - c * z := by nlinarith
      have hcz : 0 ≤ c * z := mul_nonneg hc.le (hb0.le.trans hbz)
      have htq : 1 - c * z ≤ q := by nlinarith [mul_le_mul_of_nonneg_left hbz hc.le]
      have hval : hmap δ c θ z = (1 - c * z) * z + c * z * xs := by linarith
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hval]
        nlinarith [mul_nonneg ht0 (sub_nonneg.2 hbz), mul_nonneg hcz (sub_nonneg.2 hbx)]
      · rw [hval]
        nlinarith [mul_nonneg ht0 (sub_nonneg.2 hzθ), mul_nonneg hcz (sub_nonneg.2 hxθ)]
      · rw [hval]
        nlinarith [mul_nonneg ht0 (sub_nonneg.2 hz1), mul_nonneg hcz (sub_nonneg.2 hxs1.le)]
      · rw [hid, abs_mul, abs_of_nonneg ht0, pow_succ]
        calc |z - xs| * (1 - c * z) ≤ (q ^ k * |y - xs|) * q :=
              mul_le_mul hd htq ht0 (by positivity)
          _ = q ^ k * q * |y - xs| := by ring
  refine (tendsto_iff_dist_tendsto_zero).2 (squeeze_zero (g := fun k => q ^ k * |y - xs|)
    (fun k => dist_nonneg)
    (fun k => by rw [Real.dist_eq]; exact (key k).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |y - xs|

/- Below `θ < x*`, an orbit point `y ∈ (0, θ]` moves up, staying below `x*`. -/
private theorem lt_hmap_of_le (hδ : 0 < δ) (hc1 : c ≤ 1) (hδc : δ < c) (hθx : θ < 1 - δ / c)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (hyθ : y ≤ θ) :
    y < hmap δ c θ y ∧ hmap δ c θ y < 1 - δ / c := by
  have hc : 0 < c := hδ.trans hδc
  have hyx : y < 1 - δ / c := hyθ.trans_lt hθx
  have h1 : δ < c * (1 - y) := by
    have := (div_lt_iff₀ hc).1 (show δ / c < 1 - y by linarith)
    linarith
  have hxs1 : 1 - δ / c < 1 := by
    have := div_pos hδ hc
    linarith
  have hcy : c * y < 1 := by nlinarith [hy.1]
  constructor
  · rw [hmap_of_le hyθ]
    nlinarith [hy.1]
  · have hid := hmap_sub (δ := δ) hc.ne' hyθ
    have : (y - (1 - δ / c)) * (1 - c * y) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith

private theorem frequently_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) (y : ℝ) (N : ℕ) :
    ∃ k ≥ N, (hmap δ c θ)^[k] y ≤ θ := by
  obtain ⟨j, hj⟩ := exists_iterate_le (c := c) hδ hδ1 hθ ((hmap δ c θ)^[N] y)
  exact ⟨j + N, by omega, by rwa [iterate_add_apply]⟩

/- With `θ < x*`, an orbit from `(0, 1]` cannot stay in `(0, θ]`: there it gains at least
`y_N (c (1 - θ) - δ) > 0` per step. -/
private theorem frequently_gt (hδ : 0 < δ) (hc1 : c ≤ 1) (hδc : δ < c) (hθx : θ < 1 - δ / c)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (N : ℕ) : ∃ k ≥ N, θ < (hmap δ c θ)^[k] y := by
  have hc : 0 < c := hδ.trans hδc
  have hδ1 : δ < 1 := hδc.trans_le hc1
  by_contra hcon
  push Not at hcon
  have hyN := hmap_iterate_mem (θ := θ) hδ.le hδ1 hc.le hc1 hy N
  have hgap : 0 < c * (1 - θ) - δ := by
    have := (div_lt_iff₀ hc).1 (show δ / c < 1 - θ by linarith)
    linarith
  have hκ : 0 < (hmap δ c θ)^[N] y * (c * (1 - θ) - δ) := mul_pos hyN.1 hgap
  have hlin : ∀ j : ℕ, (hmap δ c θ)^[N] y + j * ((hmap δ c θ)^[N] y * (c * (1 - θ) - δ)) ≤
      (hmap δ c θ)^[N + j] y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : (hmap δ c θ)^[N + j] y ≤ θ := hcon (N + j) (by omega)
      have hz := hmap_iterate_mem (θ := θ) hδ.le hδ1 hc.le hc1 hy (N + j)
      rw [show N + (j + 1) = N + j + 1 by omega, iterate_succ_apply', hmap_of_le hle]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hge : (hmap δ c θ)^[N] y ≤ (hmap δ c θ)^[N + j] y := le_trans (by nlinarith) ih
      have h1 : c * (1 - θ) - δ ≤ c * (1 - (hmap δ c θ)^[N + j] y) - δ := by nlinarith
      have h2 := mul_le_mul hge h1 hgap.le hz.1.le
      push_cast
      nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (θ / ((hmap δ c θ)^[N] y * (c * (1 - θ) - δ)))
  rw [div_lt_iff₀ hκ] at hj
  have h1 := hlin j
  have h2 := hcon (N + j) (by omega)
  nlinarith [hyN.1]

/- With `θ < x*`, an orbit from `(0, 1]` eventually stays in `((1 - δ) θ, x*)`. -/
private theorem eventually_band (hδ : 0 < δ) (hc1 : c ≤ 1) (hδc : δ < c) (hθ : 0 < θ)
    (hθx : θ < 1 - δ / c) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    ∀ᶠ k in atTop, (1 - δ) * θ < (hmap δ c θ)^[k] y ∧ (hmap δ c θ)^[k] y < 1 - δ / c := by
  classical
  have hc : 0 < c := hδ.trans hδc
  have hδ1 : δ < 1 := hδc.trans_le hc1
  have hinv : ∀ z ∈ Ioc (0 : ℝ) 1, (1 - δ) * θ < z ∧ z < 1 - δ / c →
      (1 - δ) * θ < hmap δ c θ z ∧ hmap δ c θ z < 1 - δ / c := by
    rintro z hz ⟨hz1, hz2⟩
    by_cases hzθ : z ≤ θ
    · obtain ⟨h1, h2⟩ := lt_hmap_of_le hδ hc1 hδc hθx hz hzθ
      exact ⟨hz1.trans h1, h2⟩
    · push Not at hzθ
      rw [hmap_of_lt hzθ]
      exact ⟨mul_lt_mul_of_pos_left hzθ (by linarith), by nlinarith [hz.1]⟩
  obtain ⟨k₀, -, hk₀⟩ := frequently_gt hδ hc1 hδc hθx hy 0
  have hex : ∃ j, (hmap δ c θ)^[k₀ + j] y ≤ θ := by
    obtain ⟨k, hk, hkθ⟩ := frequently_le (c := c) hδ hδ1.le hθ y k₀
    exact ⟨k - k₀, by rwa [Nat.add_sub_cancel' hk]⟩
  have hspec : (hmap δ c θ)^[k₀ + Nat.find hex] y ≤ θ := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hspec
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hprev : θ < (hmap δ c θ)^[k₀ + i] y := by
    have := Nat.find_min hex (show i < Nat.find hex by omega)
    push Not at this
    exact this
  have hstart : (1 - δ) * θ < (hmap δ c θ)^[k₀ + Nat.find hex] y ∧
      (hmap δ c θ)^[k₀ + Nat.find hex] y < 1 - δ / c := by
    have e : (hmap δ c θ)^[k₀ + Nat.find hex] y = (1 - δ) * (hmap δ c θ)^[k₀ + i] y := by
      rw [hi, Nat.add_succ, iterate_succ_apply', hmap_of_lt hprev]
    refine ⟨?_, hspec.trans_lt hθx⟩
    rw [e]
    exact mul_lt_mul_of_pos_left hprev (by linarith)
  have hall : ∀ n, (1 - δ) * θ < (hmap δ c θ)^[k₀ + Nat.find hex + n] y ∧
      (hmap δ c θ)^[k₀ + Nat.find hex + n] y < 1 - δ / c := by
    intro n
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rw [← add_assoc, iterate_succ_apply']
      exact hinv _ (hmap_iterate_mem (θ := θ) hδ.le hδ1 hc.le hc1 hy _) ih
  rw [eventually_atTop]
  exact ⟨k₀ + Nat.find hex, fun k hk => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hall n⟩

/- With `θ < x*`, an orbit from `(0, 1]` has no limit: infinitely often it drops by more than
`δ θ` in one step. -/
private theorem not_tendsto (hδ : 0 < δ) (hc1 : c ≤ 1) (hδc : δ < c) (hθ : 0 < θ)
    (hθx : θ < 1 - δ / c) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) (ℓ : ℝ) :
    ¬ Tendsto (fun k => (hmap δ c θ)^[k] y) atTop (𝓝 ℓ) := by
  intro ht
  have hd : Tendsto (fun k => (hmap δ c θ)^[k + 1] y - (hmap δ c θ)^[k] y) atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 ht).sub ht
    rwa [sub_self] at this
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) (δ * θ) (mul_pos hδ hθ)
  obtain ⟨k, hk, hkθ⟩ := frequently_gt hδ hc1 hδc hθx hy N
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, iterate_succ_apply', hmap_of_lt hkθ, abs_lt] at h1
  nlinarith [mul_pos hδ (sub_pos.2 hkθ)]

private theorem hmap_fixed_iff (hδ : 0 < δ) (hc : 0 < c) (hθ : 0 ≤ θ) {y : ℝ} :
    hmap δ c θ y = y ↔ y = 0 ∨ (y ≤ θ ∧ y = 1 - δ / c) := by
  constructor
  · intro h
    by_cases hyθ : y ≤ θ
    · rw [hmap_of_le hyθ] at h
      have : y * (c * (1 - y) - δ) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h0 | h1
      · exact Or.inl h0
      · refine Or.inr ⟨hyθ, ?_⟩
        field_simp
        linarith
    · push Not at hyθ
      rw [hmap_of_lt hyθ] at h
      have : δ * y = 0 := by linarith
      exact Or.inl ((mul_eq_zero.1 this).resolve_left hδ.ne')
  · rintro (h0 | ⟨hyθ, h1⟩)
    · rw [h0, hmap_of_le hθ]
      ring
    · have := hmap_sub (δ := δ) hc.ne' hyθ
      rw [← h1, sub_self, zero_mul] at this
      linarith

/- With `δ < c ≤ 1` and `x* = 1 - δ / c ≤ θ`, every orbit from `(0, 1]` tends to `x*`. -/
private theorem tendsto_endemic (hδ : 0 < δ) (hc1 : c ≤ 1) (hdc : δ < c) (hθ : 0 < θ)
    (hxθ : 1 - δ / c ≤ θ) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun k => (hmap δ c θ)^[k] y) atTop (𝓝 (1 - δ / c)) := by
  have hc : 0 < c := hδ.trans hdc
  have hδ1 : δ < 1 := hdc.trans_le hc1
  obtain ⟨N, hN⟩ := exists_iterate_le (c := c) hδ hδ1.le hθ y
  have hyN := hmap_iterate_mem (θ := θ) hδ.le hδ1 hc.le hc1 hy N
  have := tendsto_of_le_threshold hδ hc1 hdc hxθ hyN hN
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  simpa only [iterate_add_apply] using this

/- Near `x* < θ` the map contracts towards `x*` by the factor `1 - c x* / 2`. -/
private theorem dist_hmap_le (hδ : 0 < δ) (hdc : δ < c) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hc1 : c ≤ 1) (hyθ : y ≤ θ) (hyx : (1 - δ / c) / 2 < y) :
    dist (hmap δ c θ y) (1 - δ / c) ≤ (1 - c * (1 - δ / c) / 2) * dist y (1 - δ / c) := by
  have hc : 0 < c := hδ.trans hdc
  have ht0 : 0 ≤ 1 - c * y := by nlinarith [hy.2]
  have ht : 1 - c * y ≤ 1 - c * (1 - δ / c) / 2 := by nlinarith
  rw [Real.dist_eq, Real.dist_eq, hmap_sub hc.ne' hyθ, abs_mul, abs_of_nonneg ht0]
  nlinarith [abs_nonneg (y - (1 - δ / c))]

/- The closed-loop map of one class of mass `1`, read on the single coordinate. -/
private theorem closedLoopMap_unit {P : ActivationParams Unit} (hm : P.m () = 1) (x : Unit → ℝ) :
    P.closedLoopMap x = fun _ => hmap P.δ (P.β * P.deg ()) (P.threshold ()) (x ()) := by
  have hp : P.prevalence x = x () := by simp [prevalence, hm]
  funext u
  cases u
  simp only [closedLoopMap, hp, hmap]

private theorem iterate_unit {P : ActivationParams Unit} (hm : P.m () = 1) (x : Unit → ℝ) (k : ℕ) :
    P.closedLoopMap^[k] x =
      fun _ => (hmap P.δ (P.β * P.deg ()) (P.threshold ()))^[k] (x ()) := by
  induction k with
  | zero =>
    funext u
    cases u
    rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, closedLoopMap_unit hm, iterate_succ_apply']

private theorem dist_unit (x y : Unit → ℝ) : dist x y = dist (x ()) (y ()) := by
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun u => ?_) (dist_le_pi_dist x y ())
  cases u
  exact le_rfl

private theorem mem_box_unit {x : Unit → ℝ} :
    x ∈ Icc (0 : Unit → ℝ) 1 ↔ x () ∈ Icc (0 : ℝ) 1 :=
  ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun u => by cases u; exact h.1,
    fun u => by cases u; exact h.2⟩⟩

private theorem eq_const_unit {x : Unit → ℝ} {a : ℝ} : x = (fun _ => a) ↔ x () = a :=
  ⟨fun h => by rw [h], fun h => by funext u; cases u; exact h⟩

end Homogeneous

-- The endemic level `x* = 1 - δ / (β d)` of a single class of degree `d = deg ()`.
noncomputable def ActivationParams.endemicLevel (P : ActivationParams Unit) : ℝ :=
  1 - P.δ / (P.β * P.deg ())

/-- **The SIS epidemic under game-theoretic activation with one degree.** Let `P` have a single
class (`ι = Unit`) of degree `d = deg ()` and mass `m () = 1`, with `0 < δ ≤ 1`, `β > 0`, `L > 0`,
`d > 0` and `β d ≤ 1`. Write `g` for the closed-loop dynamics (`closedLoopMap`), `θ = 1 / (L β d)`
for the activation threshold (`threshold`), and `x* = 1 - δ / (β d)` (`endemicLevel`); a state is
read through its single coordinate, so the box `[0, 1]^Unit` is `[0, 1]`.

1. If `δ ≥ β d`, then `0` is the only equilibrium of `g` in the box, it is Lyapunov stable relative
   to the box (`IsLyapunovStableOn`), and every orbit `k ↦ g^[k] x` starting in the box tends to
   `0`.
2. If `δ < β d` and `x* ≤ θ`, then the equilibria of `g` in the box are exactly `0` and `x*`, and
   every orbit starting in `(0, 1]` tends to `x*`. If moreover `x* < θ`, then `x*` is locally
   asymptotically stable relative to the box (`IsLocallyAsymptoticallyStableOn`); if `x* = θ`,
   it is not Lyapunov stable relative to the box.
3. If `δ < β d` and `x* > θ`, then `0` is the only equilibrium of `g` in the box, and every orbit
   `x_k = g^[k] x` starting in `(0, 1]` slides along the threshold: `x_{k+1} < x_k` whenever
   `x_k > θ`, and `x_{k+1} > x_k` whenever `x_k ≤ θ`; `x_k ≤ θ` holds for infinitely many `k`,
   and so does `x_k > θ`; from some `k` on, `(1 - δ) θ < x_k < x*`; and the orbit does not
   converge.

Source: Hota, Sneh and Gupta (2022), SIAM Journal on Control and Optimization 60, S92–S118,
numbering of arXiv:2011.00445v2 (the version read), Proposition 4.6, for `β, δ ∈ (0, 1]`, an integer
degree `d` and `β d ≤ 1`, without a definition of stability. Its case 2 states that `x*` is stable
with domain of attraction `(0, 1]` for every `x* ≤ θ`, which fails at `x* = θ`. In case 3 it states
that `θ` acts as a sliding surface for `x_d(k)`, from the monotonicity on each side of `θ` (Appendix
A.3.1), and the discussion after the proposition says that `x_d(k)` oscillates around the threshold.
The instability of `x*` when `x* = θ`, the band `((1 - δ) θ, x*)` and the absence of a limit are
derived here. -/
theorem homogeneous_closedLoop (P : ActivationParams Unit) (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1)
    (hβ : 0 < P.β)
    (hL : 0 < P.L) (hdeg : 0 < P.deg ()) (hβd : P.β * P.deg () ≤ 1) (hm : P.m () = 1) :
    (P.β * P.deg () ≤ P.δ →
      (∀ x ∈ Icc (0 : Unit → ℝ) 1, P.closedLoopMap x = x ↔ x = 0) ∧
        IsLyapunovStableOn P.closedLoopMap (Icc 0 1) 0 ∧
        ∀ x ∈ Icc (0 : Unit → ℝ) 1, Tendsto (fun k => P.closedLoopMap^[k] x) atTop (𝓝 0)) ∧
    (P.δ < P.β * P.deg () → P.endemicLevel ≤ P.threshold () →
      (∀ x ∈ Icc (0 : Unit → ℝ) 1,
        P.closedLoopMap x = x ↔ x = 0 ∨ x = fun _ => P.endemicLevel) ∧
      (∀ x ∈ Icc (0 : Unit → ℝ) 1, 0 < x () → Tendsto (fun k => P.closedLoopMap^[k] x) atTop
        (𝓝 fun _ => P.endemicLevel)) ∧
      (P.endemicLevel < P.threshold () → IsLocallyAsymptoticallyStableOn
        P.closedLoopMap (Icc 0 1) fun _ => P.endemicLevel) ∧
      (P.endemicLevel = P.threshold () →
        ¬ IsLyapunovStableOn P.closedLoopMap (Icc 0 1) fun _ => P.endemicLevel)) ∧
    (P.δ < P.β * P.deg () → P.threshold () < P.endemicLevel →
      (∀ x ∈ Icc (0 : Unit → ℝ) 1, P.closedLoopMap x = x ↔ x = 0) ∧
      ∀ x ∈ Icc (0 : Unit → ℝ) 1, 0 < x () →
        (∀ k, (P.threshold () < P.closedLoopMap^[k] x () →
            P.closedLoopMap^[k + 1] x () < P.closedLoopMap^[k] x ()) ∧
          (P.closedLoopMap^[k] x () ≤ P.threshold () →
            P.closedLoopMap^[k] x () < P.closedLoopMap^[k + 1] x ())) ∧
        (∀ N, ∃ k ≥ N, P.closedLoopMap^[k] x () ≤ P.threshold ()) ∧
        (∀ N, ∃ k ≥ N, P.threshold () < P.closedLoopMap^[k] x ()) ∧
        (∀ᶠ k in atTop, (1 - P.δ) * P.threshold () < P.closedLoopMap^[k] x () ∧
          P.closedLoopMap^[k] x () < P.endemicLevel) ∧
        ¬ ∃ ℓ, Tendsto (fun k => P.closedLoopMap^[k] x) atTop (𝓝 ℓ)) := by
  unfold ActivationParams.endemicLevel
  have hc : 0 < P.β * P.deg () := mul_pos hβ hdeg
  have hθ : 0 < P.threshold () := one_div_pos.2 (mul_pos (mul_pos hL hβ) hdeg)
  have hpos : Pos P := ⟨hδ, hβ, fun u => by cases u; exact hdeg,
    fun u => by cases u; rw [hm]; exact one_pos⟩
  have hmaps : MapsTo P.closedLoopMap (Icc 0 1) (Icc 0 1) :=
    closedLoop_mapsTo hpos hδ1 (fun u => by cases u; exact hβd) (by simp [hm])
  have hit := iterate_unit hm
  have hg := closedLoopMap_unit hm
  have hfix : ∀ x : Unit → ℝ, P.closedLoopMap x = x ↔
      hmap P.δ (P.β * P.deg ()) (P.threshold ()) (x ()) = x () := fun x => by
    rw [hg]
    exact eq_comm.trans (eq_const_unit.trans eq_comm)
  have hzero : ∀ x : Unit → ℝ, x = 0 ↔ x () = 0 := fun x => eq_const_unit
  refine ⟨fun hDF => ?_, fun hdc hxθ => ?_, fun hdc hθx => ?_⟩
  · exact closedLoop_disease_free P hδ hδ1 hβ (fun u => by cases u; exact hdeg)
      (fun u => by cases u; exact hβd) (fun u => by cases u; rw [hm]; exact one_pos)
      (by simp [hm]) (by simpa [hm] using hDF)
  · have hxs0 : 0 < 1 - P.δ / (P.β * P.deg ()) := by
      rw [sub_pos, div_lt_one hc]
      exact hdc
    have hxs1 : 1 - P.δ / (P.β * P.deg ()) < 1 := by
      have := div_pos hδ hc
      linarith
    refine ⟨fun x hx => ?_, fun x hx hx0 => ?_, fun hlt => ?_, fun heq => ?_⟩
    · rw [hfix, hzero, eq_const_unit, hmap_fixed_iff hδ hc hθ.le]
      constructor
      · rintro (h0 | ⟨-, h1⟩)
        exacts [Or.inl h0, Or.inr h1]
      · rintro (h0 | h1)
        · exact Or.inl h0
        · exact Or.inr ⟨by rw [h1]; exact hxθ, h1⟩
    · simp only [hit]
      refine tendsto_pi_nhds.2 fun u => ?_
      exact tendsto_endemic hδ hβd hdc hθ hxθ ⟨hx0, (mem_box_unit.1 hx).2⟩
    · refine isLocallyAsymptoticallyStableOn_of_dist_le_mul
        (k := 1 - P.β * P.deg () * (1 - P.δ / (P.β * P.deg ())) / 2)
        (η := min (P.threshold () - (1 - P.δ / (P.β * P.deg ())))
          ((1 - P.δ / (P.β * P.deg ())) / 2)) ?_ ?_ ?_ hmaps fun y hy hyd => ?_
      · have : P.β * P.deg () * (1 - P.δ / (P.β * P.deg ())) ≤ 1 := by nlinarith
        linarith
      · have := mul_pos hc hxs0
        linarith
      · exact lt_min (by linarith) (by linarith)
      · have hyd' : dist (y ()) (1 - P.δ / (P.β * P.deg ())) <
            min (P.threshold () - (1 - P.δ / (P.β * P.deg ())))
              ((1 - P.δ / (P.β * P.deg ())) / 2) := by
          rw [dist_unit] at hyd
          exact hyd
        rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hyd'
        rw [dist_unit, dist_unit, hg]
        exact dist_hmap_le hδ hdc (mem_box_unit.1 hy) hβd (by linarith) (by linarith)
    · have hθ1 : P.threshold () < 1 := heq ▸ hxs1
      have hε : 0 < P.δ * P.threshold () / 2 := half_pos (mul_pos hδ hθ)
      refine not_isLyapunovStableOn_of_escape hε fun η hη => ?_
      obtain ⟨t, ht⟩ : ∃ t, t = min (η / 2) (min (1 - P.threshold ())
          (P.δ * P.threshold () / 2)) := ⟨_, rfl⟩
      have ht0 : 0 < t := ht ▸ lt_min (half_pos hη) (lt_min (by linarith) hε)
      have ht1 : t ≤ η / 2 := ht ▸ min_le_left _ _
      have ht2 : t ≤ 1 - P.threshold () := ht ▸ (min_le_right _ _).trans (min_le_left _ _)
      have ht3 : t ≤ P.δ * P.threshold () / 2 :=
        ht ▸ (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨fun _ => P.threshold () + t, mem_box_unit.2 ⟨by linarith, by linarith⟩, ?_, 1, ?_⟩
      · rw [dist_unit]
        rw [heq, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
        linarith
      · rw [dist_unit, iterate_one, hg]
        change _ ≤ dist (hmap P.δ (P.β * P.deg ()) (P.threshold ()) (P.threshold () + t))
          (1 - P.δ / (P.β * P.deg ()))
        rw [hmap_of_lt (by linarith), heq, Real.dist_eq]
        exact le_abs.2 (Or.inr (by nlinarith [mul_nonneg hδ.le ht0.le]))
  · have hδ1' : P.δ < 1 := hdc.trans_le hβd
    refine ⟨fun x hx => ?_, fun x hx hx0 => ?_⟩
    · rw [hfix, hzero, hmap_fixed_iff hδ hc hθ.le]
      constructor
      · rintro (h0 | ⟨hyθ, h1⟩)
        · exact h0
        · exact absurd (h1 ▸ hyθ) (not_le.2 hθx)
      · exact Or.inl
    · have hy : x () ∈ Ioc (0 : ℝ) 1 := ⟨hx0, (mem_box_unit.1 hx).2⟩
      simp only [hit]
      refine ⟨fun k => ⟨fun hk => ?_, fun hk => ?_⟩, fun N => frequently_le hδ hδ1 hθ _ N,
        fun N => frequently_gt hδ hβd hdc hθx hy N, eventually_band hδ hβd hdc hθ hθx hy, ?_⟩
      · rw [iterate_succ_apply', hmap_of_lt hk]
        have := (hmap_iterate_mem (θ := P.threshold ()) hδ.le hδ1' hc.le hβd hy k).1
        nlinarith
      · rw [iterate_succ_apply']
        exact (lt_hmap_of_le hδ hβd hdc hθx
          (hmap_iterate_mem hδ.le hδ1' hc.le hβd hy k) hk).1
      · rintro ⟨ℓ, hℓ⟩
        exact not_tendsto hδ hβd hdc hθ hθx hy (ℓ ()) (tendsto_pi_nhds.1 hℓ ())

end Domains.Biology.Epidemiology.GameTheoreticActivationSIS
