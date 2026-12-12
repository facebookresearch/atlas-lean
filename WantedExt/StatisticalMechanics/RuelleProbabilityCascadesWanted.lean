/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ruelle probability cascades (statement)

A Ruelle probability cascade of depth `r` assigns random weights `(v_α)_{α ∈ ℕ^r}` to the leaves
of the infinite tree of depth `r`. Each non-leaf vertex carries an independent Poisson point
process on `(0, ∞)` with intensity `ζ_p x^{-1-ζ_p} dx`, its points enumerated in decreasing
order; a leaf's weight is the product of the points along its path, normalized to sum `1`.

* `IsCascadeParameters r ζ q`: the parameters `0 = ζ_0 < ⋯ < ζ_r < ζ_{r+1} = 1` and
  `0 = q_0 ≤ ⋯ ≤ q_r ≤ q_{r+1} = 1`.
* `cascadeIntensity z`: the measure `z x^{-1-z} dx` on `(0, ∞)`.
* `pointMeasure`, `IsDecreasingPoissonPoints`: a Poisson point process on `(0, ∞)` given by a
  decreasing enumeration of its points.
* `IsRuelleCascade`: the tree of independent Poisson point processes.
* `pathWeight`, `cascadeWeight`: the path products `w_α` and the cascade weights `v_α`.
* `meet`, `overlap`: the depth `α ∧ β` of the deepest common ancestor of two leaves, and the
  overlap `q_{α ∧ β}`.

Indices are `0`-based: the children of a vertex are numbered `0, 1, …` in the decreasing order
of its points, and a vertex of depth `k` is a list of `k` natural numbers.
-/

@[expose] public section

namespace WantedExt.StatisticalMechanics.RuelleProbabilityCascadesWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Cascade parameters.** For a depth `r`, the parameters `ζ` and `q` (read on `0, …, r + 1`)
satisfy `0 = ζ_0 < ζ_1 < ⋯ < ζ_r < ζ_{r+1} = 1` and `0 = q_0 ≤ q_1 ≤ ⋯ ≤ q_r ≤ q_{r+1} = 1`.

Source: D. Ruelle, "A mathematical reformulation of Derrida's REM and GREM", Comm. Math. Phys.
108 (1987), §2, and D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer (2013), §2.3,
as the page states them; these locators are not checked here. In D. Panchenko, "The
Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149 (2012), numbering as in
arXiv:1211.1094v1, (9) is the same `ζ` indexed one lower; (10) uses the same `q` indices, with
`q_r = 1` and strict inequalities, while the page's `q_{r+1} = 1` is unused. -/
def IsCascadeParameters (r : ℕ) (ζ q : ℕ → ℝ) : Prop :=
  ζ 0 = 0 ∧ ζ (r + 1) = 1 ∧ (∀ p ≤ r, ζ p < ζ (p + 1)) ∧
    q 0 = 0 ∧ q (r + 1) = 1 ∧ ∀ p ≤ r, q p ≤ q (p + 1)

/-- **Cascade intensity.** For `z`, the measure on `ℝ` with density `z x^{-1-z}` on `(0, ∞)`
with respect to Lebesgue measure, and zero on `(-∞, 0]`.

Source: D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149
(2012), (25), numbering as in arXiv:1211.1094v1. -/
noncomputable def cascadeIntensity (z : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (z * x ^ (-1 - z))

/-- **Counting measure of a sequence of points.** The measure `∑_n δ_{x_n}` on `ℝ`.

Source: introduced here, for the point set `{u_n : n ∈ ℕ}` of a Poisson point process. -/
noncomputable def pointMeasure (x : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun n => Measure.dirac (x n)

/-- **A Poisson point process on `(0, ∞)`, enumerated in decreasing order.** Random reals
`u 0, u 1, …` on a probability space `(Ω, P)` are the points of a Poisson point process on
`(0, ∞)` with intensity measure `μ`, enumerated in decreasing order `u 0 > u 1 > ⋯ > 0`, when
each `u n` is measurable, almost surely the sequence is positive and strictly decreasing, and the
counting measure `∑_n δ_{u_n}` gives every measurable set `A ⊆ (0, ∞)` with `μ(A) < ∞` a Poisson
number of points of mean `μ(A)`, independent for pairwise disjoint such sets.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge
University Press (2017), Definition 3.1, for an intensity measure `μ` on `(0, ∞)`; the
decreasing enumeration is that of D. Panchenko, "The Sherrington–Kirkpatrick model: an overview",
J. Stat. Phys. 149 (2012), (26), numbering as in arXiv:1211.1094v1. -/
def IsDecreasingPoissonPoints {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure ℝ)
    (u : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (u n)) ∧
  (∀ᵐ ω ∂P, ∀ n, 0 < u n ω ∧ u (n + 1) ω < u n ω) ∧
  (∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 → μ A < ⊤ →
    HasLaw (fun ω => pointMeasure (fun n => u n ω) A)
      ((poissonMeasure (μ A).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) P) ∧
  (∀ (m : ℕ) (A : Fin m → Set ℝ),
    (∀ j, MeasurableSet (A j) ∧ A j ⊆ Set.Ioi 0 ∧ μ (A j) < ⊤) →
    Pairwise (fun j k => Disjoint (A j) (A k)) →
    iIndepFun (fun j ω => pointMeasure (fun n => u n ω) (A j)) P)

/-- **Tree of Poisson point processes of a Ruelle probability cascade.** For a depth `r` and
parameters `ζ`, random reals `u v n` on a probability space `(Ω, P)`, for every vertex `v` of
depth `|v| < r` (a list of `|v|` natural numbers) and `n : ℕ`: for each such `v`, the sequence
`u v` enumerates in decreasing order a Poisson point process on `(0, ∞)` with intensity
`ζ_{|v|+1} x^{-1-ζ_{|v|+1}} dx`, and these processes are independent. The child `v ++ [n]` of `v`
is the point `u v n`.

Source: D. Ruelle, "A mathematical reformulation of Derrida's REM and GREM", Comm. Math. Phys.
108 (1987), §2, and D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer (2013), §2.3,
as the page states them; these locators are not checked here. The construction is (23)–(26) of
D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149 (2012),
numbering as in arXiv:1211.1094v1, with the parameters indexed one lower. -/
def IsRuelleCascade (r : ℕ) (ζ : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : List ℕ → ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ v : List ℕ, v.length < r →
    IsDecreasingPoissonPoints P (cascadeIntensity (ζ (v.length + 1))) (u v)) ∧
  iIndepFun (fun (v : {v : List ℕ // v.length < r}) ω (n : ℕ) => u v.1 n ω) P

/-- **Path product of a leaf.** For a leaf `α = (α_0, …, α_{r-1})` of the tree of depth `r`, the
product `w_α = ∏_{p < r} u_{(α_0, …, α_{p-1}), α_p}` of the points along its path.

Source: D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149
(2012), (27), numbering as in arXiv:1211.1094v1. -/
noncomputable def pathWeight {Ω : Type*} (r : ℕ) (u : List ℕ → ℕ → Ω → ℝ) (α : Fin r → ℕ)
    (ω : Ω) : ℝ :=
  ∏ p : Fin r, u ((List.ofFn α).take p) (α p) ω

/-- **Ruelle probability cascade weights.** For a leaf `α`, the weight
`v_α = w_α / ∑_{β ∈ ℕ^r} w_β`. Lean conventions: the sum is `0` when the family is not
summable, and division by `0` gives `0`.

Source: D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149
(2012), (28), numbering as in arXiv:1211.1094v1. -/
noncomputable def cascadeWeight {Ω : Type*} (r : ℕ) (u : List ℕ → ℕ → Ω → ℝ) (α : Fin r → ℕ)
    (ω : Ω) : ℝ :=
  pathWeight r u α ω / ∑' β, pathWeight r u β ω

/-- **Depth of the deepest common ancestor.** For two leaves `α` and `β` of depth `r`, the
largest `p ≤ r` with `(α_0, …, α_{p-1}) = (β_0, …, β_{p-1})`: the number of leading coordinates
on which they agree.

Source: D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149
(2012), (31), numbering as in arXiv:1211.1094v1. -/
def meet {r : ℕ} (α β : Fin r → ℕ) : ℕ :=
  (((List.ofFn α).zip (List.ofFn β)).takeWhile fun x => decide (x.1 = x.2)).length

/-- **Overlap of two leaves.** For parameters `q`, the overlap `q_{α ∧ β}` of two leaves.

Source: D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149
(2012), (29)–(31), numbering as in arXiv:1211.1094v1. -/
def overlap {r : ℕ} (q : ℕ → ℝ) (α β : Fin r → ℕ) : ℝ :=
  q (meet α β)

/-- **Existence of the tree of Poisson point processes of a Ruelle probability cascade.** Let
$r \ge 1$ and $\zeta_1, \dots, \zeta_r > 0$. On some probability space there are independent
Poisson point processes $\Pi_u$ on $(0, \infty)$, one for each non-leaf vertex
$u \in \mathbb{N}^{p-1}$ ($1 \le p \le r$) of the tree of depth $r$, with intensity measure
$\zeta_p x^{-1-\zeta_p}\,dx$, whose points are enumerated in decreasing order
$u_1 > u_2 > \dots > 0$ (`IsRuelleCascade`).

Each intensity measure is σ-finite, with infinite mass near $0$ and mass $\varepsilon^{-\zeta_p}$
on $[\varepsilon, \infty)$, so each process has infinitely many points, finitely many above every
$\varepsilon > 0$, and its points can be listed in decreasing order. Indices are `0`-based in
Lean, as in `IsRuelleCascade`.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge
University Press (2017), Theorem 3.6 (existence) and Corollary 3.7 (a Poisson process
$\sum_{n \le \kappa} \delta_{X_n}$ given by random points), with Theorem B.2 for the infinite
product of probability spaces carrying the independent processes; the generation of each process
and the decreasing enumeration are described after (25) and in (26) of D. Panchenko, "The
Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149 (2012), numbering as in
arXiv:1211.1094v1. -/
public theorem_wanted exists_isRuelleCascade (r : ℕ) (ζ : ℕ → ℝ) (hr : 1 ≤ r)
    (hζ : ∀ p, 1 ≤ p → p ≤ r → 0 < ζ p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (u : List ℕ → ℕ → Ω → ℝ),
      IsRuelleCascade r ζ P u

/-- **Ruelle probability cascades.** A Ruelle probability cascade of depth $r$ assigns random
hierarchical probability weights $(v_\alpha)_{\alpha \in \mathbb{N}^r}$ to the leaves of an
infinite $r$-level tree using independent Poisson–Dirichlet point processes, forming the
canonical ultrametric reference system.

Let $r \ge 1$, and let $0 = \zeta_0 < \zeta_1 < \dots < \zeta_r < \zeta_{r+1} = 1$ and
$0 = q_0 \le q_1 \le \dots \le q_r \le q_{r+1} = 1$ (`IsCascadeParameters`). For each non-leaf
vertex $u \in \mathbb{N}^{p-1}$, $1 \le p \le r$, let $\Pi_u = \{u_n\}$ be an independent
Poisson point process on $(0, \infty)$ with intensity measure $\zeta_p x^{-1-\zeta_p}\,dx$,
enumerated in decreasing order $u_1 > u_2 > \dots > 0$ (`IsRuelleCascade`). For a leaf
$\alpha \in \mathbb{N}^r$ put
$w_\alpha = \prod_{p=1}^r u_{(\alpha_1, \dots, \alpha_{p-1}), \alpha_p}$ (`pathWeight`) and
$v_\alpha = w_\alpha / \sum_\beta w_\beta$ (`cascadeWeight`), and for two leaves let
$\alpha \wedge \beta$ be the depth of their deepest common ancestor (`meet`).

1. Because $0 < \zeta_1 < \dots < \zeta_r < 1$, the denominator $\sum_\beta w_\beta$ is almost
   surely finite and strictly positive, so $(v_\alpha)$ is a random probability distribution on
   $\mathbb{N}^r$: almost surely the $w_\beta$ are summable with positive sum, and the
   $v_\alpha$ are positive with sum $1$.
2. Drawing independent replicas $\alpha^1, \alpha^2, \dots$ from $(v_\alpha)$ produces the
   ultrametric overlap array $Q_{\ell, \ell'} = q_{\alpha^\ell \wedge \alpha^{\ell'}}$ (`overlap`):
   its diagonal entries are $Q_{\ell,\ell} = q_r$; its marginal distribution is
   $\mathbb{P}(\alpha^1 \wedge \alpha^2 < p) = \zeta_p$ for $1 \le p \le r$, where $\mathbb{P}$
   averages over the cascade the probability $\sum_{\alpha, \beta} v_\alpha v_\beta
   \mathbf{1}\{\alpha \wedge \beta < p\}$ that two independent replicas meet above depth $p$; and
   $Q_{1,2} \ge \min(Q_{1,3}, Q_{2,3})$ deterministically, for every three leaves.

Indices are `0`-based in Lean: the children of a vertex are numbered from `0`, and a leaf is a
function `Fin r → ℕ`. That such a tree of processes exists is `exists_isRuelleCascade`.

Source: D. Ruelle, "A mathematical reformulation of Derrida's REM and GREM", Communications in
Mathematical Physics 108 (1987), 225–239, §2; D. Panchenko, *The Sherrington–Kirkpatrick Model*,
Springer Monographs in Mathematics, Springer (2013), Chapter 2, §2.3. These locators are the
page's own: neither text could be read, so they are not checked here. Checked against
D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", J. Stat. Phys. 149 (2012),
numbering as in arXiv:1211.1094v1, with the parameters $\zeta$ indexed one lower: (23)–(28) for
the construction and the finiteness of the denominator, (29)–(32) for the overlaps and their
ultrametricity, and the paragraph after (32) with (8) and (19) for the distribution of the
overlap of two replicas. -/
public theorem_wanted ruelleProbabilityCascade :
    (∀ (r : ℕ) (ζ q : ℕ → ℝ), 1 ≤ r → IsCascadeParameters r ζ q →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : List ℕ → ℕ → Ω → ℝ),
        IsRuelleCascade r ζ P u →
          (∀ᵐ ω ∂P, Summable (fun β => pathWeight r u β ω) ∧
            0 < ∑' β, pathWeight r u β ω ∧ (∀ α, 0 < cascadeWeight r u α ω) ∧
            HasSum (fun α => cascadeWeight r u α ω) 1) ∧
          ∀ p : ℕ, 1 ≤ p → p ≤ r →
            (∫ ω, ∑' αβ : (Fin r → ℕ) × (Fin r → ℕ),
              cascadeWeight r u αβ.1 ω * cascadeWeight r u αβ.2 ω *
                (if meet αβ.1 αβ.2 < p then 1 else 0) ∂P) = ζ p) ∧
    (∀ (r : ℕ) (ζ q : ℕ → ℝ), IsCascadeParameters r ζ q →
      (∀ α : Fin r → ℕ, overlap q α α = q r) ∧
      ∀ α β γ : Fin r → ℕ, min (overlap q α γ) (overlap q β γ) ≤ overlap q α β)

end WantedExt.StatisticalMechanics.RuelleProbabilityCascadesWanted
