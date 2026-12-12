/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rudin H∞ functions with failing limits on rotated arcs (AMR-022-5076)

Along every rotation of a non-tangential arc at `1`, some bounded analytic
function has no limit at the rotated endpoint, for every rotation angle.

NOTE: the sourced problem is ill-formulated as stated. By Fatou's
angular-limit theorem, every bounded analytic function has non-tangential
limits almost everywhere, so for every non-tangential arc `γ` and every
bounded analytic `g`, the limit along some rotated arc exists (see
`fatouObstruction`). Hayman's update to Problem 5.76 notes the same
obstruction. Registered with `resolved_false` status.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Topology

namespace MathlibExt.Analysis.RudinHInfinityArcLimitsWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-5076`), CC BY 4.0. -/

/-- A non-tangential arc at `1`: the injective continuous image of `[0, 1]`
with endpoint `1`, otherwise in the disc, and contained in some Stolz
angle. -/
def IsNonTangentialArc (γ : Set ℂ) : Prop :=
  (1 : ℂ) ∈ γ ∧ (∃ z ∈ γ, z ≠ 1) ∧ γ \ {1} ⊆ Metric.ball 0 1 ∧
  IsCompact γ ∧ IsConnected γ ∧
  (∃ param : ContinuousMap (Set.Icc (0 : ℝ) 1) ℂ, Function.Injective ⇑param ∧
    Set.range ⇑param = γ ∧
    param ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1) ∧
  ∃ K : ℝ, 0 < K ∧
    ∀ z ∈ γ, ‖1 - z‖ ≤ K * (1 - ‖z‖)

/-- `g` is bounded and analytic on the unit disc. -/
def IsBoundedAnalytic (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 1) ∧
  ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M

/-- Rotation of a set by angle `θ`. -/
noncomputable def rotateSet (γ : Set ℂ) (θ : ℝ) : Set ℂ :=
  (fun w => Complex.exp (θ * Complex.I) * w) '' γ

/--
**Bounded analytic functions without limits along all rotated non-tangential arcs.**
For every non-tangential arc $\gamma$ at $1$ there is a bounded analytic function $g$ on the unit
disc whose limit along $e^{i\theta}\gamma$ at $e^{i\theta}$ fails to exist for every real $\theta$:
the answer "yes" to Problem 5.76 for every non-tangential arc.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 112. Problem 5.76: "Let $\gamma$ be a
non-tangential arc that lies in $\mathbb{D}$ except for one endpoint at $z = 1$, and define
$\gamma_\theta = e^{i\theta}\gamma$, $\theta \in [0, 2\pi)$. Does there exist a function
$g \in H^\infty$ such that $\lim_{z \to e^{i\theta},\, z \in \gamma_\theta} g(z)$ exists for no
value of $\theta$? (See Rudin [684].) If $\gamma$ is tangential, the answer is 'yes', see
Collingwood and Lohwater [172, p. 43]. (W. Rudin; communicated by K. F. Barth)" Update 5.76: "No
progress on this problem has been reported to us. We note that this problem is not clearly
formulated, as the general form of Fatou's theorem says that the angular limit exists for almost all
point on $\mathbb{T}$, see Collingwood and Lohwater [172, p. 21]."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112.
-/
def conjecture : Prop :=
  ∀ γ : Set ℂ, IsNonTangentialArc γ →
    ∃ g : ℂ → ℂ, IsBoundedAnalytic g ∧ ∀ θ : ℝ,
      ¬ ∃ l : ℂ, Filter.Tendsto g
        (𝓝[rotateSet γ θ \ {Complex.exp (θ * Complex.I)}]
          (Complex.exp (θ * Complex.I))) (𝓝 l)

/-- The negation of `conjecture` (unregistered companion). -/
def disprovedConjecture : Prop := ¬conjecture

/-- **Fatou obstruction for rotated non-tangential arcs.**
For every non-tangential arc $\gamma$ at $1$ and every bounded analytic function $g$ on the unit
disc, the limit of $g$ along some rotation $e^{i\theta}\gamma$ of $\gamma$, at its endpoint
$e^{i\theta}$, exists. -/
def fatouObstruction : Prop :=
  ∀ γ : Set ℂ, IsNonTangentialArc γ →
    ∀ g : ℂ → ℂ, IsBoundedAnalytic g →
      ∃ θ : ℝ, ∃ l : ℂ, Filter.Tendsto g
        (𝓝[rotateSet γ θ \ {Complex.exp (θ * Complex.I)}]
          (Complex.exp (θ * Complex.I))) (𝓝 l)

/--
**Negation of the 'yes' answer to Hayman–Lingham Problem 5.76, as a statement.**
This is the statement that there is a non-tangential arc $\gamma$ at $1$ (an injective continuous
image of $[0,1]$ starting at $1$, otherwise in the open unit disc, inside a Stolz angle
$|1 - z| \le K(1 - |z|)$ with $K > 0$) such that for every bounded analytic function $g$ on the unit
disc there is a real angle $\theta$ for which the limit of $g(w)$ as $w \to e^{i\theta}$ with
$w \in e^{i\theta}\gamma \setminus \{e^{i\theta}\}$ exists in $\mathbb{C}$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 112. Problem 5.76: "Let $\gamma$ be a
non-tangential arc that lies in $\mathbb{D}$ except for one endpoint at $z = 1$, and define
$\gamma_\theta = e^{i\theta}\gamma$, $\theta \in [0, 2\pi)$. Does there exist a function
$g \in H^\infty$ such that $\lim_{z \to e^{i\theta},\, z \in \gamma_\theta} g(z)$ exists for no
value of $\theta$? (See Rudin [684].) If $\gamma$ is tangential, the answer is 'yes', see
Collingwood and Lohwater [172, p. 43]. (W. Rudin; communicated by K. F. Barth)" Update 5.76: "No
progress on this problem has been reported to us. We note that this problem is not clearly
formulated, as the general form of Fatou's theorem says that the angular limit exists for almost all
point on $\mathbb{T}$, see Collingwood and Lohwater [172, p. 21]."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112; the statement above is
derived from the remark in Update 5.76. E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster
Sets*, Cambridge Univ. Press (1966), p. 21, as cited there.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

/--
**Bounded analytic functions have limits along some rotated arc.**
For every non-tangential arc $\gamma$ at $1$ (an injective continuous image of $[0,1]$ starting at
$1$, otherwise in the open unit disc, inside a Stolz angle $|1 - z| \le K(1 - |z|)$ with $K > 0$)
and every bounded analytic function $g$ on the unit disc, there is a real angle $\theta$ such that
the limit of $g(w)$ as $w \to e^{i\theta}$ with $w \in e^{i\theta}\gamma \setminus \{e^{i\theta}\}$
exists in $\mathbb{C}$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 112. Problem 5.76: "Let $\gamma$ be a
non-tangential arc that lies in $\mathbb{D}$ except for one endpoint at $z = 1$, and define
$\gamma_\theta = e^{i\theta}\gamma$, $\theta \in [0, 2\pi)$. Does there exist a function
$g \in H^\infty$ such that $\lim_{z \to e^{i\theta},\, z \in \gamma_\theta} g(z)$ exists for no
value of $\theta$? (See Rudin [684].) If $\gamma$ is tangential, the answer is 'yes', see
Collingwood and Lohwater [172, p. 43]. (W. Rudin; communicated by K. F. Barth)" Update 5.76: "No
progress on this problem has been reported to us. We note that this problem is not clearly
formulated, as the general form of Fatou's theorem says that the angular limit exists for almost all
point on $\mathbb{T}$, see Collingwood and Lohwater [172, p. 21]."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112; the statement above is
derived from the remark in Update 5.76. E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster
Sets*, Cambridge Univ. Press (1966), p. 21, as cited there.
-/
public theorem_wanted fatouObstruction_holds : fatouObstruction

end MathlibExt.Analysis.RudinHInfinityArcLimitsWanted
