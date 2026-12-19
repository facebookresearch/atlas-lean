/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag

/-! # Utility maximization with random endowments -/

@[expose] public section

namespace WantedExt.Economics.UtilityMaximizationWithRandomEndowmentsWanted

open MeasureTheory Filter
open scoped BigOperators Topology NNReal ENNReal

abbrev Process (Ω : Type*) := ℝ≥0 → Ω → ℝ

abbrev Strategy (Ω : Type*) (d : ℕ) := ℝ≥0 → Ω → (Fin d → ℝ)

def Indistinguishable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0)
    (X Z : Process Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Z t ω

def IsLocalMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (X : Process Ω) : Prop :=
  Adapted F (fun t => X (min t T)) ∧
  (∀ᵐ ω ∂P, IsCadlag (fun t => X (min t T) ω)) ∧
  ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ ω, Monotone (fun n => τ n ω)) ∧
    (∀ᵐ ω ∂P, ∃ n, ∀ k ≥ n, (T : WithTop ℝ≥0) ≤ τ k ω) ∧
    ∀ n, Martingale (stoppedProcess (fun t => X (min t T)) (τ n)) F P ∧
      ∀ t, Integrable (stoppedProcess (fun t => X (min t T)) (τ n) t) P

def IsSemimartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (X : Process Ω) : Prop :=
  Adapted F (fun t => X (min t T)) ∧
  (∀ᵐ ω ∂P, IsCadlag (fun t => X (min t T) ω)) ∧
  ∃ M A : Process Ω, IsLocalMartingale P F T M ∧
    Adapted F (fun t => A (min t T)) ∧
    (∀ᵐ ω ∂P, BoundedVariationOn (fun t => A t ω) (Set.Iic T)) ∧
    Indistinguishable P T X (fun t ω => M t ω + A t ω)

structure Elementary (Ω : Type*) (d : ℕ) where
  size : ℕ
  left : Fin size → ℝ≥0
  right : Fin size → ℝ≥0
  coefficient : Fin size → Ω → (Fin d → ℝ)

noncomputable def Elementary.process {Ω : Type*} {d : ℕ} (e : Elementary Ω d) :
    Strategy Ω d :=
  fun t ω => ∑ j, if e.left j < t ∧ t ≤ e.right j then e.coefficient j ω else 0

noncomputable def Elementary.integral {Ω : Type*} {d : ℕ} (e : Elementary Ω d)
    (S : Strategy Ω d) : Process Ω :=
  fun t ω => ∑ j, ∑ i, e.coefficient j ω i *
    (S (min t (e.right j)) ω i - S (min t (e.left j)) ω i)

def Elementary.IsValid {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (e : Elementary Ω d) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) : Prop :=
  (∀ j, e.left j ≤ e.right j ∧ e.right j ≤ T) ∧
  (∀ j, StronglyMeasurable[F (e.left j)] (e.coefficient j)) ∧
  ∃ C : ℝ, ∀ j ω, ‖e.coefficient j ω‖ ≤ C

def UcpConverges {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0)
    (X : ℕ → Process Ω) (Z : Process Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => P {ω | ∃ t ≤ T, ε < |X n t ω - Z t ω|}) atTop (𝓝 0)

def EmeryConverges {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (X : ℕ → Process Ω) (Z : Process Ω) : Prop :=
  UcpConverges P T X Z ∧
  ∀ e : ℕ → Elementary Ω 1,
    (∀ n, (e n).IsValid F T) →
    (∀ n t ω, ‖(e n).process t ω‖ ≤ 1) →
    UcpConverges P T
      (fun n => (e n).integral (fun t ω _ => X n t ω - Z t ω)) 0

def IsBoundedPredictable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (H : Strategy Ω d) : Prop :=
  IsStronglyPredictable F H ∧ ∃ C : ℝ, ∀ t ≤ T, ∀ ω, ‖H t ω‖ ≤ C

def IsCanonicalBoundedIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (S : Strategy Ω d)
    (I : Strategy Ω d → Process Ω) : Prop :=
  (∀ H, IsBoundedPredictable F T H →
    IsSemimartingale P F T (I H) ∧ (∀ᵐ ω ∂P, I H 0 ω = 0)) ∧
  (∀ e : Elementary Ω d, e.IsValid F T →
    Indistinguishable P T (I e.process) (e.integral S)) ∧
  (∀ H K, IsBoundedPredictable F T H → IsBoundedPredictable F T K →
    Indistinguishable P T (I (H + K)) (I H + I K)) ∧
  (∀ H K, IsBoundedPredictable F T H → IsBoundedPredictable F T K →
    (∀ᵐ ω ∂P, ∀ t, 0 < t → t ≤ T → H t ω = K t ω) →
    Indistinguishable P T (I H) (I K)) ∧
  (∀ c : ℝ, ∀ H, IsBoundedPredictable F T H →
    Indistinguishable P T (I (c • H)) (c • I H)) ∧
  ∀ H : ℕ → Strategy Ω d, ∀ K : Strategy Ω d,
    (∀ n, IsStronglyPredictable F (H n)) → IsStronglyPredictable F K →
    (∃ C : ℝ, (∀ n t, t ≤ T → ∀ ω, ‖H n t ω‖ ≤ C) ∧
      ∀ t ≤ T, ∀ ω, ‖K t ω‖ ≤ C) →
    (∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun n => H n t ω) atTop (𝓝 (K t ω))) →
    EmeryConverges P F T (fun n => I (H n)) (I K)

noncomputable def truncate {Ω : Type*} {d : ℕ} (H : Strategy Ω d) (n : ℕ) :
    Strategy Ω d :=
  fun t ω => if ‖H t ω‖ ≤ (n : ℝ) then H t ω else 0

def IsStochasticIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (I : Strategy Ω d → Process Ω) (H : Strategy Ω d) (J : Process Ω) : Prop :=
  IsStronglyPredictable F H ∧ IsSemimartingale P F T J ∧
    (∀ᵐ ω ∂P, J 0 ω = 0) ∧
    EmeryConverges P F T (fun n => I (truncate H n)) J

def IsWealth {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (I : Strategy Ω d → Process Ω)
    (x : ℝ) (X : Process Ω) : Prop :=
  ∃ H J, IsStochasticIntegral P F T I H J ∧
    Indistinguishable P T X (fun t ω => x + J t ω)

def nonnegativeWealth {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (I : Strategy Ω d → Process Ω) (x : ℝ) : Set (Process Ω) :=
  {X | IsWealth P F T I x X ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ X t ω)}

def IsMaximal {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (I : Strategy Ω d → Process Ω)
    (x : ℝ) (X : Process Ω) : Prop :=
  X ∈ nonnegativeWealth P F T I x ∧
    ∀ Z ∈ nonnegativeWealth P F T I x, (∀ᵐ ω ∂P, X T ω ≤ Z T ω) →
      X T =ᵐ[P] Z T

def IsAcceptable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (I : Strategy Ω d → Process Ω)
    (X : Process Ω) : Prop :=
  ∃ a b : ℝ, ∃ Z W : Process Ω, Z ∈ nonnegativeWealth P F T I a ∧
    IsMaximal P F T I b W ∧ Indistinguishable P T X (Z - W)

def pairing {N : ℕ} (q r : Fin N → ℝ) : ℝ := ∑ i, q i * r i

def endowedWealth {Ω : Type*} [mΩ : MeasurableSpace Ω] {d N : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (I : Strategy Ω d → Process Ω) (f : Fin N → Ω → ℝ)
    (x : ℝ) (q : Fin N → ℝ) : Set (Process Ω) :=
  {X | IsAcceptable P F T I X ∧ (∀ᵐ ω ∂P, X 0 ω = x) ∧
    ∀ᵐ ω ∂P, 0 ≤ X T ω + pairing q (fun i => f i ω)}

def feasibleInterior {Ω : Type*} [mΩ : MeasurableSpace Ω] {d N : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (I : Strategy Ω d → Process Ω) (f : Fin N → Ω → ℝ) :
    Set (ℝ × (Fin N → ℝ)) :=
  interior {z | (endowedWealth P F T I f z.1 z.2).Nonempty}

noncomputable def extendedUtility (U : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 < x then (U x : EReal)
  else if x = 0 then ⨅ z : {z : ℝ // 0 < z}, (U z : EReal) else ⊥

noncomputable def expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : Ω → EReal) : EReal :=
  if (∫⁻ ω, (-g ω).toENNReal ∂P) = ∞ then ⊥
  else (∫⁻ ω, (g ω).toENNReal ∂P).toEReal -
    (∫⁻ ω, (-g ω).toENNReal ∂P).toEReal

structure DefinitionData (Ω : Type*) (N : ℕ) where
  wealth : ℝ → Set (Process Ω)
  maximal : ℝ → Process Ω → Prop
  acceptable : Process Ω → Prop
  endowed : ℝ → (Fin N → ℝ) → Set (Process Ω)
  K : Set (ℝ × (Fin N → ℝ))
  V : ℝ → EReal
  u : ℝ → (Fin N → ℝ) → EReal
  L : Set (ℝ × (Fin N → ℝ))
  prices : Set (Fin N → ℝ)
  Y : ℝ → Set (Process Ω)
  endowedY : ℝ → (Fin N → ℝ) → Set (Process Ω)
  v : ℝ → (Fin N → ℝ) → EReal
  w : ℝ → EReal

/-- **Utility maximization with random endowments.** The object consists of the
nonnegative wealth families $\mathcal{X}(x)$, maximality and acceptability, the constrained
families $\mathcal{X}(x,q)$, their feasible interior $\mathcal{K}$, the conjugate
$V(y) = \sup_{z > 0} (U(z) - zy)$ for $y \ge 0$, including
$V(0) = \sup_{z > 0} U(z)$, the primal value
$u(x,q) = \sup_{X \in \mathcal{X}(x,q)} \mathbb{E}[U(X_T + \langle q,f\rangle)]$ for $(x,q) \in \mathcal{K}$,
the relative interior $\mathcal{L}$ of
$\{(y,r) \mid xy + \langle q,r\rangle \ge 0 \text{ for every } (x,q) \in \mathcal{K}\}$, the price set
$\mathcal{P} = \{p \mid (1,p) \in \mathcal{L}\}$, the supermartingale deflators $\mathcal{Y}(y)$ and, for
$(y,r) \in \mathcal{L}$, their terminal-budget constrained subfamilies $\mathcal{Y}(y,r)$, and
the values $v(y,r) = \inf_{Y \in \mathcal{Y}(y,r)} \mathbb{E}[V(Y_T)]$ for $(y,r) \in \mathcal{L}$ and
$\tilde w(y) = \inf_{Y \in \mathcal{Y}(y)} \mathbb{E}[V(Y_T)]$ for $y > 0$.
The definition imposes no conditions on $u$ outside $\mathcal{K}$, on $\mathcal{Y}(y,r)$ or $v$
outside $\mathcal{L}$, on $\tilde w$ for $y \le 0$, or on $V$ for $y < 0$.
Here $\mathcal{Y}(y)$, for every real $y$, consists of $Y$ nonnegative simultaneously
at all times in $[0,T]$ almost surely, with $Y_0 = y$ almost surely, such that
the stopped product $XY$ is a supermartingale for every $X \in \mathcal{X}(1)$;
this includes integrability at every time. For $(y,r) \in \mathcal{L}$, membership in
$\mathcal{Y}(y,r)$ means membership in $\mathcal{Y}(y)$ and additionally
$\mathbb{E}[Y_T (X_T + \langle q,f\rangle)] \le xy + \langle q,r\rangle$ for every $(x,q) \in \mathcal{K}$ and
$X \in \mathcal{X}(x,q)$. The constrained wealth family consists of acceptable processes
starting at $x$ almost surely with $X_T + \langle q,f\rangle \ge 0$ almost surely;
$\mathcal{K}$ is the ordinary topological interior of the set of positions for which
this family is nonempty. The interior defining $\mathcal{L}$ is relative to the
affine span of its cone.

The market is a finite-horizon vector semimartingale with a complete,
right-continuous filtration and a nonempty family of equivalent
local-martingale probability measures. Wealth is $x + H \cdot S$; $\mathcal{X}(x)$ requires
nonnegativity simultaneously at all times in $[0,T]$ almost surely.
Maximality compares terminal wealth in the same $\mathcal{X}(x)$: domination almost
surely implies terminal equality almost surely. Acceptability is a nonnegative
wealth process minus a maximal one. Utility is strictly increasing, strictly
concave and $C^1$ on $(0,\infty)$, with derivative tending to $\infty$ at zero from the
right and to zero at infinity. Endowments are terminal-measurable and
$(x,0) \in \mathcal{K}$ for every $x > 0$.

Processes are represented on nonnegative real time; martingale conditions
use their versions stopped at $T$. Process equality is indistinguishability
on $[0,T]$, requiring one almost-sure event for all times in that interval,
and terminal comparisons are almost sure. A scalar semimartingale has an
adapted, almost-surely càdlàg stopped version and is a local martingale plus
an adapted process of almost-sure finite variation on $[0,T]$.
Local martingales are localized by a pointwise nondecreasing sequence of stopping
times eventually reaching $T$ almost surely, with integrable stopped martingales.
For bounded predictable strategies, $I$ gives zero-initial semimartingales
and is specified by elementary sums, addition, scalar multiplication and
invariance under equality simultaneously at positive times in $(0,T]$
almost surely. It sends predictable sequences and predictable limits uniformly
bounded by one deterministic constant over all sample points on $[0,T]$,
converging pointwise at every time in $[0,T]$ on one almost-sure event,
to integrals converging in the Emery topology. Here Emery convergence means
uniform convergence in probability on $[0,T]$, together with convergence to
zero uniformly in probability of the elementary integrals of the differences
against every sequence of valid scalar elementary strategies bounded by one.
General integrals are zero-initial semimartingale Emery limits under norm
truncation of predictable strategies.
Utility at zero is $\inf_{z > 0} U(z)$, its right limit, and utility at negative
arguments is $-\infty$. Expectations and extrema are extended-real; an infinite
negative part gives expectation $-\infty$, otherwise expectation is the integral
of the positive part minus that of the negative part. Both parts use the
nonnegative Lebesgue integral. The budget expectation also uses the
nonnegative Lebesgue integral, so it may be infinite.

Source: J. Hugonnier and D. Kramkov, "Optimal investment with random endowments
in incomplete markets", The Annals of Applied Probability 14(2):845–864 (2004),
https://doi.org/10.1214/105051604000000134, arXiv:math/0405293v1,
Section 2, equations (1)–(12), definitions of maximal and acceptable processes,
and the definition of $\tilde w$ before Lemma 2. -/
public def_wanted utilityMaximizationWithRandomEndowments {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) [F.IsComplete P] [F.IsRightContinuous]
    (T : ℝ≥0) (d N : ℕ) (S : Strategy Ω d)
    (hS : ∀ i, IsSemimartingale P F T (fun t ω => S t ω i))
    (hM : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ i, IsLocalMartingale Q F T (fun t ω => S t ω i))
    (I : Strategy Ω d → Process Ω) (hI : IsCanonicalBoundedIntegral P F T S I)
    (U : ℝ → ℝ) (hU : StrictConcaveOn ℝ (Set.Ioi 0) U ∧
      StrictMonoOn U (Set.Ioi 0) ∧ ContDiffOn ℝ 1 U (Set.Ioi 0) ∧
      Tendsto (deriv U) (𝓝[>] 0) atTop ∧ Tendsto (deriv U) atTop (𝓝 0))
    (f : Fin N → Ω → ℝ) (hf : ∀ i, Measurable[F T] (f i))
    (hK : ∀ x : ℝ, 0 < x → (x, 0) ∈ feasibleInterior P F T I f) :
    {D : DefinitionData Ω N //
      (∀ x, D.wealth x = nonnegativeWealth P F T I x) ∧
      (∀ x X, D.maximal x X ↔ IsMaximal P F T I x X) ∧
      (∀ X, D.acceptable X ↔ IsAcceptable P F T I X) ∧
      (∀ x q, D.endowed x q = endowedWealth P F T I f x q) ∧
      D.K = feasibleInterior P F T I f ∧
      (∀ y : ℝ, 0 ≤ y → D.V y =
        ⨆ z : {z : ℝ // 0 < z}, ((U z - (z : ℝ) * y : ℝ) : EReal)) ∧
      (∀ x q, (x, q) ∈ D.K → D.u x q =
        ⨆ X : ↥(D.endowed x q), expectation P
          (fun ω => extendedUtility U (X.val T ω + pairing q (fun i => f i ω)))) ∧
      D.L = intrinsicInterior ℝ {z | ∀ a ∈ D.K,
        0 ≤ a.1 * z.1 + pairing a.2 z.2} ∧
      D.prices = {p | (1, p) ∈ D.L} ∧
      (∀ y, D.Y y = {Y | (∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ Y t ω) ∧
        (∀ᵐ ω ∂P, Y 0 ω = y) ∧
        ∀ X ∈ D.wealth 1,
          Supermartingale (fun t ω => X (min t T) ω * Y (min t T) ω) F P}) ∧
      (∀ y r, (y, r) ∈ D.L → D.endowedY y r = {Y ∈ D.Y y |
        ∀ x q, (x, q) ∈ D.K → ∀ X ∈ D.endowed x q,
          (∫⁻ ω, ENNReal.ofReal
            (Y T ω * (X T ω + pairing q (fun i => f i ω))) ∂P) ≤
              ENNReal.ofReal (x * y + pairing q r)}) ∧
      (∀ y r, (y, r) ∈ D.L → D.v y r =
        ⨅ Y : ↥(D.endowedY y r), expectation P (fun ω => D.V (Y.val T ω))) ∧
      ∀ y : ℝ, 0 < y → D.w y =
        ⨅ Y : ↥(D.Y y), expectation P (fun ω => D.V (Y.val T ω))}

end WantedExt.Economics.UtilityMaximizationWithRandomEndowmentsWanted
