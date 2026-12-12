/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Turing-complete vector fields

A finite computation with a prescribed output window is reduced to the question whether a
positive trajectory enters an open set. Both the point and the open set are produced uniformly
from the finite data. Fix coordinates in the real model space and a numbered subatlas of the
manifold's charts. Its chart domains and changes of charts are effective in rational balls. A
point name gives a chart and rational vectors approximating its coordinates to error `2⁻ⁿ`;
an open name enumerates rational chart balls. No test for *nonmembership* is assumed.

The machine writes and moves in one step. Its tape is Mathlib's two-sided `Turing.Tape` with
finite nonblank support; `Dir.right` moves the head right, i.e. shifts the tape to the left.
Neither the vector field nor its integral curves have to be computable.

## References

* R. Cardona, E. Miranda and D. Peralta-Salas, *Computability and Beltrami fields in Euclidean
  space*, §2.1, Definition 7, <https://arxiv.org/abs/2111.03559v3>.
* R. Cardona, E. Miranda and D. Peralta-Salas, *Turing universality of the incompressible Euler
  equations and a conjecture of Moore*, §2, Definition 2.1, <https://arxiv.org/abs/2104.04356v1>.
* K. Weihrauch, *Computable Analysis: An Introduction*, Springer, 2000.
-/

@[expose] public section

open Set Turing
open scoped Manifold ContDiff

namespace TuringFlow

/-- A reachability query consists of a finite nonempty state set, a numbered alphabet with blank
zero and at least two letters, a total write-and-move transition table, initial and halting
states, the two finite halves of a blank-padded input tape, and a centered output word.

Sources: Cardona–Miranda–Peralta-Salas, <https://arxiv.org/abs/2111.03559v3>, §2.1. -/
structure WindowQuery where
  /-- The number of states minus one; state numbers start at zero.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  states : ℕ
  /-- The alphabet size minus two; symbol zero is blank.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  letters : ℕ
  /-- The state in which computation begins.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  start : Fin (states + 1)
  /-- The state in which computation stops, including when this is the initial state.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  halt : Fin (states + 1)
  /-- Given the current state and symbol, return the next state, symbol to write, and optional
  head movement. No movement means that only the write and state change occur.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  transition : Fin (states + 1) → Fin (letters + 2) →
    Fin (states + 1) × Fin (letters + 2) × Option Dir
  /-- Symbols strictly to the left of the input head, nearest first, padded with blanks.

Sources: Cardona–Miranda–Peralta-Salas, §2.1, formula (2). -/
  left : List (Fin (letters + 2))
  /-- Symbols beginning at the input head and going right, padded with blanks.

Sources: Cardona–Miranda–Peralta-Salas, §2.1, formula (2). -/
  right : List (Fin (letters + 2))
  /-- The radius of the requested output window, possibly zero.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7. -/
  radius : ℕ
  /-- The prescribed symbol at each of the positions from `-radius` through `radius`, in order.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7. -/
  word : Fin (2 * radius + 1) → Fin (letters + 2)

/-- One step of a finite window query fixes a halted configuration; otherwise it writes the
specified symbol at the head and then performs the specified movement, if any.

Sources: Cardona–Miranda–Peralta-Salas, §2.1, global transition function. -/
def WindowQuery.step (q : WindowQuery)
    (c : Fin (q.states + 1) × Tape (Fin (q.letters + 2))) :
    Fin (q.states + 1) × Tape (Fin (q.letters + 2)) :=
  if c.1 = q.halt then c else
    let (s, b, d) := q.transition c.1 c.2.head
    let w := c.2.write b
    (s, match d with | none => w | some dir => w.move dir)

/-- At stage `n`, run `n` transitions from the finite input; success means the configuration is
halted and every prescribed symbol, including both endpoints, equals the tape at the relative
index `i - radius`.

Sources: Cardona–Miranda–Peralta-Salas, §2.1 and Definition 7. -/
def WindowQuery.matchesAt (q : WindowQuery) (n : ℕ) : Bool :=
  let c := q.step^[n] (q.start, Tape.mk₂ q.left q.right)
  decide (c.1 = q.halt ∧ ∀ i, c.2.nth ((i.val : ℤ) - q.radius) = q.word i)

/-- A finite query is encoded by its sizes, state numbers, row-major instruction table
(`0` = stay, `1` = head left, `2` = head right), input lists, radius and output letters.

Sources: finite serialization of the data in Cardona–Miranda–Peralta-Salas, §2.1, derived here. -/
def WindowQuery.code (q : WindowQuery) : ℕ :=
  let table := List.ofFn fun s => List.ofFn fun a =>
    let (s', b, d) := q.transition s a
    let direction : ℕ := match d with | none => 0 | some .left => 1 | some .right => 2
    (s'.val, b.val, direction)
  Encodable.encode (q.states, q.letters, q.start.val, q.halt.val, table,
    q.left.map Fin.val, q.right.map Fin.val, q.radius, List.ofFn fun i => (q.word i).val)

/-- If a finite query matches at stage `n`, it matches at every later stage `n + m`, since
reaching the halting state freezes the tape as well as the control state.

Sources: derived here from the absorbing transition of §2.1. -/
theorem WindowQuery.matchesAt_add (q : WindowQuery) {n : ℕ} (hn : q.matchesAt n = true) (m : ℕ) :
    q.matchesAt (n + m) = true := by
  let c := q.step^[n] (q.start, Tape.mk₂ q.left q.right)
  change decide (c.1 = q.halt ∧ _) = true at hn
  have h := of_decide_eq_true hn
  have hc : q.step c = c := by simp [WindowQuery.step, h.1]
  have hfix : q.step^[m] c = c := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hc]
  have heq : q.step^[n + m] (q.start, Tape.mk₂ q.left q.right) = c := by
    rw [Nat.add_comm n m, Function.iterate_add_apply]
    exact hfix
  simpa only [WindowQuery.matchesAt, heq] using hn

section Geometry

variable {E H M : Type*} [instNorm : NormedAddCommGroup E] [instSpace : NormedSpace ℝ E]
  [instTopH : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [instTopM : TopologicalSpace M]
  [instCharts : ChartedSpace H M]

/-- The positive trajectory of a vector field from `x` hits `U` if a solution through `x` at
zero belongs to `U` at some strictly positive time `t`, and solves the equation throughout
`[0,t]`. Values of the curve outside this segment are unrestricted.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7 and footnote 2. -/
def PositiveHit (X : (x : M) → TangentSpace I x) (x : M) (U : Set M) : Prop :=
  ∃ t > (0 : ℝ), ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Icc 0 t) ∧ γ t ∈ U

private theorem positiveHit_smul_of_pos {X : (x : M) → TangentSpace I x} {x : M} {U : Set M}
    {a : ℝ} (ha : 0 < a) (h : PositiveHit X x U) : PositiveHit (a • X) x U := by
  obtain ⟨t, ht, γ, h0, hγ, hU⟩ := h
  refine ⟨t / a, div_pos ht ha, γ ∘ (· * a), by simpa using h0, (hγ.comp_mul a).mono ?_, ?_⟩
  · intro s hs
    exact ⟨mul_nonneg hs.1 ha.le, (le_div_iff₀ ha).mp hs.2⟩
  · simpa [Function.comp_apply, ha.ne'] using hU

/-- Multiplying a vector field by a positive real constant preserves whether a positive
trajectory from a given point hits a given set. Neither completeness nor openness is required.

Sources: derived here by the time change `t ↦ a * t`. -/
theorem positiveHit_smul_iff {a : ℝ} (ha : 0 < a) (X : (x : M) → TangentSpace I x) (x : M)
    (U : Set M) : PositiveHit (a • X) x U ↔ PositiveHit X x U := by
  refine ⟨fun h => ?_, positiveHit_smul_of_pos ha⟩
  simpa [smul_smul, ha.ne'] using positiveHit_smul_of_pos (inv_pos.mpr ha) h

/-- A rational ball code in dimension `d` consists of a rational coordinate vector and natural
numbers `u, v` giving radius `u / (v + 1)`. Radius zero codes the empty ball.

Sources: rational-ball representation in Weihrauch, *Computable Analysis*. -/
abbrev RationalBallCode (d : ℕ) := (Fin d → ℚ) × ℕ × ℕ

/-- A code `(c,u,v)` denotes the open sup-norm ball about the coordinatewise cast of `c` in
real `d`-space, of radius `u / (v + 1)` (empty when `u = 0`).

Sources: rational-ball representation in Weihrauch, *Computable Analysis*. -/
noncomputable def RationalBallCode.ball {d : ℕ} (b : RationalBallCode d) : Set (Fin d → ℝ) :=
  Metric.ball (fun j => (b.1 j : ℝ)) ((b.2.1 : ℝ) / (b.2.2 + 1))

/-- In a chart `e` with model map `I` and fixed real coordinate axes, a rational chart ball
consists of the points in the chart source whose coordinates belong to the coded rational ball.

Sources: rational-ball representation in Weihrauch, *Computable Analysis*. -/
noncomputable def chartBall {d : ℕ} (axes : E ≃L[ℝ] (Fin d → ℝ)) (e : OpenPartialHomeomorph M H)
    (I : ModelWithCorners ℝ E H) (b : RationalBallCode d) : Set M :=
  e.source ∩ e ⁻¹' ((axes ∘ I) ⁻¹' b.ball)

omit instCharts in
/-- A rational chart ball is open, for any chart, model with corners, linear coordinate frame,
center and nonnegative rational radius, including radius zero.

Sources: derived here from continuity on the open chart source. -/
theorem isOpen_chartBall {d : ℕ} (axes : E ≃L[ℝ] (Fin d → ℝ)) (e : OpenPartialHomeomorph M H)
    (I : ModelWithCorners ℝ E H) (b : RationalBallCode d) : IsOpen (chartBall axes e I b) :=
  e.isOpen_inter_preimage (Metric.isOpen_ball.preimage (axes.continuous.comp I.continuous))

/-- An effective presentation of a manifold modelled on `I` fixes real coordinate axes and a
cover by charts of its given atlas with primcodable indices. In these coordinates each chart
target is uniformly effectively open relative to the model image. On every overlap, the pullback
of each rational ball in the destination chart is uniformly a union of rational source-chart
balls. Computability on an abstract manifold is relative to the specified presentation.

Sources: Weihrauch, *Computable Analysis*; coordinate conventions specified here. -/
structure EffectiveAtlas (I : ModelWithCorners ℝ E H) (M : Type*) [instTop : TopologicalSpace M]
    [instChart : ChartedSpace H M] (ι : Type*) [instIndex : Primcodable ι] (d : ℕ) where
  /-- The fixed linear coordinate frame of the real model space in dimension `d`.

Sources: coordinate convention for finite-dimensional real charts. -/
  axes : E ≃L[ℝ] (Fin d → ℝ)
  /-- The chart labeled by each index in the primcodable type `ι`.

Sources: numbered charts for the rational-ball presentation. -/
  chart : ι → OpenPartialHomeomorph M H
  /-- Every numbered chart belongs to the manifold's given atlas.

Sources: compatibility with the specified charted space. -/
  chart_mem : ∀ i, chart i ∈ atlas H M
  /-- Every manifold point belongs to the source of some numbered chart.

Sources: chart-cover condition. -/
  covers : ∀ x : M, ∃ i, x ∈ (chart i).source
  /-- A single computable enumeration of rational balls for each chart describes its target in
  coordinates, intersected with the model image so that boundary charts are allowed.

Sources: effective openness in coordinates, Weihrauch, *Computable Analysis*. -/
  targets : ∃ f : ι → ℕ → RationalBallCode d, Computable₂ f ∧ ∀ i,
    (axes ∘ I) '' (chart i).target = range (axes ∘ I) ∩ ⋃ n, (f i n).ball
  /-- Uniformly in the source chart, destination chart and rational ball, its pullback on the
  overlap is an enumerable union of rational balls in the source chart.

Sources: computability by inverse images of basic opens, Weihrauch, *Computable Analysis*. -/
  overlaps : ∃ f : ((ι × ι) × RationalBallCode d) → ℕ → RationalBallCode d, Computable₂ f ∧
    ∀ i j b, (chart i).source ∩ chartBall axes (chart j) I b =
      ⋃ n, chartBall axes (chart i) I (f ((i, j), b) n)

variable {ι : Type*} [instIndex : Primcodable ι] {d : ℕ}

/-- A rational sequence names `x` in chart `i` of an effective atlas if `x` belongs to that
chart and its `n`th rational vector lies within `2⁻ⁿ` in sup norm of its chart coordinates.

Sources: fast Cauchy names in Weihrauch, *Computable Analysis*; precision convention here. -/
def EffectiveAtlas.NamesPoint (A : EffectiveAtlas I M ι d) (i : ι) (v : ℕ → Fin d → ℚ)
    (x : M) : Prop :=
  x ∈ (A.chart i).source ∧ ∀ n, dist (fun j => (v n j : ℝ)) (A.axes (I (A.chart i x))) ≤
    (1 / 2 : ℝ) ^ n

/-- A point name in chart `i` approximates each real coordinate of its point at precision `n`
with absolute error at most `2⁻ⁿ`, for every coordinate index.

Sources: derived here from the sup-norm error bound. -/
theorem EffectiveAtlas.NamesPoint.coordinate_error {A : EffectiveAtlas I M ι d} {i : ι}
    {v : ℕ → Fin d → ℚ} {x : M} (h : A.NamesPoint i v x) (n : ℕ) (j : Fin d) :
    |(v n j : ℝ) - A.axes (I (A.chart i x)) j| ≤ (1 / 2 : ℝ) ^ n := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (fun l => (v n l : ℝ)) (A.axes (I (A.chart i x))) j).trans (h.2 n)

variable [instManifold : IsManifold I ∞ M]

/-- A smooth vector field on an effectively presented manifold is Turing complete when, uniformly
from each finite machine, input tape and output window, algorithms produce a chart index, rational
point coordinates to error `2⁻ⁿ` at every precision, and an enumeration of rational chart balls.
The positive trajectory through that point hits their union exactly when the machine halts with
the prescribed window. Both outputs may depend on the whole query; a radius-zero ball is silent.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7; Weihrauch, *Computable Analysis*. -/
def IsTuringComplete (A : EffectiveAtlas I M ι d)
    (X : Cₛ^∞⟮I; E, fun x : M => TangentSpace I x⟯) : Prop :=
  ∃ loc : ℕ → ι, ∃ approx : ℕ → ℕ → Fin d → ℚ, ∃ target : ℕ → ℕ → ι × RationalBallCode d,
    Computable loc ∧ Computable₂ approx ∧ Computable₂ target ∧
      ∀ q : WindowQuery, ∃ x : M, A.NamesPoint (loc q.code) (approx q.code) x ∧
        ((∃ n, q.matchesAt n = true) ↔ PositiveHit X x
          (⋃ n, chartBall A.axes (A.chart (target q.code n).1) I (target q.code n).2))

/-- For a fixed effective atlas, multiplying a smooth vector field by a positive constant
preserves Turing completeness with exactly the same point and open-set algorithms.

Sources: derived here by positive time rescaling, using Definition 7. -/
theorem isTuringComplete_smul_iff {a : ℝ} (ha : 0 < a) (A : EffectiveAtlas I M ι d)
    (X : Cₛ^∞⟮I; E, fun x : M => TangentSpace I x⟯) :
    IsTuringComplete A (a • X) ↔ IsTuringComplete A X := by
  simp only [IsTuringComplete, ContMDiffSection.coe_smul, positiveHit_smul_iff ha]

end Geometry

end TuringFlow
