/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Hom.Basic
public import MathlibExt.Analysis.Asymptotics.ExponentialTracking
public import MathlibExt.Analysis.ODE.SuperlinearAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reliable feed-forward activation and input-dependent compact absorption

A finite cascade of scalar ODEs tracks its successive frozen-input responses. Superlinear
scalar tails provide a compact absorbing set for each fixed input, uniformly over all initial
states. Forced scalar well-posedness is used only to construct the unique network trajectory.

With smoothing and weight equal to one and bias zero, the node equation is
`x' = 1 + d*x - x²`. The decay estimate for this vector field is uniform on compact
sets of inputs, not on the entire input half-line. Its positive equilibria alone
preclude a common compact absorbing set, even when the entry time can depend on the input.
-/

@[expose] public section

namespace ReliableActivation

/-- At a real input `d`, the unit-smoothed ReLU is `(d + √(d² + 4)) / 2`.
Sources: Anderson, Joshi and Deshpande, *On reaction network implementations of neural networks*,
arXiv:2010.13290v3, §3.2, equation (4) with smoothing parameter one. -/
noncomputable def unitSmoothedRelu (d : ℝ) : ℝ := (d + √(d ^ 2 + 4)) / 2

/-- For any real input `d`, the unit-smoothed ReLU is an equilibrium of `x' = 1 + d*x - x²`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Example 4.2 and the proof of
Proposition 4.9, with unit weight and smoothing and zero bias. -/
theorem unitSmoothedRelu_stationary (d : ℝ) :
    1 + d * unitSmoothedRelu d - unitSmoothedRelu d ^ 2 = 0 := by
  unfold unitSmoothedRelu
  nlinarith only [Real.sq_sqrt (show 0 ≤ d ^ 2 + 4 by positivity)]

/-- For every nonnegative input `d`, the unit-smoothed ReLU is strictly larger than `d`.
Sources: derived here from Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equation (4). -/
theorem lt_unitSmoothedRelu {d : ℝ} (hd : 0 ≤ d) : d < unitSmoothedRelu d := by
  have h := Real.sqrt_lt_sqrt (sq_nonneg d) (show d ^ 2 < d ^ 2 + 4 by linarith)
  rw [Real.sqrt_sq hd] at h
  unfold unitSmoothedRelu
  linarith

/-- For every compact set `K` of real inputs there is a positive threshold `M` such that
`1 + d*x - x² ≤ -(1/2)*x²` whenever `d ∈ K` and `M < x`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.5(1) and proof of
Proposition 4.9; the coefficient `1/2` is derived here for the unit-smoothed node. -/
theorem unitSmoothedRelu_quadraticDecay {K : Set ℝ} (hK : IsCompact K) :
    ∃ M > (0 : ℝ), ∀ d ∈ K, ∀ x > M, 1 + d * x - x ^ 2 ≤ -(1 / 2) * x ^ 2 := by
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine ⟨2 * (|b| + 1), by positivity, ?_⟩
  intro d hd x hx
  have hdx := mul_le_mul_of_nonneg_right ((hb hd).trans (le_abs_self b))
    (show 0 ≤ x by linarith [abs_nonneg b])
  have hquad := mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ x by linarith [abs_nonneg b])
  nlinarith only [hdx, hquad, hx, abs_nonneg b]

/-- For each compact `K ⊆ ℝ` there exist a positive constant input `d` and a strictly positive
trajectory of `x' = 1 + d*x - x²` defined at all real times that never belongs to `K`.
Sources: the counterexample is derived here from Anderson, Joshi and Deshpande,
arXiv:2010.13290v3, Example 4.2, Definition 4.7(2), and the equilibrium in Proposition 4.9. -/
theorem exists_trajectory_outside_compact {K : Set ℝ} (hK : IsCompact K) :
    ∃ d > (0 : ℝ), ∃ x : ℝ → ℝ, ∀ t, 0 < x t ∧
      HasDerivAt x (1 + d * x t - x t ^ 2) t ∧ x t ∉ K := by
  obtain ⟨b, hb⟩ := hK.bddAbove
  let d := |b| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have ha := lt_unitSmoothedRelu hd.le
  refine ⟨d, hd, fun _ => unitSmoothedRelu d, fun t => ⟨hd.trans ha, ?_, ?_⟩⟩
  · rw [unitSmoothedRelu_stationary]
    exact hasDerivAt_const t _
  · intro hmem
    have hle : unitSmoothedRelu d ≤ b := hb hmem
    dsimp [d] at ha
    linarith [le_abs_self b]

/-- There is no compact `K ⊆ ℝ` and real-valued entry-time function `T` such that for every
positive input `d`, every nonnegative solution of `x' = 1 + d*x - x²` on `[0, ∞)` belongs to
`K` at all nonnegative times `t ≥ T(d)`. Entry times need not even be positive here.
Sources: derived here as a counterexample to the input-independent compact set in Anderson,
Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.7(2), using Example 4.2. -/
theorem no_common_compact_absorber :
    ¬ ∃ K : Set ℝ, IsCompact K ∧ ∃ T : ℝ → ℝ,
      ∀ d > 0, ∀ x : ℝ → ℝ,
        (∀ t ≥ 0, 0 ≤ x t ∧ HasDerivWithinAt x (1 + d * x t - x t ^ 2) (Set.Ici 0) t) →
        ∀ t ≥ 0, T d ≤ t → x t ∈ K := by
  rintro ⟨K, hK, T, hT⟩
  obtain ⟨d, hd, x, hx⟩ := exists_trajectory_outside_compact hK
  have hsol t (_ht : 0 ≤ t) := And.intro (hx t).1.le ((hx t).2.1.hasDerivWithinAt (s := Set.Ici 0))
  exact (hx (max 0 (T d))).2.2 (hT d hd x hsol _ (le_max_left ..) (le_max_right ..))

open Set Filter Asymptotics
open scoped Topology BigOperators

variable {m : ℕ} {w : Fin (m + 1) → ℕ}

/-- A depth-`m` scalar activation cascade of widths `w` specifies the drift at each non-input
node as a function of the preceding layer and the node itself, and the proposed frozen-input
response of each layer. No convergence or well-posedness is built into these data.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equations (11)–(12) and §4. -/
structure Cascade (w : Fin (m + 1) → ℕ) where
  /-- For edge layer `k`, node `i` has scalar drift `drift k i y z` at input `y` and state `z`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equation (12). -/
  drift (k : Fin m) (i : Fin (w k.succ)) : (Fin (w k.castSucc) → ℝ) → ℝ → ℝ
  /-- `response k y` specifies the vector of proposed limiting values with input frozen at `y`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.7(1). -/
  response (k : Fin m) : (Fin (w k.castSucc) → ℝ) → Fin (w k.succ) → ℝ

/-- A forward node path is nonnegative and has right-half-line derivative `f (y t) (x t)`
for every `t ≥ 0`. Values of either path before time zero are immaterial.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equations (12), (15). -/
def NodePath {E : Type*} (f : E → ℝ → ℝ) (y : ℝ → E) (x : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ x t ∧ HasDerivWithinAt x (f (y t) (x t)) (Ici 0) t

namespace Cascade

/-- The reference state of a cascade with input `d` starts at `d` and applies the successive
frozen-input response maps. Coordinates at every layer are retained, including the inputs.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, §4, proof of Theorem 4.8. -/
def reference (N : Cascade w) (d : Fin (w 0) → ℝ) : (l : Fin (m + 1)) → Fin (w l) → ℝ :=
  Fin.induction d N.response

/-- A layered trajectory with data `d` keeps layer zero constant at `d` for `t ≥ 0` and every
node in layer `k+1` follows its own nonnegative scalar ODE forced by layer `k`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equations (11)–(12). -/
def IsTrajectory (N : Cascade w) (d : Fin (w 0) → ℝ)
    (x : (l : Fin (m + 1)) → ℝ → Fin (w l) → ℝ) : Prop :=
  (∀ t ≥ 0, x 0 t = d) ∧ ∀ k i, NodePath (N.drift k i) (x k.castSucc) (fun t => x k.succ t i)

/-- Every scalar drift has a real exponent `q > 1` such that on each compact set `K` of
forcing values it is bounded above by `-c*z^q` for `y ∈ K` and `z > M`, for some `M,c > 0`.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.5(1), Theorem 4.8. -/
def SuperlinearTails (N : Cascade w) : Prop := ∀ k i, ∃ q > (1 : ℝ),
  ∀ K : Set (Fin (w k.castSucc) → ℝ), IsCompact K → ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ y ∈ K, ∀ z > M, N.drift k i y z ≤ -c * z ^ q

/-- For each node and each nonnegative limiting input `a` there is an output `b` such that
every global nonnegative node trajectory with a nonnegative input converging exponentially to
`a` converges exponentially to `b`. Rates and prefactors may depend on the trajectories.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definitions 4.4 and 4.5(2). -/
def FeedForward (N : Cascade w) : Prop := ∀ k i a, 0 ≤ a → ∃ b : ℝ,
  ∀ y x, (∀ t ≥ 0, 0 ≤ y t) → ExpConverges y a → NodePath (N.drift k i) y x → ExpConverges x b

/-- Each node at each frozen nonnegative input `a` admits at least one global nonnegative
trajectory tending to its proposed response. Reliability from every initial state implies this
weaker condition, which suffices to identify the output in the feed-forward hypothesis.
Sources: Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.7(1), gives the witness
when every input coordinate is strictly positive. If any coordinate is zero, the witness is an
additional assumption here. -/
def FrozenLimits (N : Cascade w) : Prop := ∀ k i a, 0 ≤ a → ∃ x : ℝ → ℝ,
  NodePath (N.drift k i) (fun _ => a) x ∧ Tendsto x atTop (𝓝 (N.response k a i))

private theorem trajectory_nonneg {N : Cascade w} {d x} (hd : 0 ≤ d) (hx : N.IsTrajectory d x)
    (l : Fin (m + 1)) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x l t := by
  induction l using Fin.induction with
  | zero => simpa [hx.1 t ht] using hd
  | succ k _ => exact fun i => (hx.2 k i t ht).1

private theorem exp_const {E : Type*} [PseudoMetricSpace E] (a : E) :
    ExpConverges (fun _ => a) a :=
  ⟨1, one_pos, 1, one_pos, fun t _ => by rw [dist_self]; positivity⟩

/-- For nonnegative data `d`, assume each node has a frozen-input limiting witness and is
exponentially feed-forward. Every global nonnegative layered trajectory converges exponentially
to the iterated response at every layer, with trajectory-dependent prefactors and rates.
Sources: derived from Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definitions 4.4–4.7
and the layer induction in Theorem 4.8, without its unit-prefactor estimate. -/
theorem tracks_reference {N : Cascade w} (hfr : N.FrozenLimits) (hff : N.FeedForward)
    {d x} (hd : 0 ≤ d) (hx : N.IsTrajectory d x) (l : Fin (m + 1)) :
    ExpConverges (x l) (N.reference d l) := by
  induction l using Fin.induction with
  | zero =>
    refine ⟨1, one_pos, 1, one_pos, fun t ht => ?_⟩
    simp only [hx.1 t ht, reference, Fin.induction_zero, dist_self]
    positivity
  | succ k ih =>
    apply expConverges_pi_iff.2
    intro i
    have hnon : 0 ≤ N.reference d k.castSucc := ge_of_tendsto ih.tendsto
      (eventually_atTop.2 ⟨0, trajectory_nonneg hd hx k.castSucc⟩)
    obtain ⟨b, hb⟩ := hff k i _ hnon
    obtain ⟨z, hz, hlim⟩ := hfr k i _ hnon
    have heq := tendsto_nhds_unique (hb _ z (fun _ _ => hnon) (exp_const _) hz).tendsto hlim
    simpa only [reference, Fin.induction_succ, heq] using
      hb _ _ (trajectory_nonneg hd hx k.castSucc) ih (hx.2 k i)

/-- For any cascade with superlinear tails and each fixed nonnegative input `d`, there are a
compact set `K` in the nonnegative joint state space and `T > 0` such that every forward
trajectory with that input lies in `K` for all `t ≥ T`. Both witnesses precede the trajectory
quantifier: neither depends on any initial node state. They may depend on `d`.
Sources: derived here by correcting the compact-set quantifier in Anderson, Joshi and Deshpande,
arXiv:2010.13290v3, Definition 4.7(2) and Theorem 4.8, using Proposition A.1's comparison. -/
theorem input_dependent_absorption {N : Cascade w} (htail : N.SuperlinearTails)
    {d : Fin (w 0) → ℝ} (hd : 0 ≤ d) :
    ∃ K : Set ((l : Fin (m + 1)) → Fin (w l) → ℝ), IsCompact K ∧ K ⊆ Ici 0 ∧
      ∃ T > (0 : ℝ), ∀ x, N.IsTrajectory d x → ∀ t ≥ T, (fun l => x l t) ∈ K := by
  classical
  have layer (l : Fin (m + 1)) : ∃ S ≥ (0 : ℝ), ∃ B : Fin (w l) → ℝ,
      ∀ x, N.IsTrajectory d x → ∀ t ≥ S, x l t ∈ Icc 0 B := by
    induction l using Fin.induction with
    | zero =>
      refine ⟨0, le_rfl, d, fun x hx t ht => ?_⟩
      rw [hx.1 t ht]
      exact ⟨hd, le_rfl⟩
    | succ k ih =>
      obtain ⟨S, hS, B, hB⟩ := ih
      choose q hq h using fun i => htail k i
      choose M _hM c hc hb using fun i => h i (Icc 0 B) isCompact_Icc
      let A i := 1 / ((q i - 1) * c i)
      have hA i : 0 ≤ A i := (one_div_pos.mpr (mul_pos (sub_pos.mpr (hq i)) (hc i))).le
      have hsum i : A i ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
      refine ⟨S + ∑ j, A j, add_nonneg hS (Finset.sum_nonneg fun j _ => hA j),
        fun i => max 1 (M i + 1), ?_⟩
      intro x hx t ht
      have htS : S ≤ t := (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hA j)).trans ht
      refine ⟨trajectory_nonneg hd hx _ t (hS.trans htS), fun i => ?_⟩
      apply Real.le_of_superlinear_dissipation (q := q i) (c := c i) (s := S)
        (hq i) (hc i) (le_max_left ..)
        (fun r hr => (hx.2 k i r (hS.trans hr)).2.mono (Ici_subset_Ici.mpr hS))
      · intro r hr hz
        exact hb i _ (hB x hx r hr) _ (lt_of_lt_of_le (lt_add_one _) ((le_max_right ..).trans hz))
      · change S + A i ≤ t
        linarith [hsum i]
  choose S hS B hB using layer
  let T := 1 + ∑ l, S l
  refine ⟨Icc 0 B, isCompact_Icc, fun _ h => h.1, T,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ => hS l), ?_⟩
  intro x hx t ht
  have hmem l : x l t ∈ Icc 0 (B l) := by
    apply hB l x hx
    have h := Finset.single_le_sum (fun j _ => hS j) (Finset.mem_univ l)
    dsimp [T] at ht
    linarith
  exact ⟨fun l => (hmem l).1, fun l => (hmem l).2⟩

/-- If every layer response is continuously differentiable on the strictly positive orthant
and maps it into the next strictly positive orthant, then the joint reference state is
continuously differentiable there and maps strictly positive inputs to strictly positive joint
states. Positivity here means positivity of *each* coordinate.
Sources: derived by composition from Anderson, Joshi and Deshpande, arXiv:2010.13290v3,
Definition 4.7(1) and the layer recursion in Theorem 4.8. -/
theorem reference_contDiffOn {N : Cascade w}
    (hs : ∀ k, ContDiffOn ℝ 1 (N.response k) {y | ∀ j, 0 < y j})
    (hp : ∀ k, MapsTo (N.response k) {y | ∀ j, 0 < y j} {z | ∀ i, 0 < z i}) :
    ContDiffOn ℝ 1 N.reference {d | ∀ j, 0 < d j} ∧
      MapsTo N.reference {d | ∀ j, 0 < d j} {z | ∀ l i, 0 < z l i} := by
  have H (l : Fin (m + 1)) : ContDiffOn ℝ 1 (fun d => N.reference d l) {d | ∀ j, 0 < d j} ∧
      MapsTo (fun d => N.reference d l) {d | ∀ j, 0 < d j} {z | ∀ i, 0 < z i} := by
    induction l using Fin.induction with
    | zero =>
      simp only [reference, Fin.induction_zero]
      exact ⟨contDiff_id.contDiffOn, fun _ h => h⟩
    | succ k ih =>
      simpa only [reference, Fin.induction_succ, Function.comp_def] using
        And.intro ((hs k).comp ih.1 ih.2) ((hp k).comp ih.2)
  exact ⟨contDiffOn_pi.2 fun l => (H l).1, fun _ hd l => (H l).2 hd⟩

/-- Scalar well-posedness means that for each node, each forward-continuous nonnegative
forcing and each nonnegative initial scalar value there exists a nonnegative global solution
with that value, unique on `[0,∞)`. No convergence, rate or absorbing bound is assumed.
Sources: the forward solution convention in Anderson, Joshi and Deshpande, arXiv:2010.13290v3,
Definitions 4.1 and 4.7, imposed here explicitly for forced scalar initial-value problems. -/
def NodeWellPosed (N : Cascade w) : Prop := ∀ k i y, ContinuousOn y (Ici 0) →
  (∀ t ≥ 0, 0 ≤ y t) → ∀ b ≥ (0 : ℝ), ∃ x, x 0 = b ∧ NodePath (N.drift k i) y x ∧
    ∀ z, z 0 = b → NodePath (N.drift k i) y z → EqOn z x (Ici 0)

/-- Scalar well-posedness for forward-continuous nonnegative inputs gives a unique global
layered trajectory for any nonnegative input `d` and any prescribed nonnegative initial
non-input layer states `u`. Uniqueness only concerns times in `[0,∞)`.
Sources: derived by layer recursion for Anderson, Joshi and Deshpande, arXiv:2010.13290v3,
equations (11)–(12) and Definition 4.1. -/
theorem exists_unique_trajectory {N : Cascade w} (hw : N.NodeWellPosed)
    {d : Fin (w 0) → ℝ} (hd : 0 ≤ d) (u : (k : Fin m) → Fin (w k.succ) → ℝ) (hu : 0 ≤ u) :
    ∃ x, N.IsTrajectory d x ∧ (∀ k : Fin m, x k.succ 0 = u k) ∧
      ∀ z, N.IsTrajectory d z → (∀ k : Fin m, z k.succ 0 = u k) →
        ∀ l, EqOn (z l) (x l) (Ici 0) := by
  classical
  let P (l : Fin (m + 1)) := {y : ℝ → Fin (w l) → ℝ //
    ContinuousOn y (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ y t}
  have next (k : Fin m) (y : P k.castSucc) : ∃ z : P k.succ, z.val 0 = u k ∧
      ∀ i, NodePath (N.drift k i) y.val (fun t => z.val t i) ∧
        ∀ v, v 0 = u k i → NodePath (N.drift k i) y.val v →
          EqOn v (fun t => z.val t i) (Ici 0) := by
    choose g hg0 hg hguniq using fun i => hw k i y.val y.property.1 y.property.2 _ (hu k i)
    exact ⟨⟨fun t i => g i t, continuousOn_pi.2 (fun i t ht => (hg i t ht).2.continuousWithinAt),
      fun t ht i => (hg i t ht).1⟩, funext hg0, fun i => ⟨hg i, hguniq i⟩⟩
  let X : (l : Fin (m + 1)) → P l := Fin.induction ⟨fun _ => d, continuousOn_const, fun _ _ => hd⟩
    fun k y => (next k y).choose
  have hzero : (X 0).val = fun _ => d := by simp only [X, Fin.induction_zero]
  have hstep (k : Fin m) : (X k.succ).val 0 = u k ∧
      ∀ i, NodePath (N.drift k i) (X k.castSucc).val (fun t => (X k.succ).val t i) ∧
        ∀ v, v 0 = u k i → NodePath (N.drift k i) (X k.castSucc).val v →
          EqOn v (fun t => (X k.succ).val t i) (Ici 0) := by
    simpa only [X, Fin.induction_succ] using (next k (X k.castSucc)).choose_spec
  refine ⟨fun l => (X l).val, ⟨fun t _ => congrFun hzero t, fun k i => ((hstep k).2 i).1⟩,
    fun k => (hstep k).1, ?_⟩
  intro z hz hz0 l
  induction l using Fin.induction with
  | zero => exact fun t ht => (hz.1 t ht).trans (congrFun hzero t).symm
  | succ k ih =>
    intro t ht
    funext i
    apply ((hstep k).2 i).2 (fun s => z k.succ s i) (congrFun (hz0 k) i) _ ht
    intro s hs
    simpa only [ih hs] using hz.2 k i s hs

/-- Consider a finite cascade with well-posed forced scalar equations, a frozen-input limiting
witness for every node and nonnegative input, exponentially feed-forward nodes, and superlinear
tails uniform on compact input sets. Suppose each proposed response on nonnegative inputs is
`φ(∑ⱼ Wᵢⱼ yⱼ + βᵢ)` for a continuous monotone nonnegative activation `φ`. Then for each fixed
nonnegative input `d`, one compact nonnegative joint-state set and one positive time work for
all initial conditions. For every nonnegative initial state the unique forward solution tends
at each layer to the recursively evaluated hard-wired network output. No global unit-prefactor
exponential estimate or input-independent compact absorber is claimed.
Sources: repaired form of Anderson, Joshi and Deshpande, arXiv:2010.13290v3, equations (5),
(11)–(12), Definitions 4.1, 4.4–4.7, and Theorem 4.8. The quantifier repair is derived here. -/
theorem implements_network {N : Cascade w} (hw : N.NodeWellPosed) (hf : N.FrozenLimits)
    (hff : N.FeedForward) (ht : N.SuperlinearTails) (φ : ContinuousOrderHom ℝ NNReal)
    (W : (k : Fin m) → Fin (w k.succ) → Fin (w k.castSucc) → ℝ)
    (β : (k : Fin m) → Fin (w k.succ) → ℝ)
    (hmatch : ∀ k y, 0 ≤ y → ∀ i, N.response k y i = φ ((∑ j, W k i j * y j) + β k i))
    {d : Fin (w 0) → ℝ} (hd : 0 ≤ d) :
    let a : (l : Fin (m + 1)) → Fin (w l) → ℝ := Fin.induction d
      (fun k y i => (φ ((∑ j, W k i j * y j) + β k i) : ℝ))
    (∃ K : Set ((l : Fin (m + 1)) → Fin (w l) → ℝ), IsCompact K ∧ K ⊆ Ici 0 ∧
      ∃ T > (0 : ℝ), ∀ x, N.IsTrajectory d x → ∀ t ≥ T, (fun l => x l t) ∈ K) ∧
    ∀ u : (k : Fin m) → Fin (w k.succ) → ℝ, 0 ≤ u → ∃ x, N.IsTrajectory d x ∧
      (∀ k : Fin m, x k.succ 0 = u k) ∧
      (∀ z, N.IsTrajectory d z → (∀ k : Fin m, z k.succ 0 = u k) →
        ∀ l, EqOn (z l) (x l) (Ici 0)) ∧ ∀ l, Tendsto (x l) atTop (𝓝 (a l)) := by
  let a : (l : Fin (m + 1)) → Fin (w l) → ℝ := Fin.induction d
    (fun k y i => (φ ((∑ j, W k i j * y j) + β k i) : ℝ))
  have ha (l : Fin (m + 1)) : N.reference d l = a l ∧ 0 ≤ a l := by
    induction l using Fin.induction with
    | zero => simpa only [a, reference, Fin.induction_zero] using And.intro (Eq.refl d) hd
    | succ k ih =>
      have hstep : a k.succ = fun i => (φ ((∑ j, W k i j * a k.castSucc j) + β k i) : ℝ) := by
        simp only [a, Fin.induction_succ]
      rw [hstep]
      change N.response k (N.reference d k.castSucc) = _ ∧ _
      rw [ih.1]
      exact ⟨funext (hmatch k _ ih.2), fun i => (φ _).property⟩
  refine ⟨input_dependent_absorption ht hd, ?_⟩
  intro u hu
  obtain ⟨x, hx, h0, huniq⟩ := exists_unique_trajectory hw hd u hu
  refine ⟨x, hx, h0, huniq, fun l => ?_⟩
  change Tendsto (x l) atTop (𝓝 (a l))
  rw [← (ha l).1]
  exact (tracks_reference hf hff hd hx l).tendsto

end Cascade
end ReliableActivation
