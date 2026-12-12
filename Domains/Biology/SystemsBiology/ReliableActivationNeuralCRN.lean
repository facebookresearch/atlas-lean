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
public import MathlibExt.Analysis.Asymptotics.ExponentialTracking
public import MathlibExt.Analysis.ODE.SuperlinearAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Input dependence of compact absorption for a smoothed-ReLU node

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
Sources: consequence of Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Definition 4.7(1). -/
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
    | zero => exact ⟨0, le_rfl, d, fun x hx t ht => hx.1 t ht ▸ ⟨hd, le_rfl⟩⟩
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
      · exact (add_le_add_left (hsum i) S).trans ht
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

end Cascade
end ReliableActivation
