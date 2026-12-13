/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Domains.Biology.Neuroscience.ThresholdLinear.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.ScalarRelaxation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Stability of acyclic threshold-linear networks

Consider finitely many populations on an acyclic digraph. Let `Wᵢⱼ = 0` unless the graph
has an edge `j → i`; on an edge the real weight can have either sign. For any constant real
bias `b`, the autonomous unit-leak equation is `xᵢ′ = −xᵢ + max (0, ∑ⱼ Wᵢⱼ xⱼ + bᵢ)`.
In topological order each population solves a scalar forced relaxation driven by earlier
populations. Rectification is 1-Lipschitz even at zero: the stability proof does not
differentiate it or require any population to reach equilibrium in finite time.

Source: Zang, Liu, Helson and Kumar (2024), equation (1), Theorem 1 and Appendix 1,
<https://doi.org/10.7554/eLife.88777>.
-/

public section

open Set Filter Topology Real MeasureTheory
open MathlibExt.Biology.Dynamics.FeedForwardLoop

namespace Domains.Biology.Neuroscience.ThresholdLinear

variable {V : Type*} [Fintype V] {G : Digraph V} {W : Matrix V V ℝ} {b : V → ℝ}

omit [Fintype V] in
private theorem feedForward [Finite V] {A : Type*} [Inhabited A] (hg : G.IsAcyclic)
    (F : V → (V → A) → A)
    (locality : ∀ i x y, (∀ j, G.Adj j i → x j = y j) → F i x = F i y) :
    ∃ x : V → A, ∀ i, x i = F i x := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := hg.exists_isTopologicalOrder
  let wf := (measure (fun i => (σ i).val)).wf
  let step (i : V) (get : ∀ j, (σ j).val < (σ i).val → A) : A :=
    F i fun j => if h : (σ j).val < (σ i).val then get j h else default
  refine ⟨wf.fix step, fun i => ?_⟩
  rw [WellFounded.fix_eq wf step i]
  apply locality
  intro j hj
  simp [show (σ j).val < (σ i).val from hσ hj]

private theorem weightedSum_congr (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    (i : V) (x y : V → ℝ) (h : ∀ j, G.Adj j i → x j = y j) :
    (∑ j, W i j * x j) = ∑ j, W i j * y j := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : G.Adj j i
  · rw [h j hj]
  · rw [hs i j hj, zero_mul, zero_mul]

private theorem drive_congr (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    (i : V) (x y : V → ℝ) (h : ∀ j, G.Adj j i → x j = y j) :
    drive W b x i = drive W b y i := by
  simp only [drive, weightedSum_congr hs i x y h]

private noncomputable def response (W : Matrix V V ℝ) (b a : V → ℝ) (i : V)
    (x : V → C(ℝ, ℝ)) : C(ℝ, ℝ) := by
  let P := fun t => drive W b (fun j => x j t) i
  have hp : Continuous P := by unfold P drive; fun_prop
  exact ⟨relaxation 1 P (a i), continuous_iff_continuousAt.mpr fun _ =>
    (hasDerivAt_relaxation _ hp.intervalIntegrable hp.continuousAt).continuousAt⟩

private theorem exists_path (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    (a : V → ℝ) : ∃ x, x 0 = a ∧ IsIntegralCurveOn x (fun _ => field W b) (Ici 0) ∧
      (0 ≤ a → ∀ t ≥ (0 : ℝ), 0 ≤ x t) := by
  obtain ⟨y, hy⟩ := feedForward hg (response W b a) (by
    intro i u v h
    have hP : (fun t => drive W b (fun j => u j t) i) =
        fun t => drive W b (fun j => v j t) i := funext fun t =>
      drive_congr hs i _ _ fun j hj => congrArg (fun f : C(ℝ, ℝ) => f t) (h j hj)
    apply ContinuousMap.ext
    intro t
    change relaxation 1 _ _ _ = relaxation 1 _ _ _
    rw [hP])
  let x := fun t i => y i t
  have hform (i : V) : (fun t => x t i) = relaxation 1 (fun t => drive W b (x t) i) (a i) :=
    congrArg DFunLike.coe (hy i)
  refine ⟨x, funext (fun i => ?_), ?_, ?_⟩
  · simpa [relaxation] using congrFun (hform i) 0
  · intro t _
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hp : Continuous fun s => drive W b (x s) i := by unfold drive x; fun_prop
    have hh := hasDerivAt_relaxation (α := 1) (a i) hp.intervalIntegrable (hp.continuousAt (x := t))
    rw [← hform i] at hh
    simpa only [field, one_mul, sub_eq_neg_add] using hh.hasDerivWithinAt (s := Ici 0)
  · intro ha t ht i
    change 0 ≤ x t i
    rw [congrFun (hform i) t]
    apply add_nonneg (mul_nonneg (ha i) (exp_pos _).le)
    exact intervalIntegral.integral_nonneg ht fun s _ =>
      mul_nonneg (exp_pos _).le (le_max_left _ _)

private theorem exists_envelope (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0) :
    ∃ d : V → ℝ, (∀ i, 1 ≤ d i) ∧ ∀ i, d i = 1 + 2 * ∑ j, |W i j| * d j := by
  let A : Matrix V V ℝ := fun i j => |W i j|
  have hA (i j) (h : ¬ G.Adj j i) : A i j = 0 := by simp [A, hs i j h]
  obtain ⟨d, hd⟩ := feedForward hg (fun i x => 1 + 2 * ∑ j, A i j * x j) (by
    intro i x y h
    rw [weightedSum_congr hA i x y h])
  refine ⟨d, ?_, hd⟩
  intro i
  induction i using (Digraph.isAcyclic_iff_wellFounded.mp hg).induction with
  | h i ih =>
    rw [hd i]
    have hn : 0 ≤ ∑ j, A i j * d j := Finset.sum_nonneg fun j _ => by
      by_cases h : G.Adj j i
      · exact mul_nonneg (abs_nonneg _) (zero_le_one.trans (ih j h))
      · simp [hA i j h]
    linarith

private theorem drive_diff_le (i : V) (x y : V → ℝ) :
    |drive W b x i - drive W b y i| ≤ ∑ j, |W i j| * |x j - y j| := by
  let u := (∑ j, W i j * x j) + b i
  let v := (∑ j, W i j * y j) + b i
  have hmax : |max 0 u - max 0 v| ≤ |u - v| := by
    grind [abs_le, le_abs_self, neg_le_abs]
  calc
    _ ≤ |u - v| := hmax
    _ = |∑ j, W i j * (x j - y j)| := by simp [u, v, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j, |W i j| * |x j - y j| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun j => W i j * (x j - y j)) Finset.univ

private theorem leak_barrier {z p : ℝ → ℝ} {c : ℝ} (hz₀ : z 0 ≤ c)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (-z t + p t) (Ici 0) t)
    (hp : ∀ t ≥ 0, p t ≤ c / 2 * exp (-(t / 2))) :
    ∀ t ≥ 0, z t ≤ c * exp (-(t / 2)) := by
  let f := fun t => exp t * z t - c * exp (t / 2)
  let df := fun t => exp t * p t - c / 2 * exp (t / 2)
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt f (df t) (Ici 0) t := by
    have he := ((hasDerivAt_id' t).div_const 2).exp
    convert (((Real.hasDerivAt_exp t).hasDerivWithinAt.mul (hz t ht)).sub
      (he.const_mul c).hasDerivWithinAt) using 1
    dsimp [df]
    ring
  have he (t : ℝ) : exp t * exp (-(t / 2)) = exp (t / 2) := by
    rw [← exp_add]; congr 1; ring
  have hm : AntitoneOn f (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset) (by
      intro t ht
      have hh := mul_le_mul_of_nonneg_left (hp t (interior_subset ht)) (exp_pos t).le
      rw [mul_left_comm, he] at hh
      dsimp [df]; linarith)
  intro t ht
  have h := hm (le_refl 0 : 0 ∈ Ici (0 : ℝ)) ht ht
  simp only [f, exp_zero, zero_div, one_mul, mul_one] at h
  apply (mul_le_mul_iff_right₀ (exp_pos t)).mp
  rw [mul_left_comm, he]
  linarith

private theorem abs_leak_barrier {z p : ℝ → ℝ} {c : ℝ} (hz₀ : |z 0| ≤ c)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (-z t + p t) (Ici 0) t)
    (hp : ∀ t ≥ 0, |p t| ≤ c / 2 * exp (-(t / 2))) :
    ∀ t ≥ 0, |z t| ≤ c * exp (-(t / 2)) := by
  have hu := leak_barrier ((le_abs_self _).trans hz₀) hz
    (fun t ht => (le_abs_self _).trans (hp t ht))
  have hl := leak_barrier (z := fun t => -z t) (p := fun t => -p t)
    ((neg_le_abs _).trans hz₀) (fun t ht => by
      convert (hz t ht).neg using 1; ring)
    (fun t ht => (neg_le_abs _).trans (hp t ht))
  intro t ht
  exact abs_le.mpr ⟨neg_le.mp (hl t ht), hu t ht⟩

private theorem coordinate_bound (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    {d : V → ℝ} (hd₁ : ∀ i, 1 ≤ d i) (hd : ∀ i, d i = 1 + 2 * ∑ j, |W i j| * d j)
    {x y : ℝ → V → ℝ} (hx : IsIntegralCurveOn x (fun _ => field W b) (Ici 0))
    (hy : IsIntegralCurveOn y (fun _ => field W b) (Ici 0)) :
    ∀ i t, 0 ≤ t → |x t i - y t i| ≤ d i * dist (x 0) (y 0) * exp (-(t / 2)) := by
  let D := dist (x 0) (y 0)
  have hD : 0 ≤ D := dist_nonneg
  intro i
  induction i using (Digraph.isAcyclic_iff_wellFounded.mp hg).induction with
  | h i ih =>
    apply abs_leak_barrier (p := fun t => drive W b (x t) i - drive W b (y t) i)
    · have h := (dist_pi_le_iff hD).mp (le_refl D) i
      exact h.trans (le_mul_of_one_le_left hD (hd₁ i))
    · intro t ht
      have dx := hasDerivWithinAt_pi.mp (hx t ht) i
      have dy := hasDerivWithinAt_pi.mp (hy t ht) i
      convert dx.sub dy using 1
      unfold field; ring
    · intro t ht
      let E := exp (-(t / 2))
      calc
        _ ≤ ∑ j, |W i j| * |x t j - y t j| := drive_diff_le i _ _
        _ ≤ ∑ j, |W i j| * (d j * D * E) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hji : G.Adj j i
          · exact mul_le_mul_of_nonneg_left (ih j hji t ht) (abs_nonneg _)
          · simp [hs i j hji]
        _ = (∑ j, |W i j| * d j) * D * E := by simp [Finset.sum_mul, mul_assoc]
        _ ≤ d i * D / 2 * E := by
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          have hh : (∑ j, |W i j| * d j) ≤ d i / 2 := by linarith [hd i]
          linarith [mul_le_mul_of_nonneg_right hh hD]

/-- On a finite acyclic digraph, if the real weights vanish off its edges and the bias is
constant, all forward threshold-linear solutions obey a common exponential separation bound in
the ordinary sup metric. The prefactor depends on the network, not on the initial rates. -/
theorem exponential_separation (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    (b : V → ℝ) : ∃ K > (0 : ℝ), ∀ x y,
      IsIntegralCurveOn x (fun _ => field W b) (Ici 0) →
      IsIntegralCurveOn y (fun _ => field W b) (Ici 0) →
      ∀ t ≥ (0 : ℝ), dist (x t) (y t) ≤ K * dist (x 0) (y 0) * exp (-(t / 2)) := by
  obtain ⟨d, hd₁, hd⟩ := exists_envelope hg hs
  have hn j : 0 ≤ d j := zero_le_one.trans (hd₁ j)
  let K := 1 + ∑ j, d j
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hn j)
  refine ⟨K, hK, ?_⟩
  intro x y hx hy t ht
  apply (dist_pi_le_iff (mul_nonneg (mul_nonneg hK.le dist_nonneg) (exp_pos _).le)).mpr
  intro i
  have hi : d i ≤ K := by
    have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => hn j) (Finset.mem_univ i)
    dsimp [K]; linarith
  exact (coordinate_bound hg hs hd₁ hd hx hy i t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi dist_nonneg) (exp_pos _).le)

/-- For any real initial rates and constant real bias on a finite acyclic graph, with arbitrary
real weights zero off its edges, the unit-leak threshold-linear ODE has a global forward
solution. Every other forward solution with those initial rates agrees on `[0, ∞)`.
Nonnegative initial rates remain nonnegative there. -/
theorem forward_wellposed (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    (b a : V → ℝ) : ∃ x, x 0 = a ∧ IsIntegralCurveOn x (fun _ => field W b) (Ici 0) ∧
      (0 ≤ a → ∀ t ≥ 0, 0 ≤ x t) ∧
      ∀ y, y 0 = a → IsIntegralCurveOn y (fun _ => field W b) (Ici 0) → EqOn y x (Ici 0) := by
  obtain ⟨x, hx₀, hx, hn⟩ := exists_path (b := b) hg hs a
  obtain ⟨_, _, bound⟩ := exponential_separation hg hs b
  refine ⟨x, hx₀, hx, hn, ?_⟩
  intro y hy₀ hy t ht
  have h := bound y x hy hx t ht
  simpa [hy₀, hx₀] using h

private theorem stationary {e : V → ℝ} (he : field W b e = 0) :
    IsIntegralCurveOn (fun _ => e) (fun _ => field W b) (Ici 0) := by
  intro t _
  change HasDerivWithinAt (fun _ : ℝ => e) (field W b e) (Ici 0) t
  rw [he]
  exact (hasDerivAt_const t e).hasDerivWithinAt

/-- For a finite acyclic graph and any real interaction weights that vanish off its edges,
with constant real bias and unit leak, there is a unique field zero. It is Lyapunov stable
in the ordinary sup metric and attracts all forward trajectories, including those starting at
negative coordinates. -/
theorem acyclic_stability (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    (b : V → ℝ) : ∃ e, GloballyStableEquilibrium W b e ∧ ∀ z, field W b z = 0 → z = e := by
  obtain ⟨e, he⟩ := feedForward hg (fun i x => drive W b x i) (drive_congr hs)
  have hz : field W b e = 0 := funext fun i => by simp [field, ← he i]
  have hconst := stationary hz
  obtain ⟨K, hK, hbound⟩ := exponential_separation hg hs b
  have bound {x} (hx : IsIntegralCurveOn x (fun _ => field W b) (Ici 0)) {t} (ht : 0 ≤ t) :
      dist (x t) e ≤ K * dist (x 0) e * exp (-(t / 2)) := hbound x _ hx hconst t ht
  have attracts {x} (hx : IsIntegralCurveOn x (fun _ => field W b) (Ici 0)) :
      Tendsto x atTop (𝓝 e) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop 0).mono fun t ht => bound hx ht)
    simpa only [mul_zero, Function.comp_apply, id_eq] using hlim.const_mul (K * dist (x 0) e)
  refine ⟨e, ⟨hz, ?_, fun _ hx => attracts hx⟩, fun z h => tendsto_const_nhds_iff.mp
    (attracts (stationary h))⟩
  intro ε hε
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  intro x hx hδ t ht
  have he₁ : exp (-(t / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact (bound hx ht).trans_lt ((mul_le_of_le_one_right (mul_nonneg hK.le dist_nonneg) he₁).trans_lt
    (by linarith [(lt_div_iff₀ hK).mp hδ]))

omit [Fintype V] in
/-- For a directed excitatory/inhibitory network with strictly positive magnitudes on edges,
the nonzero entries of the physical matrix are exactly the directed connections `j → i`. -/
theorem signedWeights_ne_zero_iff (G : Digraph V) (inh : V → Bool) (w : Matrix V V ℝ)
    (hw : ∀ i j, G.Adj j i → 0 < w i j) (i j : V) :
    signedWeights G inh w i j ≠ 0 ↔ G.Adj j i := by
  classical
  by_cases h : G.Adj j i
  · cases hi : inh j <;> simp [signedWeights, h, hi, (hw i j h).ne']
  · simp [signedWeights, h]

/-- **Acyclic threshold-linear network theorem** (Zang et al., Theorem 1). On a finite
acyclic digraph let every edge `j → i` have positive magnitude, take its sign from
the presynaptic population `j`, and set nonedge weights to zero. With any constant real bias
and unit leak, every real initial state gives a unique solution on nonnegative time,
the nonnegative orthant is invariant, and there is just one equilibrium. It is Lyapunov
stable in the ordinary sup metric and attracts every forward solution. -/
theorem signed_acyclic_network (hg : G.IsAcyclic) (inh : V → Bool)
    (w : Matrix V V ℝ) (hw : ∀ i j, G.Adj j i → 0 < w i j) (b : V → ℝ) :
    let W := signedWeights G inh w
    (∀ a, ∃ x, x 0 = a ∧ IsIntegralCurveOn x (fun _ => field W b) (Ici 0) ∧
      (0 ≤ a → ∀ t ≥ 0, 0 ≤ x t) ∧
      ∀ y, y 0 = a → IsIntegralCurveOn y (fun _ => field W b) (Ici 0) → EqOn y x (Ici 0)) ∧
    ∃ e, GloballyStableEquilibrium W b e ∧ ∀ z, field W b z = 0 → z = e := by
  intro W
  have hs (i j : V) (h : ¬ G.Adj j i) : W i j = 0 := by
    by_contra hn
    exact h ((signedWeights_ne_zero_iff G inh w hw i j).mp hn)
  exact ⟨forward_wellposed hg hs b, acyclic_stability hg hs b⟩

/-- **Unique globally asymptotically stable fixed point of an acyclic
threshold-linear network** (Zang-Liu-Helson-Kumar 2024, Theorem 1: "If `G`
contains no directed cycle, then for any positive weights and any inputs `b`,
`TLN(W, b)` has a unique globally asymptotically stable fixed point"). On a
finite vertex type `V` (the source's nodes `[n] = {1, …, n}`) with an acyclic
digraph `G`, give every edge `j → i` a strictly positive magnitude `w i j`,
signed by its source `j` (`-w i j` when `j` is inhibitory, `+w i j` otherwise;
`W = signedWeights G inhibitory w`, zero off `G`). For any constant real bias
`b`, the unit-leak threshold-linear field `field` has exactly one zero `e`, and
`e` is globally asymptotically stable (`GloballyStableEquilibrium`: a field
zero, Lyapunov stable, and attracting every forward solution from every real
initial state). In particular, convergence of every trajectory to a single
fixed point leaves no room for sustained oscillations, whatever the signs and
strengths of the connections.

Source: J. Zang, S. Liu, P. Helson and A. Kumar, "Structural constraints on the
emergence of oscillations in multi-population neural networks", eLife 13 (2024)
RP88777, equation (1) and Theorem 1 with its proof,
https://doi.org/10.7554/eLife.88777, PMCID PMC10937037. -/
theorem unique_globally_stable_fixed_point
    {V : Type*} [Fintype V] (G : Digraph V) (hg : G.IsAcyclic)
    (inhibitory : V → Bool) (w : Matrix V V ℝ)
    (hw : ∀ i j, G.Adj j i → 0 < w i j) (b : V → ℝ) :
    let W := signedWeights G inhibitory w
    ∃ e, GloballyStableEquilibrium W b e ∧ ∀ z, field W b z = 0 → z = e :=
  (signed_acyclic_network hg inhibitory w hw b).2

/-- A forward solution on a finite acyclic graph with constant bias and real weights zero
off its edges, repeating after a fixed positive time at *every nonnegative time*, is constant
on the forward half-line. Convergence alone does not rule out a nonmonotone transient. -/
theorem periodic_eq_initial (hg : G.IsAcyclic) (hs : ∀ i j, ¬ G.Adj j i → W i j = 0)
    {x : ℝ → V → ℝ} (hx : IsIntegralCurveOn x (fun _ => field W b) (Ici 0)) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t ≥ 0, x (t + T) = x t) : EqOn x (fun _ => x 0) (Ici 0) := by
  obtain ⟨e, he, _⟩ := acyclic_stability hg hs b
  have eq (t : ℝ) (ht : 0 ≤ t) : x t = e := by
    have rep (n : ℕ) : x (T * n + t) = x t := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, add_right_comm, hper _ (by positivity), ih]
    have htime : Tendsto (fun n : ℕ => T * n + t) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hT).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds_iff.mp (((he.2.2 x hx).comp htime).congr fun n => rep n)
  exact fun t ht => (eq t ht).trans (eq 0 le_rfl).symm

end Domains.Biology.Neuroscience.ThresholdLinear
