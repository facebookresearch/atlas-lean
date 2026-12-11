/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplexInwardField
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UrysohnsLemma
import MathlibExt.Topology.Continuum.MinimalTransversal

/-!
# Multi-population replicator dynamics with mutation toward a fixed profile

Each population has its own finite strategy set. A state assigns it a probability distribution,
and a payoff is a real-valued function of the entire profile, population and strategy. Interior
always means *relative* interior: every strategy has positive weight. The existence and payoff
estimates only require continuity or less; own-population independence is used precisely in
passing from the pure-strategy inequalities to the payoff of an actual unilateral deviation.
-/

@[expose] public section

namespace PopulationDynamics.ReplicatorMutator

open Convexity Filter Set
open scoped Topology

variable {ι : Type*} {S : ι → Type*} [∀ i, Fintype (S i)]

/-- For finite strategy sets, at profile `x` the average payoff in population `i` is the sum
of strategy payoffs `f x i h` weighted by the probabilities `(x i).weights h`.

Sources: Bauer, Broom and Alonso, arXiv:1905.07839v2, §2, immediately before (RD). -/
noncomputable def meanPayoff (f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (x : ∀ i, StdSimplex ℝ (S i)) (i : ι) : ℝ := ∑ h, (x i).weights h * f x i h

/-- For finite strategy sets, payoff `f`, reference profile `c`, real rate `M` and profile `x`,
the field has coordinates `xᵢₕ (fᵢₕ(x) - f̄ᵢ(x)) + M (cᵢₕ - xᵢₕ)`. At `M = 0` this is the
unmutated field. The formula is defined for all rates; mutation sequences use positive rates.

Sources: Bauer, Broom and Alonso, arXiv:1905.07839v2, §3.1, equation (RMD). -/
noncomputable def field (f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (c : ∀ i, StdSimplex ℝ (S i)) (M : ℝ) (x : ∀ i, StdSimplex ℝ (S i)) (i : ι) (h : S i) : ℝ :=
  (x i).weights h * (f x i h - meanPayoff f x i) + M * ((c i).weights h - (x i).weights h)

variable {f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ} {c x : ∀ i, StdSimplex ℝ (S i)}
  {M : ℝ}

private theorem continuous_meanPayoff (hf : ∀ i h, Continuous fun y => f y i h) (i : ι) :
    Continuous fun y => meanPayoff f y i :=
  continuous_finsetSum _ fun h _ =>
    (((StdSimplex.continuous_weights_apply ℝ h).comp (continuous_apply i)).mul (hf i h))

private theorem exists_interior_equilibrium_variable [Finite ι] [∀ i, Nonempty (S i)]
    (hf : ∀ i h, Continuous fun y => f y i h)
    (d : (∀ i, StdSimplex ℝ (S i)) → ∀ i, StdSimplex ℝ (S i)) (hd : Continuous d)
    (hc : ∀ y i h, 0 < (d y i).weights h) (hM : 0 < M) :
    ∃ x, (∀ i h, 0 < (x i).weights h) ∧ ∀ i h, field f (d x) M x i h = 0 := by
  apply StdSimplex.exists_interior_zero_of_inward
  · intro i h
    have hw : Continuous fun y : ∀ j, StdSimplex ℝ (S j) => (y i).weights h :=
      (StdSimplex.continuous_weights_apply ℝ h).comp (continuous_apply i)
    exact (hw.mul ((hf i h).sub (continuous_meanPayoff hf i))).add
      (continuous_const.mul ((hw.comp hd).sub hw))
  · intro y i
    simp only [field, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, (y i).total_of_fintype, (d y i).total_of_fintype,
      one_mul, mul_one, sub_self, add_zero, meanPayoff]
  · intro y i h hy
    simpa [field, hy] using mul_pos hM (hc y i h)

/-- In finitely many populations with finite nonempty strategy sets, for coordinatewise
continuous payoffs, strictly positive reference weights and a positive mutation rate, the field
has a rest point with every weight strictly positive.

Sources: Bauer, Broom and Alonso, arXiv:1905.07839v2, Lemma 3.3; continuity suffices here. -/
theorem exists_interior_equilibrium [Finite ι] [∀ i, Nonempty (S i)]
    (hf : ∀ i h, Continuous fun y => f y i h) (hc : ∀ i h, 0 < (c i).weights h) (hM : 0 < M) :
    ∃ x, (∀ i h, 0 < (x i).weights h) ∧ ∀ i h, field f c M x i h = 0 :=
  exists_interior_equilibrium_variable hf (fun _ => c) continuous_const (fun _ => hc) hM

/-- With finite strategy sets, strictly positive reference weights and rate `M > 0`, at any
rest point every frequency is positive and each strategy's excess over its population mean is
strictly less than `M`. No regularity of the payoffs is required for these pointwise statements.

Sources: Bauer, Broom and Alonso, arXiv:1905.07839v2, Lemma 3.5 and §3.3. -/
theorem interior_and_advantage_lt (hc : ∀ i h, 0 < (c i).weights h) (hM : 0 < M)
    (hx : ∀ i h, field f c M x i h = 0) (i : ι) (h : S i) :
    0 < (x i).weights h ∧ f x i h - meanPayoff f x i < M := by
  have he := hx i h
  unfold field at he
  have hp := mul_pos hM (hc i h)
  have hh : 0 < (x i).weights h := by
    by_contra! hn
    have heq := le_antisymm hn ((x i).weights_nonneg h)
    rw [heq, zero_mul, zero_add, sub_zero] at he
    exact hp.ne' he
  refine ⟨hh, ?_⟩
  by_contra! hge
  have := mul_le_mul_of_nonneg_left hge hh.le
  nlinarith

/-- For finite strategy sets and continuous payoff coordinates, take a fixed strictly positive
reference, positive rates tending to zero, and a sequence of rest points for those rates.
At every accumulation point, each strategy earns at most its population average.

Sources: Bauer, Broom and Alonso, arXiv:1905.07839v2, Corollary 3.6 and the remark after
Definition 2.1 (the componentwise Nash condition). -/
theorem advantage_nonpos_of_clusterPt (hf : ∀ i h, Continuous fun y => f y i h)
    (hc : ∀ i h, 0 < (c i).weights h) {r : ℕ → ℝ} {u : ℕ → ∀ i, StdSimplex ℝ (S i)}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hu : ∀ n i h, field f c (r n) (u n) i h = 0) (hx : MapClusterPt x atTop u)
    (i : ι) (h : S i) : f x i h - meanPayoff f x i ≤ 0 := by
  let g (y : ∀ i, StdSimplex ℝ (S i)) := f y i h - meanPayoff f y i
  have hg : Continuous g := (hf i h).sub (continuous_meanPayoff hf i)
  by_contra! hpos
  let a := g x / 2
  have ha : 0 < a := half_pos hpos
  have hnear : ∀ᶠ y in 𝓝 x, a < g y :=
    hg.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨n, hn, hn'⟩ := ((hx.frequently hnear).and_eventually
    (hr0.eventually (gt_mem_nhds ha))).exists
  exact (not_lt_of_ge hn.le) ((interior_and_advantage_lt hc (hr n) (hu n) i h).2.trans hn')

/-- With finite strategy sets and continuous payoffs unchanged in a population when that
population alone changes its distribution, let positive rates tend to zero at a fixed strictly
positive reference profile. At any accumulation point of rest points, replacing one population's
distribution by any alternative cannot increase its average payoff.

Sources: Bauer, Broom and Alonso, arXiv:1905.07839v2, Definition 2.1 and Corollary 3.6. -/
theorem nash_of_clusterPt [DecidableEq ι] (hf : ∀ i h, Continuous fun y => f y i h)
    (hind : ∀ y i (q : StdSimplex ℝ (S i)) h, f (Function.update y i q) i h = f y i h)
    (hc : ∀ i h, 0 < (c i).weights h) {r : ℕ → ℝ} {u : ℕ → ∀ i, StdSimplex ℝ (S i)}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hu : ∀ n i h, field f c (r n) (u n) i h = 0) (hx : MapClusterPt x atTop u)
    (i : ι) (q : StdSimplex ℝ (S i)) :
    meanPayoff f (Function.update x i q) i ≤ meanPayoff f x i := by
  calc meanPayoff f (Function.update x i q) i = ∑ h, q.weights h * f x i h := by
         simp only [meanPayoff, Function.update_self, hind]
       _ ≤ ∑ h, q.weights h * meanPayoff f x i := by
         apply Finset.sum_le_sum
         intro h _
         exact mul_le_mul_of_nonneg_left
           (sub_nonpos.mp (advantage_nonpos_of_clusterPt hf hc hr hr0 hu hx i h))
           (q.weights_nonneg h)
       _ = meanPayoff f x i := by rw [← Finset.sum_mul, q.total_of_fintype, one_mul]

/-- For finite strategy sets, a set of profiles is a mutation limit when it is minimal under
inclusion among compact connected subsets of the componentwise Nash set `E` meeting, for every
strictly positive target `c`, some limit of rest points for that same `c` at positive rates tending
to zero. The sequence, rates, and point of the set may each depend on `c`.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definitions 3.2 and 4.1,
DOI 10.1098/rspa.2019.0355. The published definition explicitly requires containment in `E`. -/
def IsMutationLimit (f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (X : Set (∀ i, StdSimplex ℝ (S i))) : Prop :=
  Minimal (fun K => K ⊆ {y | ∀ i h, f y i h ≤ meanPayoff f y i} ∧ IsCompact K ∧ IsConnected K ∧
    ∀ c : ∀ i, StdSimplex ℝ (S i),
    (∀ i h, 0 < (c i).weights h) → ∃ x ∈ K, ∃ (r : ℕ → ℝ) (u : ℕ → ∀ i, StdSimplex ℝ (S i)),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ n i h, field f c (r n) (u n) i h = 0) ∧
      Tendsto u atTop (𝓝 x)) X

/-- With finite strategy sets, if the componentwise Nash set is finite then every mutation limit
is a singleton. This statement uses the published definition, in which the whole connected set
lies in the Nash set, not merely the limits selected for individual targets.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Corollary 4.4
(singleton assertion), DOI 10.1098/rspa.2019.0355. -/
theorem eq_singleton_of_finite_nash
    (hE : {y | ∀ i h, f y i h ≤ meanPayoff f y i}.Finite)
    {X : Set (∀ i, StdSimplex ℝ (S i))} (hX : IsMutationLimit f X) : ∃ x, X = {x} := by
  have hconn := hX.1.2.2.1
  have hfin := hE.subset hX.1.1
  have : ∀ i, T2Space (StdSimplex ℝ (S i)) := fun i =>
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (S i)).t2Space
  have : Finite X := hfin.to_subtype
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
  obtain ⟨x, hx⟩ := hconn.nonempty
  exact ⟨x, (Set.subsingleton_iff_singleton hx).mp
    (fun y hy z hz => congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : X) ⟨z, hz⟩))⟩

end PopulationDynamics.ReplicatorMutator
