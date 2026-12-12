/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplexInwardField
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLin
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

section Existence

private abbrev Profile (S : ι → Type*) := ∀ i, StdSimplex ℝ (S i)

private abbrev Target (S : ι → Type*) :=
  {d : C(Profile S, Profile S) // ∀ x i h, 0 < (d x i).weights h}

private noncomputable def limits (f : Profile S → ∀ i, S i → ℝ) (d : Target S) : Set (Profile S) :=
  (fun x => ((0 : ℝ), x)) ⁻¹' closure {p : ℝ × Profile S |
    0 < p.1 ∧ ∀ i h, field f (d.1 p.2) p.1 p.2 i h = 0}

private theorem limits_closed (d : Target S) : IsClosed (limits f d) :=
  isClosed_closure.preimage (continuous_const.prodMk continuous_id)

omit [∀ i, Fintype (S i)] in
private theorem patch_target [∀ i, Finite (S i)] {s t : Set (Profile S)}
    (hs : IsClosed s) (ht : IsClosed t)
    (hd : Disjoint s t) (a b : Target S) [NormalSpace (Profile S)] :
    ∃ d : Target S, (∀ x ∈ s, d.1 =ᶠ[𝓝 x] a.1) ∧ ∀ x ∈ t, d.1 =ᶠ[𝓝 x] b.1 := by
  obtain ⟨U, V, hoU, hoV, hU, hV, hUV⟩ := normal_separation hs ht hd
  obtain ⟨P, hoP, hsP, hP⟩ := normal_exists_closure_subset hs hoU hU
  obtain ⟨Q, hoQ, htQ, hQ⟩ := normal_exists_closure_subset ht hoV hV
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    isClosed_closure (hUV.mono hP hQ)
  let blend (x : Profile S) (i : ι) := Convexity.convexCombPair (1 - g x) (g x)
    (sub_nonneg.mpr (hg x).2) (hg x).1 (sub_add_cancel _ _) (a.1 x i) (b.1 x i)
  have hweight (x : Profile S) (i : ι) (h : S i) : (blend x i).weights h =
      (1 - g x) * (a.1 x i).weights h + g x * (b.1 x i).weights h := by
    simp [blend, StdSimplex.weights_convexCombPair]
  have hcont : Continuous blend := by
    apply continuous_pi
    intro i
    apply MathlibExt.Topology.BrouwerFixedPoint.continuous_of_continuous_weights
    intro h
    simp only [hweight]
    exact ((continuous_const.sub g.continuous).mul (((StdSimplex.continuous_weights_apply ℝ h).comp
      (continuous_apply i)).comp a.1.continuous)).add (g.continuous.mul
      (((StdSimplex.continuous_weights_apply ℝ h).comp (continuous_apply i)).comp b.1.continuous))
  have hpos (x : Profile S) (i : ι) (h : S i) : 0 < (blend x i).weights h := by
    rw [hweight]
    rcases (hg x).1.eq_or_lt with H | H
    · simpa [← H] using a.2 x i h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hg x).2) (a.2 x i h).le)
        (mul_pos H (b.2 x i h))
  refine ⟨⟨⟨blend, hcont⟩, hpos⟩, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hoP.mem_nhds (hsP hx)] with y hy
    funext i
    apply StdSimplex.ext
    ext h
    change (blend y i).weights h = _
    rw [hweight, show g y = 0 from hg0 (subset_closure hy)]
    ring
  · filter_upwards [hoQ.mem_nhds (htQ hx)] with y hy
    funext i
    apply StdSimplex.ext
    ext h
    change (blend y i).weights h = _
    rw [hweight, show g y = 1 from hg1 (subset_closure hy)]
    ring

variable [Finite ι]

private theorem limits_iff (d : Target S) (x : Profile S) : x ∈ limits f d ↔
    ∃ (r : ℕ → ℝ) (u : ℕ → Profile S), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n i h, field f (d.1 (u n)) (r n) (u n) i h = 0) ∧ Tendsto u atTop (𝓝 x) := by
  have : ∀ i, FirstCountableTopology (StdSimplex ℝ (S i)) := fun i =>
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (S i)).firstCountableTopology
  rw [limits, mem_preimage, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨_, _, fun n => (hz n).1, continuous_fst.continuousAt.tendsto.comp hzx,
      fun n => (hz n).2, continuous_snd.continuousAt.tendsto.comp hzx⟩
  · rintro ⟨r, u, hr, h0, he, hu⟩
    exact ⟨fun n => (r n, u n), fun n => ⟨hr n, he n⟩, h0.prodMk_nhds hu⟩

private theorem limits_local {a b : Target S} {x : Profile S} (h : a.1 =ᶠ[𝓝 x] b.1)
    (hx : x ∈ limits f a) : x ∈ limits f b := by
  obtain ⟨r, u, hr, h0, he, hu⟩ := (limits_iff a x).1 hx
  apply mem_closure_of_tendsto (h0.prodMk_nhds hu)
  filter_upwards [hu.eventually h] with n hn
  exact ⟨hr n, hn ▸ he n⟩

/-- For finitely many populations with finite nonempty strategy sets and coordinatewise
continuous payoffs, there exists a mutation limit: a minimal compact connected subset of the
componentwise Nash set approached by positive-rate equilibria for every interior reference.
No absence of within-population interactions is needed for this componentwise formulation.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Proposition 4.3 and
Appendix B, DOI 10.1098/rspa.2019.0355. The argument here only needs continuity. -/
theorem exists_mutationLimit [∀ i, Nonempty (S i)] (hf : ∀ i h, Continuous fun y => f y i h) :
    ∃ X, IsMutationLimit f X := by
  classical
  have : ∀ i, T2Space (StdSimplex ℝ (S i)) := fun i =>
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (S i)).t2Space
  have : ∀ i, FirstCountableTopology (StdSimplex ℝ (S i)) := fun i =>
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (S i)).firstCountableTopology
  let E : Set (Profile S) := {y | ∀ i h, f y i h ≤ meanPayoff f y i}
  have hE : IsClosed E := by
    simp only [E, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le (hf i h) (continuous_meanPayoff hf i)
  let S₀ := {c : Profile S // ∀ i h, 0 < (c i).weights h}
  let constTarget (c : S₀) : Target S := ⟨ContinuousMap.const _ c.1, fun _ => c.2⟩
  let unif (i : ι) : StdSimplex ℝ (S i) := MathlibExt.Topology.BrouwerFixedPoint.ofFun
    (fun _ => (Fintype.card (S i) : ℝ)⁻¹) (fun _ => by positivity) (by simp [Fintype.card_ne_zero])
  have : Nonempty (Target S) := ⟨constTarget ⟨unif, fun i h => by
    simpa only [unif, MathlibExt.Topology.BrouwerFixedPoint.ofFun_weights, inv_pos] using
      (Nat.cast_pos.mpr (Fintype.card_pos (α := S i)) : 0 < (Fintype.card (S i) : ℝ))⟩⟩
  have hit (d : Target S) : (E ∩ limits f d).Nonempty := by
    let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hr (n) : 0 < r n := by dsimp [r]; positivity
    choose u _ he using fun n =>
      exists_interior_equilibrium_variable hf d.1 d.1.continuous d.2 (hr n)
    obtain ⟨x, k, hk, hu⟩ := CompactSpace.tendsto_subseq u
    have h0 : Tendsto (r ∘ k) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp
      hk.tendsto_atTop
    refine ⟨x, fun i h => sub_nonpos.mp ?_, (limits_iff d x).2
      ⟨r ∘ k, u ∘ k, fun n => hr (k n), h0, fun n => he (k n), hu⟩⟩
    have hg := ((hf i h).sub (continuous_meanPayoff hf i)).continuousAt.tendsto.comp hu
    exact le_of_tendsto_of_tendsto' hg h0 fun n =>
      (interior_and_advantage_lt (d.2 _) (hr (k n)) (he (k n)) i h).2.le
  obtain ⟨K, hKE, hmin⟩ := hE.isCompact.exists_minimal_meeting_closed (limits f) limits_closed hit
  have hc : IsConnected K := IsCompact.connected_of_minimal_meeting_of_patch (limits f)
    (fun s t hs ht hd a b => by
      obtain ⟨d, ha, hb⟩ := patch_target hs.isClosed ht.isClosed hd a b
      exact ⟨d, fun x hx => limits_local (ha x hx.1) hx.2,
        fun x hx => limits_local (hb x hx.1) hx.2⟩)
    hmin
  obtain ⟨X, hXK, hX⟩ := hmin.1.1.exists_minimal_connected_meeting_closed
    (fun c : S₀ => limits f (constTarget c)) (fun c => limits_closed _) hc
    (fun c => hmin.1.2 (constTarget c))
  refine ⟨X, ⟨⟨hXK.trans hKE, hX.1.1, hX.1.2.1, fun c hh => ?_⟩, ?_⟩⟩
  · obtain ⟨x, hx, hl⟩ := hX.1.2.2 ⟨c, hh⟩
    exact ⟨x, hx, (limits_iff (constTarget ⟨c, hh⟩) x).1 hl⟩
  · rintro Y ⟨_, hyc, hyconn, hy⟩ hYX
    apply hX.2 ⟨hyc, hyconn, ?_⟩ hYX
    intro c
    obtain ⟨x, hx, hl⟩ := hy c.1 c.2
    exact ⟨x, hx, (limits_iff (constTarget c) x).2 hl⟩

/-- For finitely many populations with finite nonempty strategy sets and continuous payoffs,
if the componentwise Nash set is finite, at least one singleton is a mutation limit.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Corollary 4.4
(existence assertion), DOI 10.1098/rspa.2019.0355. -/
theorem exists_mutationLimit_singleton_of_finite_nash [∀ i, Nonempty (S i)]
    (hf : ∀ i h, Continuous fun y => f y i h)
    (hE : {y | ∀ i h, f y i h ≤ meanPayoff f y i}.Finite) :
    ∃ x, IsMutationLimit f {x} := by
  obtain ⟨X, hX⟩ := exists_mutationLimit hf
  obtain ⟨x, rfl⟩ := eq_singleton_of_finite_nash hE hX
  exact ⟨x, hX⟩

end Existence

/-- For finite strategy sets, continuous payoff coordinates and a fixed reference profile, any
selection of mutation equilibria for all sufficiently large rates tends to the reference as
the rate tends to infinity. Uniqueness and differentiability of the selection are not needed.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Lemma 3.9 and
Appendix A, equation (A.1); the bound by the unmutated field is derived here. -/
theorem tendsto_reference_atTop (hf : ∀ i h, Continuous fun y => f y i h)
    {u : ℝ → ∀ i, StdSimplex ℝ (S i)} (he : ∀ᶠ m in atTop, ∀ i h, field f c m (u m) i h = 0) :
    Tendsto u atTop (𝓝 c) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (S i)).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro h
  let G (y : ∀ i, StdSimplex ℝ (S i)) := (y i).weights h * (f y i h - meanPayoff f y i)
  have hG : Continuous G :=
    ((StdSimplex.continuous_weights_apply ℝ h).comp (continuous_apply i)).mul
      ((hf i h).sub (continuous_meanPayoff hf i))
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn ⟨c, mem_univ _⟩ hG.abs.continuousOn
  have h0 : Tendsto (fun m : ℝ => |G b| / m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlo := (tendsto_const_nhds (x := (c i).weights h)).sub h0
  have hhi := (tendsto_const_nhds (x := (c i).weights h)).add h0
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have H : ∀ᶠ m in atTop, |(u m i).weights h - (c i).weights h| ≤ |G b| / m := by
    filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with m hm hpos
    have hE : (u m i).weights h - (c i).weights h = G (u m) / m := by
      apply (eq_div_iff hpos.ne').2
      have hzero := hm i h
      unfold field at hzero
      dsimp [G]
      nlinarith only [hzero]
    rw [hE, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hb (mem_univ (u m))) hpos.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [H] with m hm
    have := (abs_le.mp hm).1
    change _ ≤ (u m i).weights h
    linarith
  · filter_upwards [H] with m hm
    have := (abs_le.mp hm).2
    change (u m i).weights h ≤ _
    linarith

/-- Let finitely many populations have finite nonempty strategy sets. Suppose the ambient
payoff map is continuously differentiable on an open neighborhood of the product of simplices.
There is a nonnegative threshold independent of the positive reference profile above which the
field has exactly one rest point. The proof uses a Lipschitz bound on the unmutated field; the
threshold here is not asserted to be the spectral threshold.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Proposition 3.10,
Appendix A, contraction argument in Proposition A.5. -/
theorem exists_unique_high_mutation [Fintype ι] [∀ i, Nonempty (S i)]
    (F : (∀ i, S i → ℝ) → ∀ i, S i → ℝ) {U : Set (∀ i, S i → ℝ)} (hU : IsOpen U)
    (hΔ : ∀ x : ∀ i, StdSimplex ℝ (S i), (fun i h => (x i).weights h) ∈ U)
    (hF : ContDiffOn ℝ 1 F U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : ∀ i, StdSimplex ℝ (S i), (∀ i h, 0 < (c i).weights h) →
      ∀ m > B, ∃! x, ∀ i h, field (fun z => F (fun i h => (z i).weights h)) c m x i h = 0 := by
  classical
  let W (x : ∀ i, StdSimplex ℝ (S i)) (i : ι) (h : S i) := (x i).weights h
  let G (y : ∀ i, S i → ℝ) (i : ι) (h : S i) := y i h * (F y i h - ∑ k, y i k * F y i k)
  have hW : Continuous W := continuous_pi fun i => continuous_pi fun h =>
    (StdSimplex.continuous_weights_apply ℝ h).comp (continuous_apply i)
  have hnear (y) (hy : y ∈ range W) : ContDiffAt ℝ 1 G y := by
    obtain ⟨x, rfl⟩ := hy
    have hF' := hF.contDiffAt (hU.mem_nhds (hΔ x))
    dsimp [G]
    fun_prop
  have hloc : LocallyLipschitzOn (range W) G := by
    intro y hy
    obtain ⟨L, t, ht, hLt⟩ := (hnear y hy).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hLt⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_range hW)
  have hf' : ∀ i h, Continuous fun x => F (W x) i h := by
    intro i h
    have hfW : Continuous (F ∘ W) :=
      continuousOn_univ.mp (hF.continuousOn.comp hW.continuousOn (fun x _ => hΔ x))
    exact (continuous_apply h).comp ((continuous_apply i).comp hfW)
  refine ⟨L, L.coe_nonneg, fun c hc m hm => ?_⟩
  obtain ⟨x, _, hx⟩ := exists_interior_equilibrium hf' hc (L.coe_nonneg.trans_lt hm)
  refine ⟨x, hx, fun y hy => ?_⟩
  have hdiff : G (W y) - G (W x) = m • (W y - W x) := by
    funext i h
    have hy' := hy i h
    have hx' := hx i h
    change W y i h * (F (W y) i h - ∑ k, W y i k * F (W y) i k) +
      m * (W c i h - W y i h) = 0 at hy'
    change W x i h * (F (W x) i h - ∑ k, W x i k * F (W x) i k) +
      m * (W c i h - W x i h) = 0 at hx'
    change G (W y) i h - G (W x) i h = m * (W y i h - W x i h)
    dsimp only [G]
    linarith only [hy', hx']
  have hb := hL.dist_le_mul _ (mem_range_self y) _ (mem_range_self x)
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (L.coe_nonneg.trans_lt hm)] at hb
  have heq : W y = W x := by
    by_contra hn
    exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  funext i
  apply StdSimplex.ext
  ext h
  exact congrFun (congrFun heq i) h

/-- For finite strategy sets, a forward profile curve for payoffs `f`, reference `c` and rate
`M` has, in every coordinate and at every nonnegative time, right-hand-side derivative given by
the replicator–mutator field. At time zero the derivative is relative to the forward time ray.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, equations (RD) and (RMD). -/
def IsForwardOrbit (f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (c : ∀ i, StdSimplex ℝ (S i)) (M : ℝ) (γ : ℝ → ∀ i, StdSimplex ℝ (S i)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ i h, HasDerivWithinAt (fun s => (γ s i).weights h)
    (field f c M (γ t) i h) (Ici 0) t

/-- For finite strategy sets, `x` is an asymptotically stable rest point of the field with
payoffs `f`, target `c`, rate `M` if the field vanishes there, every neighborhood contains all
future values of forward orbits starting sufficiently near `x`, and sufficiently near `x`
every initial profile has a forward orbit and every such orbit converges to `x`.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definition 2.4 and §3. -/
def IsStableAttractor (f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (c : ∀ i, StdSimplex ℝ (S i)) (M : ℝ) (x : ∀ i, StdSimplex ℝ (S i)) : Prop :=
  (∀ i h, field f c M x i h = 0) ∧
    (∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, ∀ γ, γ 0 = y → IsForwardOrbit f c M γ → ∀ t ≥ 0, γ t ∈ U) ∧
    ∀ᶠ y in 𝓝 x, (∃ γ, γ 0 = y ∧ IsForwardOrbit f c M γ) ∧
      ∀ γ, γ 0 = y → IsForwardOrbit f c M γ → Tendsto γ atTop (𝓝 x)

/-- For finite strategy sets, a mutation limit `X` is attracting if for each strictly positive
reference and **each** sequence of equilibria at positive rates tending to zero and converging
to a member of `X`, there is a positive threshold below which its equilibria are asymptotically
stable. The threshold may depend on both the reference and the sequence.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definition 4.7. -/
def IsAttractingMutationLimit (f : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (X : Set (∀ i, StdSimplex ℝ (S i))) : Prop :=
  IsMutationLimit f X ∧ ∀ c : ∀ i, StdSimplex ℝ (S i), (∀ i h, 0 < (c i).weights h) →
    ∀ (r : ℕ → ℝ) (u : ℕ → ∀ i, StdSimplex ℝ (S i)), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    (∀ n i h, field f c (r n) (u n) i h = 0) → ∀ x ∈ X, Tendsto u atTop (𝓝 x) →
    ∃ ε > 0, ∀ n, r n < ε → IsStableAttractor f c (r n) (u n)

/-- For finitely many populations with `n i + 1` strategies in population `i`, take an ambient
payoff function `F` on real profiles. Complete reduced coordinates `v` by setting each last
coordinate to one minus the sum of the others, evaluate the unmutated replicator field there,
and retain only the non-last coordinates. No positivity is required to evaluate the extension.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, §3.3, definition of the
reduced field immediately before Remark 3.7. -/
noncomputable def reducedField (n : ι → ℕ)
    (F : (∀ i, Fin (n i + 1) → ℝ) → ∀ i, Fin (n i + 1) → ℝ)
    (v : (Σ i, Fin (n i)) → ℝ) (p : Σ i, Fin (n i)) : ℝ :=
  let x (i : ι) : Fin (n i + 1) → ℝ := Fin.snoc (fun k => v ⟨i, k⟩) (1 - ∑ k, v ⟨i, k⟩)
  x p.1 p.2.castSucc * (F x p.1 p.2.castSucc - ∑ k, x p.1 k * F x p.1 k)

/-- For finite populations with `n i + 1` strategies, the reduced Jacobian of the unmutated
field for ambient payoffs `F` at a profile `x` is the coordinate matrix of the Fréchet derivative
after eliminating each last coordinate. As with `fderiv`, its value is zero where the derivative
does not exist; the regularity and spectral results require continuously differentiable payoffs.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, §3.3 and Definition 4.5. -/
noncomputable def reducedJacobian [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (F : (∀ i, Fin (n i + 1) → ℝ) → ∀ i, Fin (n i + 1) → ℝ)
    (x : ∀ i, StdSimplex ℝ (Fin (n i + 1))) : Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (reducedField n F) (fun p => (x p.1).weights p.2.castSucc)).toLinearMap

end PopulationDynamics.ReplicatorMutator
