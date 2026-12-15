/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ContextPairHMM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.WithDensity
import MathlibExt.Dynamics.Ergodic.Kingman

/-!
# Consistency of the maximum-criterion estimator in context-dependent pair HMMs

For the context-dependent pair HMM of Arribas-Gil and Matias (arXiv:1107.2798, 2011), this file
proves part i) of the corollary of their Section 3: maximizers of the criterion over a compact
set `B_δ` of a continuous reparametrization converge almost surely to the true parameter
(`tendsto_estimator`), given the limits `W β` of the normalized expected criteria and that `W` is
largest on `B_δ` only at the true parameter. It also holds the definitions this statement uses:
the parameter set `Θ₀` (`InThetaZero`), the law of the observed process (`IsPathLaw`) and
continuous reparametrizations (`ContinuousParam`). The other statements of the source's
Section 3 are in `WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted`.

## Proof

The source omits its proofs and refers them to Arribas-Gil, Gassiat and Matias (2006)
(arXiv:1107.2798, Section 3, p. 4); the proof follows their route.

* The columns read along the path form a Markov chain on the finite set of columns, whose
  transitions are the weights of `ContextPairHMM.toAutomaton`. It starts from the context-free
  first column, so it is not stationary: reweighting the law of the observed columns by the
  stationary law of the chain over the law of the first column gives a stationary path measure,
  under which the law of the observed columns has no new null sets.
* The shift of paths is ergodic for that measure: every transition to a column other than
  `(none, none)` weighs at least `δ²` times the stationary law of that column, and every
  measurable set of paths is approximated by sets constrained on finitely many first columns.
* For a parameter `θ` in `Θ_δ` whose rows of `π` and laws have total mass `1`,
  `-w_t(θ) - 2 log δ` is a nonnegative subadditive cocycle, by
  `ContextPairHMM.Param.criterion_append_ge` and `Q_θ ≤ 1`. Kingman's subadditive ergodic
  theorem (`MathlibExt.Dynamics.Ergodic.KingmanWanted.kingman_subadditive`) and ergodicity give
  an almost sure constant limit of `t⁻¹ w_t(θ)`, which is the limit of `t⁻¹ E w_t(θ)` by
  dominated convergence (Arribas-Gil, Gassiat and Matias 2006, proof of Theorem 1, pp. 11–13).
* The uniform equicontinuity `ContextPairHMM.Param.abs_pathCriterion_div_sub_le` and the
  compactness of `B_δ` make the convergence almost surely uniform on `B_δ` and the limit
  continuous (their Corollary 1, p. 17), and the usual argument for maximum-criterion
  estimators gives the consistency (their Theorem 3, p. 18).

## References

* A. Arribas-Gil and C. Matias, *A context dependent pair hidden Markov model for statistical
  alignment*, arXiv:1107.2798 (2011), Sections 2 and 3.
* A. Arribas-Gil, E. Gassiat and C. Matias, *Parameter estimation in pair-hidden Markov
  models*, Scand. J. Statist. 33 (2006), 651–671; arXiv:math/0509280v2, Section 3; the page
  numbers above are those of the arXiv version.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

open MeasureTheory Filter Topology
open scoped symmDiff
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

variable {α : Type*}

/-- The parameter set `Θ₀` of the source: the rows of `π` and the laws of `θ` have total mass
`1` (`Param.IsStochastic`), `θ` satisfies the identifiability conditions (i)–(iii)
(`Param.Identifiable`), and all coordinates of `θ` are positive (`Param.Pos`). -/
def InThetaZero [Fintype α] (θ : Param α) : Prop :=
  θ.IsStochastic ∧ θ.Identifiable ∧ θ.Pos

/-- **The law of the observed process.** For random steps `e`, random letter sequences `x`, `y`
on `(Ω, P)` and a parameter `θ`: for every `t` and every list of columns `A` of length `t`, the
event that the first `t` steps with the letters they read form `A` is measurable, and its
probability is the joint weight `θ.toHMM.alignProb A`. -/
def IsPathLaw {Ω : Type*} [MeasurableSpace Ω] (θ : Param α) (P : Measure Ω)
    (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α) : Prop :=
  ∀ (t : ℕ) (A : Alignment α), A.length = t →
    MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) t = A} ∧
      P.real {ω | pathAlignment (e ω) (x ω) (y ω) t = A} = θ.toHMM.alignProb A

/-- A family `β ↦ θb β` of parameters whose coordinates `π s t`, `f a`, `g b`, `h a b` and
`h̃ (a, b | c, d)` are continuous functions of `β`. -/
structure ContinuousParam {B : Type*} [TopologicalSpace B] (θb : B → Param α) : Prop where
  /-- Each transition coordinate is continuous. -/
  trans : ∀ s t, Continuous fun β => (θb β).trans s t
  /-- Each coordinate of `f` is continuous. -/
  f : ∀ a, Continuous fun β => (θb β).f a
  /-- Each coordinate of `g` is continuous. -/
  g : ∀ b, Continuous fun β => (θb β).g b
  /-- Each coordinate of `h` is continuous. -/
  h : ∀ a b, Continuous fun β => (θb β).h a b
  /-- Each coordinate of `h̃` is continuous. -/
  hCtx : ∀ a b c d, Continuous fun β => (θb β).hCtx a b c d

end WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

end

/-! The proof: private lemmas. -/

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

open MeasureTheory Filter Topology
open scoped symmDiff
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

variable {α : Type*}

/-! ## Paths of columns -/

/-- The discrete measurable structure on the columns. -/
@[instance_reducible]
private def colMeasurableSpace : MeasurableSpace (Option α × Option α) := ⊤

attribute [local instance] colMeasurableSpace

private theorem colDiscrete : DiscreteMeasurableSpace (Option α × Option α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] colDiscrete

section Prefix

/-- The prefix set of the paths whose first `N` columns lie in `T`. -/
private def pre (N : ℕ) (T : Set (Fin N → Option α × Option α)) : Set (ℕ → Option α × Option α) :=
  (fun p (i : Fin N) => p i) ⁻¹' T

private theorem measurable_restr (N : ℕ) :
    Measurable (fun (p : ℕ → Option α × Option α) (i : Fin N) => p i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

variable [Fintype α]

omit [Fintype α] in
private theorem measurableSet_pre [Finite α] (N : ℕ) (T : Set (Fin N → Option α × Option α)) :
    MeasurableSet (pre N T) :=
  measurable_restr N (Set.toFinite T).measurableSet

/-- Lifting a set of prefixes of length `N` to length `K ≥ N`. -/
private def liftT {N K : ℕ} (h : N ≤ K) (T : Set (Fin N → Option α × Option α)) :
    Set (Fin K → Option α × Option α) :=
  {u | (fun i : Fin N => u (Fin.castLE h i)) ∈ T}

omit [Fintype α] in
private theorem pre_liftT {N K : ℕ} (h : N ≤ K) (T : Set (Fin N → Option α × Option α)) :
    pre K (liftT h T) = pre N T := by
  ext p; simp [pre, liftT]

/-- The prefix sets. -/
private def preSets : Set (Set (ℕ → Option α × Option α)) := {s | ∃ N T, s = pre N T}

omit [Fintype α] in
private theorem isSetRing_preSets : IsSetRing (preSets (α := α)) where
  empty_mem := ⟨0, ∅, by ext; simp [pre]⟩
  union_mem := by
    rintro _ _ ⟨N, T, rfl⟩ ⟨M, T', rfl⟩
    refine ⟨max N M, liftT (le_max_left N M) T ∪ liftT (le_max_right N M) T', ?_⟩
    rw [show pre (max N M) (liftT (le_max_left N M) T ∪ liftT (le_max_right N M) T') =
      pre (max N M) (liftT (le_max_left N M) T) ∪ pre (max N M) (liftT (le_max_right N M) T')
      from Set.preimage_union, pre_liftT, pre_liftT]
  sdiff_mem := by
    rintro _ _ ⟨N, T, rfl⟩ ⟨M, T', rfl⟩
    refine ⟨max N M, liftT (le_max_left N M) T \ liftT (le_max_right N M) T', ?_⟩
    rw [show pre (max N M) (liftT (le_max_left N M) T \ liftT (le_max_right N M) T') =
      pre (max N M) (liftT (le_max_left N M) T) \ pre (max N M) (liftT (le_max_right N M) T')
      from Set.preimage_sdiff _ _ _, pre_liftT, pre_liftT]

omit [Fintype α] in
private theorem generateFrom_preSets [Finite α] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Option α × Option α)) =
      MeasurableSpace.generateFrom preSets := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro s _
    refine MeasurableSpace.measurableSet_generateFrom ⟨k + 1, {v | v (Fin.last k) ∈ s}, ?_⟩
    ext p; simp [pre]
  · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨N, T, rfl⟩; exact measurableSet_pre N T)

omit [Fintype α] in
private theorem pre_zero_univ :
    pre 0 (Set.univ : Set (Fin 0 → Option α × Option α)) = Set.univ := by
  ext; simp [pre]

private theorem pre_eq_biUnion (N : ℕ) (T : Set (Fin N → Option α × Option α))
    [DecidablePred (· ∈ T)] :
    pre N T = ⋃ v ∈ Finset.univ.filter (· ∈ T), pre N {v} := by
  ext p; simp [pre]

private theorem measure_pre_eq_sum (μ : Measure (ℕ → Option α × Option α)) (N : ℕ)
    (T : Set (Fin N → Option α × Option α)) [DecidablePred (· ∈ T)] :
    μ (pre N T) = ∑ v ∈ Finset.univ.filter (· ∈ T), μ (pre N {v}) := by
  rw [pre_eq_biUnion]
  refine measure_biUnion_finset ?_ (fun v _ => measurableSet_pre N {v})
  intro v _ w _ hvw
  refine Set.disjoint_left.mpr fun p hp hq => hvw ?_
  simp only [pre, Set.mem_preimage, Set.mem_singleton_iff] at hp hq
  exact hp.symm.trans hq

omit [Fintype α] in
private theorem measure_eq_of_pre [Finite α] {μ ν : Measure (ℕ → Option α × Option α)}
    [IsFiniteMeasure μ]
    (h : ∀ N (v : Fin N → Option α × Option α), μ (pre N {v}) = ν (pre N {v})) : μ = ν := by
  have := Fintype.ofFinite α
  classical
  refine ext_of_generate_finite preSets generateFrom_preSets
    isSetRing_preSets.isSetSemiring.isPiSystem ?_ ?_
  · rintro _ ⟨N, T, rfl⟩
    rw [measure_pre_eq_sum, measure_pre_eq_sum]
    exact Finset.sum_congr rfl fun v _ => h N v
  · rw [← pre_zero_univ, measure_pre_eq_sum, measure_pre_eq_sum]
    exact Finset.sum_congr rfl fun v _ => h 0 v

end Prefix

/-! ## The column chain -/

section Chain

variable [Fintype α]

private theorem sum_col (F : Option α × Option α → ℝ) :
    ∑ c : Option α × Option α, F c =
      F (none, none) + ∑ b, F (none, some b) + ∑ a, F (some a, none) +
        ∑ a, ∑ b, F (some a, some b) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  ring

private theorem exists_stationary {ι : Type*} [Fintype ι] [Nonempty ι] (K : ι → ι → ℝ)
    (hK0 : ∀ p c, 0 ≤ K p c) (hK1 : ∀ p, ∑ c, K p c = 1) :
    ∃ ρ : ι → ℝ, (∀ c, 0 ≤ ρ c) ∧ ∑ c, ρ c = 1 ∧ ∀ c, ∑ p, ρ p * K p c = ρ c := by
  classical
  set M : Matrix ι ι ℝ := Matrix.of K - 1 with hM
  have hdet : M.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => by simpa using congrFun h (Classical.arbitrary ι), ?_⟩
    ext p
    simp [M, Matrix.mulVec, dotProduct, hK1, Matrix.one_apply]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hfix : ∀ c, ∑ p, v p * K p c = v c := by
    intro c
    have := congrFun hv c
    simp only [M, Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero] at this
    simpa [Matrix.vecMul, dotProduct] using this
  set u : ι → ℝ := fun c => |v c| with hu
  have hge : ∀ c, u c ≤ ∑ p, u p * K p c := fun c => by
    calc u c = |∑ p, v p * K p c| := by rw [hfix]
      _ ≤ ∑ p, |v p * K p c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p, u p * K p c := by simp [u, abs_mul, abs_of_nonneg (hK0 _ _)]
  have htot : ∑ c, ∑ p, u p * K p c = ∑ c, u c := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hK1]
  have heq : ∀ c, ∑ p, u p * K p c = u c := by
    have h0 : ∑ c, (∑ p, u p * K p c - u c) = 0 := by
      rw [Finset.sum_sub_distrib, htot, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sub_nonneg.mpr (hge c))).mp h0
    intro c
    linarith [this c (Finset.mem_univ c)]
  have hS : 0 < ∑ c, u c := by
    obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    exact lt_of_lt_of_le (abs_pos.mpr hc)
      (Finset.single_le_sum (f := u) (fun i _ => abs_nonneg (v i)) (Finset.mem_univ c))
  refine ⟨fun c => u c / ∑ c, u c, fun c => div_nonneg (abs_nonneg _) hS.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hS.ne']
  · intro c
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, heq]

variable {θ : Param α}

private theorem f_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (a : α) : θ.f a ≤ 1 :=
  hs.f_sum ▸ Finset.single_le_sum (fun i _ => (hp.f i).le) (Finset.mem_univ a)

private theorem g_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (b : α) : θ.g b ≤ 1 :=
  hs.g_sum ▸ Finset.single_le_sum (fun i _ => (hp.g i).le) (Finset.mem_univ b)

private theorem h_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (a b : α) : θ.h a b ≤ 1 :=
  hs.h_sum ▸ (Finset.single_le_sum (fun i _ => (hp.h a i).le) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, θ.h a b)
      (fun i _ => Finset.sum_nonneg fun j _ => (hp.h i j).le) (Finset.mem_univ a))

private theorem hCtx_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (a b c d : α) : θ.hCtx a b c d ≤ 1 :=
  hs.hCtx_sum c d ▸ (Finset.single_le_sum (fun i _ => (hp.hCtx a i c d).le)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, θ.hCtx a b c d)
      (fun i _ => Finset.sum_nonneg fun j _ => (hp.hCtx i j c d).le) (Finset.mem_univ a))

private theorem emit_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (p : Option (Option α × Option α))
    (c : Option α × Option α) : θ.toHMM.emit p c ≤ 1 := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp [emit, matchEmit, Param.toHMM, f_le_one hp hs, g_le_one hp hs, h_le_one hp hs,
      hCtx_le_one hp hs]

omit [Fintype α] in
private theorem emit_nonneg (hp : θ.Pos) (p : Option (Option α × Option α))
    (c : Option α × Option α) : 0 ≤ θ.toHMM.emit p c := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp [emit, matchEmit, Param.toHMM, (hp.f _).le, (hp.g _).le, (hp.h _ _).le,
      (hp.hCtx _ _ _ _).le]

omit [Fintype α] in
private theorem le_emit {δ : ℝ} (hθ : θ.Ge δ) (p : Option (Option α × Option α))
    (c : Option α × Option α) (hc : c ≠ (none, none)) : δ ≤ θ.toHMM.emit p c := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp_all [emit, matchEmit, Param.toHMM, hθ.f, hθ.g, hθ.h, hθ.hCtx]

private theorem sum_matchEmit (hs : θ.IsStochastic) (p : Option (Option α × Option α)) :
    ∑ a, ∑ b, θ.toHMM.matchEmit p a b = 1 := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;>
    simp [matchEmit, Param.toHMM, hs.h_sum, hs.hCtx_sum]

omit [Fintype α] in
private theorem treeTotal_pos' (hp : θ.Pos) : 0 < PairState.treeTotal θ.trans := by
  have t := hp.trans
  unfold PairState.treeTotal PairState.treeWeight
  nlinarith [mul_pos (t .X .M) (t .Y .M), mul_pos (t .X .Y) (t .Y .M), mul_pos (t .Y .X) (t .X .M),
    mul_pos (t .M .X) (t .Y .X), mul_pos (t .M .Y) (t .Y .X), mul_pos (t .Y .M) (t .M .X),
    mul_pos (t .M .Y) (t .X .Y), mul_pos (t .M .X) (t .X .Y), mul_pos (t .X .M) (t .M .Y)]

/-- The total weight of the columns read from a control state is `1`. -/
private theorem sum_weight (hp : θ.Pos) (hs : θ.IsStochastic) (q : Option (Option α × Option α)) :
    ∑ c, θ.toHMM.toAutomaton.weight q c = 1 := by
  rw [sum_col]
  have hsw : θ.toHMM.stepWeight q .M + θ.toHMM.stepWeight q .X +
      θ.toHMM.stepWeight q .Y = 1 := by
    rcases q with _ | p
    · exact PairState.stationaryDist_sum (treeTotal_pos' hp).ne'
    · exact hs.trans_sum _
  have e1 : θ.toHMM.toAutomaton.weight q (none, none) = 0 := by
    simp [toAutomaton, emit]
  have e2 : ∑ b, θ.toHMM.toAutomaton.weight q (none, some b) = θ.toHMM.stepWeight q .Y := by
    simp [toAutomaton, emit, colState, Param.toHMM, ← Finset.mul_sum, hs.g_sum]
  have e3 : ∑ a, θ.toHMM.toAutomaton.weight q (some a, none) = θ.toHMM.stepWeight q .X := by
    simp [toAutomaton, emit, colState, Param.toHMM, ← Finset.mul_sum, hs.f_sum]
  have e4 : ∑ a, ∑ b, θ.toHMM.toAutomaton.weight q (some a, some b) =
      θ.toHMM.stepWeight q .M := by
    simp only [toAutomaton, emit, colState, ← Finset.mul_sum]
    rw [sum_matchEmit hs, mul_one]
  rw [e1, e2, e3, e4]
  linarith

end Chain

/-! ## The shift and the stationary weights -/

section Stationary

variable [Fintype α]

/-- The shift of paths. -/
private def sh (p : ℕ → Option α × Option α) : ℕ → Option α × Option α := fun k => p (k + 1)

omit [Fintype α] in
private theorem measurable_sh : Measurable (sh (α := α)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [Fintype α] in
private theorem sh_iterate_apply (n : ℕ) (p : ℕ → Option α × Option α) (k : ℕ) :
    sh^[n] p k = p (k + n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [sh]
      congr 1

private theorem preimage_sh_pre (N : ℕ) (v : Fin N → Option α × Option α) :
    sh ⁻¹' pre N {v} = ⋃ c ∈ (Finset.univ : Finset (Option α × Option α)),
      pre (N + 1) {Fin.cons c v} := by
  ext p
  simp only [pre, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_univ, Set.iUnion_true,
    Set.mem_iUnion]
  constructor
  · intro h
    refine ⟨p 0, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ, Fin.val_succ]
      rw [← h]
      rfl
  · rintro ⟨c, hc⟩
    funext j
    have := congrFun hc j.succ
    simp only [Fin.cons_succ, Fin.val_succ] at this
    exact this

private theorem measure_preimage_sh_pre (μ : Measure (ℕ → Option α × Option α)) (N : ℕ)
    (v : Fin N → Option α × Option α) :
    μ (sh ⁻¹' pre N {v}) = ∑ c, μ (pre (N + 1) {Fin.cons c v}) := by
  rw [preimage_sh_pre]
  refine measure_biUnion_finset ?_ (fun c _ => measurableSet_pre _ _)
  intro c _ d _ hcd
  refine Set.disjoint_left.mpr fun p hp hq => hcd ?_
  simp only [pre, Set.mem_preimage, Set.mem_singleton_iff] at hp hq
  have h1 := congrFun hp 0
  have h2 := congrFun hq 0
  simp only [Fin.cons_zero] at h1 h2
  exact h1.symm.trans h2

/-- The transition weight of the column chain. -/
private noncomputable def kern (θ : Param α) (p c : Option α × Option α) : ℝ :=
  θ.toHMM.toAutomaton.weight (some p) c

/-- The law of the first column. -/
private noncomputable def init (θ : Param α) (c : Option α × Option α) : ℝ :=
  θ.toHMM.toAutomaton.weight none c

variable {θ : Param α}

omit [Fintype α] in
private theorem alignWeight_cons (q : Option (Option α × Option α)) (c : Option α × Option α)
    (L : Alignment α) :
    θ.toHMM.toAutomaton.alignWeight q (c :: L) =
      θ.toHMM.toAutomaton.weight q c * θ.toHMM.toAutomaton.alignWeight (some c) L := rfl

omit [Fintype α] in
private theorem kern_nonneg (hp : θ.Pos) (p c : Option α × Option α) : 0 ≤ kern θ p c :=
  mul_nonneg (hp.trans _ _).le (emit_nonneg hp _ _)

omit [Fintype α] in
private theorem init_nonneg (hp : θ.Pos) (c : Option α × Option α) : 0 ≤ init θ c :=
  mul_nonneg (PairState.stationaryDist_pos hp.trans _).le (emit_nonneg hp _ _)

omit [Fintype α] in
private theorem init_pos {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) {c : Option α × Option α}
    (hc : c ≠ (none, none)) : 0 < init θ c :=
  mul_pos (PairState.stationaryDist_pos (hθ.pos hδ).trans _) (hδ.trans_le (le_emit hθ _ _ hc))

omit [Fintype α] in
private theorem kern_ge {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (p : Option α × Option α)
    {c : Option α × Option α} (hc : c ≠ (none, none)) : δ * δ ≤ kern θ p c :=
  mul_le_mul (hθ.trans _ _) (le_emit hθ _ _ hc) hδ.le ((hθ.pos hδ).trans _ _).le

omit [Fintype α] in
private theorem kern_none_none (p : Option α × Option α) : kern θ p (none, none) = 0 := by
  simp [kern, toAutomaton, emit]

private theorem sum_kern (hp : θ.Pos) (hs : θ.IsStochastic) (p : Option α × Option α) :
    ∑ c, kern θ p c = 1 :=
  sum_weight hp hs (some p)

private theorem exists_rho (hp : θ.Pos) (hs : θ.IsStochastic) :
    ∃ ρ : Option α × Option α → ℝ, (∀ c, 0 ≤ ρ c) ∧ ∑ c, ρ c = 1 ∧
      ∀ c, ∑ p, ρ p * kern θ p c = ρ c := by
  exact exists_stationary (kern θ) (kern_nonneg hp) (fun p => sum_kern hp hs p)

/-- The weight of a list of columns under the stationary chain. -/
private noncomputable def nuL (θ : Param α) (ρ : Option α × Option α → ℝ) : Alignment α → ℝ
  | [] => 1
  | c :: L => ρ c * θ.toHMM.toAutomaton.alignWeight (some c) L

/-- The density of the stationary law with respect to the law of the observed columns. -/
private noncomputable def dens (θ : Param α) (ρ : Option α × Option α → ℝ)
    (p : ℕ → Option α × Option α) : ENNReal :=
  ENNReal.ofReal (ρ (p 0) / init θ (p 0))

omit [Fintype α] in
private theorem measurable_dens [Finite α] (ρ : Option α × Option α → ℝ) : Measurable (dens θ ρ) :=
  (measurable_of_countable (fun c : Option α × Option α => ENNReal.ofReal (ρ c / init θ c))).comp
    (measurable_pi_apply 0)

section Rho

variable {ρ : Option α × Option α → ℝ} (hρ0 : ∀ c, 0 ≤ ρ c) (hρ1 : ∑ c, ρ c = 1)
  (hρK : ∀ c, ∑ p, ρ p * kern θ p c = ρ c)
include hρK

private theorem rho_none_none : ρ (none, none) = 0 := by
  rw [← hρK]
  simp [kern_none_none]

omit hρK in
include hρ0 hρ1 in
private theorem rho_le_one (c : Option α × Option α) : ρ c ≤ 1 :=
  hρ1 ▸ Finset.single_le_sum (fun i _ => hρ0 i) (Finset.mem_univ c)

include hρ0 hρ1 in
private theorem doeblin {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (p c : Option α × Option α) :
    δ * δ * ρ c ≤ kern θ p c := by
  by_cases hc : c = (none, none)
  · subst hc
    rw [rho_none_none hρK, mul_zero]
    exact kern_nonneg (hθ.pos hδ) _ _
  · calc δ * δ * ρ c ≤ δ * δ * 1 :=
          mul_le_mul_of_nonneg_left (rho_le_one hρ0 hρ1 c) (by positivity)
      _ ≤ kern θ p c := by rw [mul_one]; exact kern_ge hδ hθ p hc

private theorem rho_div_init_mul {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (c : Option α × Option α) :
    ρ c / init θ c * init θ c = ρ c := by
  by_cases hc : c = (none, none)
  · subst hc
    rw [rho_none_none hρK]; simp
  · exact div_mul_cancel₀ _ (init_pos hδ hθ hc).ne'

include hρ1 in
private theorem sum_rho_mul_alignWeight (L : Alignment α) :
    ∑ c, ρ c * θ.toHMM.toAutomaton.alignWeight (some c) L = nuL θ ρ L := by
  rcases L with _ | ⟨d, L⟩
  · simp [nuL, AlignmentAutomaton.alignWeight, toAutomaton, hρ1]
  · simp only [nuL, alignWeight_cons]
    rw [← hρK d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [kern]
    ring

omit hρK [Fintype α] in
include hρ0 in
private theorem nuL_nonneg (hp : θ.Pos) (L : Alignment α) : 0 ≤ nuL θ ρ L := by
  rcases L with _ | ⟨c, L⟩
  · exact zero_le_one
  · exact mul_nonneg (hρ0 c) (alignWeight_nonneg hp.toHMM.nonneg L _)

end Rho

end Stationary

/-! ## The stationary measure -/

section Nu

variable [Fintype α] {θ : Param α} {ρ : Option α × Option α → ℝ}
  {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
  (hρ0 : ∀ c, 0 ≤ ρ c) (hρ1 : ∑ c, ρ c = 1) (hρK : ∀ c, ∑ p, ρ p * kern θ p c = ρ c)
  {μ : Measure (ℕ → Option α × Option α)}
  (hμ : ∀ N (v : Fin N → Option α × Option α),
    μ (pre N {v}) = ENNReal.ofReal (θ.toHMM.alignProb (List.ofFn v)))
include hδ hθ hρ0 hρ1 hρK hμ

omit hρ1 in
private theorem nuM_pre_succ (N : ℕ) (v : Fin (N + 1) → Option α × Option α) :
    μ.withDensity (dens θ ρ) (pre (N + 1) {v}) = ENNReal.ofReal (nuL θ ρ (List.ofFn v)) := by
  rw [withDensity_apply _ (measurableSet_pre _ _)]
  have hconst : Set.EqOn (dens θ ρ) (fun _ => ENNReal.ofReal (ρ (v 0) / init θ (v 0)))
      (pre (N + 1) {v}) := by
    intro p hp
    simp only [pre, Set.mem_preimage, Set.mem_singleton_iff] at hp
    have : p 0 = v 0 := by rw [← hp]; rfl
    simp [dens, this]
  rw [setLIntegral_congr_fun (measurableSet_pre _ _) hconst, setLIntegral_const, hμ,
    List.ofFn_succ, ← ENNReal.ofReal_mul (div_nonneg (hρ0 _) (init_nonneg (hθ.pos hδ) _))]
  congr 1
  change ρ (v 0) / init θ (v 0) * (init θ (v 0) * _) = ρ (v 0) * _
  rw [← mul_assoc, rho_div_init_mul hρK hδ hθ]
  rfl

private theorem nuM_univ : μ.withDensity (dens θ ρ) Set.univ = 1 := by
  have huniv : (Set.univ : Set (ℕ → Option α × Option α)) =
      sh ⁻¹' pre 0 {(Fin.elim0 : Fin 0 → Option α × Option α)} := by
    ext p
    simp only [Set.mem_univ, Set.mem_preimage, pre, Set.mem_singleton_iff, true_iff]
    exact funext fun i => i.elim0
  rw [huniv, measure_preimage_sh_pre]
  simp_rw [nuM_pre_succ hδ hθ hρ0 hρK hμ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => nuL_nonneg hρ0 (hθ.pos hδ) _)]
  have : ∀ c : Option α × Option α,
      nuL θ ρ (List.ofFn (Fin.cons c (Fin.elim0 : Fin 0 → Option α × Option α))) = ρ c := by
    intro c
    simp [nuL, AlignmentAutomaton.alignWeight, toAutomaton]
  simp_rw [this, hρ1, ENNReal.ofReal_one]

private theorem nuM_pre (N : ℕ) (v : Fin N → Option α × Option α) :
    μ.withDensity (dens θ ρ) (pre N {v}) = ENNReal.ofReal (nuL θ ρ (List.ofFn v)) := by
  rcases N with _ | N
  · have : pre 0 {v} = Set.univ := by
      ext p
      simp only [pre, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact funext fun i => i.elim0
    rw [this, nuM_univ hδ hθ hρ0 hρ1 hρK hμ]
    simp [nuL]
  · exact nuM_pre_succ hδ hθ hρ0 hρK hμ N v

private theorem isProbabilityMeasure_nuM : IsProbabilityMeasure (μ.withDensity (dens θ ρ)) :=
  ⟨nuM_univ hδ hθ hρ0 hρ1 hρK hμ⟩

private theorem measurePreserving_sh :
    MeasurePreserving sh (μ.withDensity (dens θ ρ)) (μ.withDensity (dens θ ρ)) := by
  have := isProbabilityMeasure_nuM hδ hθ hρ0 hρ1 hρK hμ
  refine ⟨measurable_sh, measure_eq_of_pre fun N v => ?_⟩
  rw [Measure.map_apply measurable_sh (measurableSet_pre _ _), measure_preimage_sh_pre,
    nuM_pre hδ hθ hρ0 hρ1 hρK hμ]
  simp_rw [nuM_pre hδ hθ hρ0 hρ1 hρK hμ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => nuL_nonneg hρ0 (hθ.pos hδ) _)]
  congr 1
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  exact sum_rho_mul_alignWeight hρ1 hρK _

omit hμ in
private theorem rho_pos {c : Option α × Option α} (hc : c ≠ (none, none)) : 0 < ρ c := by
  rw [← hρK c]
  calc 0 < δ * δ := by positivity
    _ = ∑ p, ρ p * (δ * δ) := by rw [← Finset.sum_mul, hρ1, one_mul]
    _ ≤ ∑ p, ρ p * kern θ p c := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (kern_ge hδ hθ p hc) (hρ0 p)

private theorem absolutelyContinuous_nuM : μ ≪ μ.withDensity (dens θ ρ) := by
  refine withDensity_absolutelyContinuous' (measurable_dens ρ).aemeasurable ?_
  have hnull : μ (pre 1 {fun _ => ((none, none) : Option α × Option α)}) = 0 := by
    rw [hμ]
    simp [alignProb, AlignmentAutomaton.alignWeight, toAutomaton, emit]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) hnull
  simp only [Set.mem_ofPred_eq, ne_eq, not_not, dens, ENNReal.ofReal_eq_zero] at hp
  simp only [pre, Set.mem_preimage, Set.mem_singleton_iff]
  by_contra hne
  have h0 : p 0 ≠ (none, none) := fun h => hne (funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact h)
  exact absurd hp (not_le.mpr (div_pos (rho_pos hδ hθ hρ0 hρ1 hρK h0) (init_pos hδ hθ h0)))

end Nu

/-! ## Ergodicity of the shift -/

section Ergodic

variable [Fintype α] {θ : Param α} {ρ : Option α × Option α → ℝ}

omit [Fintype α] in
private theorem foldl_next_some (M : Alignment α) (c : Option α × Option α) :
    ∃ r, M.foldl θ.toHMM.toAutomaton.next (some c) = some r := by
  induction M generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons d M ih => exact ih d

section

variable {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
  (hρ0 : ∀ c, 0 ≤ ρ c) (hρ1 : ∑ c, ρ c = 1) (hρK : ∀ c, ∑ p, ρ p * kern θ p c = ρ c)
include hδ hθ hρ0 hρ1 hρK

/-- **The Doeblin bound for concatenated columns.** -/
private theorem nuL_append_ge (c : Option α × Option α) (M : Alignment α) (d : Option α × Option α)
    (M' : Alignment α) :
    δ * δ * nuL θ ρ (c :: M) * nuL θ ρ (d :: M') ≤ nuL θ ρ ((c :: M) ++ (d :: M')) := by
  have hp := hθ.pos hδ
  obtain ⟨r, hr⟩ := foldl_next_some (θ := θ) M c
  simp only [List.cons_append, nuL]
  rw [alignWeight_append, hr, alignWeight_cons]
  have h1 : δ * δ * ρ d ≤ kern θ r d := doeblin hρ0 hρ1 hρK hδ hθ r d
  have h2 := alignWeight_nonneg hp.toHMM.nonneg M (some c)
  have h3 := alignWeight_nonneg hp.toHMM.nonneg M' (some d)
  have h4 := hρ0 c
  change δ * δ * (ρ c * _) * (ρ d * _) ≤ ρ c * (_ * (kern θ r d * _))
  have h5 : 0 ≤ ρ c * θ.toHMM.toAutomaton.alignWeight (some c) M := mul_nonneg h4 h2
  calc δ * δ * (ρ c * θ.toHMM.toAutomaton.alignWeight (some c) M) *
        (ρ d * θ.toHMM.toAutomaton.alignWeight (some d) M')
      = (ρ c * θ.toHMM.toAutomaton.alignWeight (some c) M) *
          ((δ * δ * ρ d) * θ.toHMM.toAutomaton.alignWeight (some d) M') := by ring
    _ ≤ (ρ c * θ.toHMM.toAutomaton.alignWeight (some c) M) *
          (kern θ r d * θ.toHMM.toAutomaton.alignWeight (some d) M') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h3) h5
    _ = _ := by ring

end

open Classical in
/-- The stationary weight of a set of prefixes. -/
private noncomputable def nuSum (θ : Param α) (ρ : Option α × Option α → ℝ) (n : ℕ)
    (T : Set (Fin n → Option α × Option α)) : ℝ :=
  ∑ u, if u ∈ T then nuL θ ρ (List.ofFn u) else 0

section

variable {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
  (hρ0 : ∀ c, 0 ≤ ρ c) (hρ1 : ∑ c, ρ c = 1) (hρK : ∀ c, ∑ p, ρ p * kern θ p c = ρ c)
include hδ hθ hρ0 hρ1 hρK

private theorem nuSum_append_ge {n m : ℕ} (T₁ : Set (Fin (n + 1) → Option α × Option α))
    (T₂ : Set (Fin (m + 1) → Option α × Option α)) :
    δ * δ * nuSum θ ρ (n + 1) T₁ * nuSum θ ρ (m + 1) T₂ ≤
      nuSum θ ρ (n + 1 + (m + 1))
        {u | (fun i => u (Fin.castAdd (m + 1) i)) ∈ T₁ ∧
          (fun j => u (Fin.natAdd (n + 1) j)) ∈ T₂} := by
  classical
  have hp := hθ.pos hδ
  simp only [nuSum]
  set A : (Fin (n + 1) → Option α × Option α) → ℝ :=
    fun u => if u ∈ T₁ then nuL θ ρ (List.ofFn u) else 0 with hA
  set B : (Fin (m + 1) → Option α × Option α) → ℝ :=
    fun u => if u ∈ T₂ then nuL θ ρ (List.ofFn u) else 0 with hB
  rw [Finset.mul_sum Finset.univ A (δ * δ), Finset.sum_mul_sum,
    ← Fintype.sum_equiv (Fin.appendEquiv (n + 1) (m + 1)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => ?_
  have e1 : (fun i => Fin.append u₁ u₂ (Fin.castAdd (m + 1) i)) = u₁ :=
    funext fun i => Fin.append_left u₁ u₂ i
  have e2 : (fun j => Fin.append u₁ u₂ (Fin.natAdd (n + 1) j)) = u₂ :=
    funext fun j => Fin.append_right u₁ u₂ j
  rw [show (Fin.appendEquiv (n + 1) (m + 1)) (u₁, u₂) = Fin.append u₁ u₂ from rfl]
  simp only [hA, Set.mem_ofPred_eq, e1, e2]
  by_cases h1 : u₁ ∈ T₁ <;> by_cases h2 : u₂ ∈ T₂ <;>
    simp only [h1, h2, ite_true, ite_false, and_true, and_false, mul_zero, zero_mul, le_refl]
  rw [List.ofFn_fin_append, List.ofFn_succ (f := u₁), List.ofFn_succ (f := u₂)]
  exact nuL_append_ge hδ hθ hρ0 hρ1 hρK _ _ _ _
end

end Ergodic

section ErgodicThm

variable [Fintype α] {θ : Param α} {ρ : Option α × Option α → ℝ}
  {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
  (hρ0 : ∀ c, 0 ≤ ρ c) (hρ1 : ∑ c, ρ c = 1) (hρK : ∀ c, ∑ p, ρ p * kern θ p c = ρ c)
  {μ : Measure (ℕ → Option α × Option α)}
  (hμ : ∀ N (v : Fin N → Option α × Option α),
    μ (pre N {v}) = ENNReal.ofReal (θ.toHMM.alignProb (List.ofFn v)))
include hδ hθ hρ0 hρ1 hρK hμ

omit hρ1 hρK hμ in
private theorem nuSum_nonneg (n : ℕ) (T : Set (Fin n → Option α × Option α)) :
    0 ≤ nuSum θ ρ n T := by
  classical
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact nuL_nonneg hρ0 (hθ.pos hδ) _
  · exact le_rfl

private theorem nuM_real_pre (n : ℕ) (T : Set (Fin n → Option α × Option α)) :
    (μ.withDensity (dens θ ρ)).real (pre n T) = nuSum θ ρ n T := by
  classical
  rw [measureReal_def, measure_pre_eq_sum]
  simp_rw [nuM_pre hδ hθ hρ0 hρ1 hρK hμ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => nuL_nonneg hρ0 (hθ.pos hδ) _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ => nuL_nonneg hρ0 (hθ.pos hδ) _), nuSum,
    Finset.sum_filter]

omit hδ hθ hρ0 hρ1 hρK hμ [Fintype α] in
private theorem pre_inter_iterate {n m : ℕ} (T₁ : Set (Fin (n + 1) → Option α × Option α))
    (T₂ : Set (Fin (m + 1) → Option α × Option α)) :
    pre (n + 1) T₁ ∩ sh^[n + 1] ⁻¹' pre (m + 1) T₂ =
      pre (n + 1 + (m + 1))
        {u | (fun i => u (Fin.castAdd (m + 1) i)) ∈ T₁ ∧
          (fun j => u (Fin.natAdd (n + 1) j)) ∈ T₂} := by
  ext p
  have e : (fun j : Fin (m + 1) => sh^[n + 1] p j) = fun j : Fin (m + 1) => p (n + 1 + (j : ℕ)) :=
    funext fun j => by rw [sh_iterate_apply, Nat.add_comm]
  simp only [pre, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_castAdd,
    Fin.val_natAdd]
  rw [e]

private theorem ergodic_sh : Ergodic sh (μ.withDensity (dens θ ρ)) := by
  set ν := μ.withDensity (dens θ ρ) with hν
  have hP := isProbabilityMeasure_nuM hδ hθ hρ0 hρ1 hρK hμ
  have hmp := measurePreserving_sh hδ hθ hρ0 hρ1 hρK hμ
  refine Ergodic.of_preimage_eq hmp fun s hs hinv => ?_
  have hiter : ∀ n, sh^[n] ⁻¹' s = s := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have happrox : ∀ t : Set (ℕ → Option α × Option α), MeasurableSet t → ∀ ε > 0,
      ∃ k, ∃ T : Set (Fin (k + 1) → Option α × Option α), ν.real (pre (k + 1) T ∆ t) < ε := by
    intro t ht ε hε
    obtain ⟨A, ⟨N, T, rfl⟩, hA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
      isSetRing_preSets ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr ⟨0, Set.univ, pre_zero_univ.symm⟩, by simp⟩
      generateFrom_preSets ht (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, liftT (Nat.le_succ N) T, ?_⟩
    rw [pre_liftT]
    exact ENNReal.toReal_lt_of_lt_ofReal hA
  have key : ∀ ε > 0, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ ν.real sᶜ - ε ≤ x ∧ ν.real s - ε ≤ y ∧
      δ * δ * x * y < 2 * ε := by
    intro ε hε
    obtain ⟨n, T₁, hA⟩ := happrox sᶜ hs.compl ε hε
    obtain ⟨m, T₂, hB⟩ := happrox s hs ε hε
    refine ⟨ν.real (pre (n + 1) T₁), ν.real (pre (m + 1) T₂), measureReal_nonneg,
      measureReal_nonneg, ?_, ?_, ?_⟩
    · have := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν)
        (measurableSet_pre (n + 1) T₁).nullMeasurableSet hs.compl.nullMeasurableSet
      linarith [(abs_le.mp this).1]
    · have := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν)
        (measurableSet_pre (m + 1) T₂).nullMeasurableSet hs.nullMeasurableSet
      linarith [(abs_le.mp this).1]
    · have hineq := nuSum_append_ge hδ hθ hρ0 hρ1 hρK T₁ T₂
      rw [← nuM_real_pre hδ hθ hρ0 hρ1 hρK hμ, ← nuM_real_pre hδ hθ hρ0 hρ1 hρK hμ,
        ← nuM_real_pre hδ hθ hρ0 hρ1 hρK hμ, ← pre_inter_iterate] at hineq
      refine lt_of_le_of_lt hineq ?_
      have hsub : pre (n + 1) T₁ ∩ sh^[n + 1] ⁻¹' pre (m + 1) T₂ ⊆
          (pre (n + 1) T₁ ∆ sᶜ) ∪ sh^[n + 1] ⁻¹' (pre (m + 1) T₂ ∆ s) := by
        rintro p ⟨hpA, hpB⟩
        by_cases hps : p ∈ s
        · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hpA, fun h => h hps⟩))
        · have : sh^[n + 1] p ∉ s := by
            intro h
            apply hps
            rw [← hiter (n + 1)]
            exact h
          exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hpB, this⟩))
      have hpre : ν.real (sh^[n + 1] ⁻¹' (pre (m + 1) T₂ ∆ s)) = ν.real (pre (m + 1) T₂ ∆ s) := by
        simp only [measureReal_def]
        rw [(hmp.iterate (n + 1)).measure_preimage
          ((measurableSet_pre _ _).symmDiff hs).nullMeasurableSet]
      calc ν.real (pre (n + 1) T₁ ∩ sh^[n + 1] ⁻¹' pre (m + 1) T₂)
          ≤ ν.real ((pre (n + 1) T₁ ∆ sᶜ) ∪ sh^[n + 1] ⁻¹' (pre (m + 1) T₂ ∆ s)) :=
            measureReal_mono hsub
        _ ≤ ν.real (pre (n + 1) T₁ ∆ sᶜ) + ν.real (sh^[n + 1] ⁻¹' (pre (m + 1) T₂ ∆ s)) :=
            measureReal_union_le _ _
        _ < ε + ε := by rw [hpre]; exact add_lt_add hA hB
        _ = 2 * ε := by ring
  rw [eventuallyEmptyOrUniv_iff]
  have hsum : ν.real s + ν.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hs]; simp
  have ha := measureReal_nonneg (μ := ν) (s := s)
  have hb := measureReal_nonneg (μ := ν) (s := sᶜ)
  by_cases h0 : ν.real s = 0
  · right
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact (measureReal_eq_zero_iff).mp h0
  by_cases h1 : ν.real sᶜ = 0
  · left
    rw [ae_iff]
    exact (measureReal_eq_zero_iff).mp h1
  exfalso
  have ha' : 0 < ν.real s := lt_of_le_of_ne ha (Ne.symm h0)
  have hb' : 0 < ν.real sᶜ := lt_of_le_of_ne hb (Ne.symm h1)
  set a := ν.real s
  set b := ν.real sᶜ
  have hk : 0 < δ * δ * a * b := by positivity
  set ε := min (a / 2) (min (b / 2) (δ * δ * a * b / 16)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨x, y, hx0, hy0, hx, hy, hxy⟩ := key ε hε0
  have hε1 : ε ≤ a / 2 := min_le_left _ _
  have hε2 : ε ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ δ * δ * a * b / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hx' : b / 2 ≤ x := by linarith
  have hy' : a / 2 ≤ y := by linarith
  have hδδ : 0 < δ * δ := by positivity
  have : δ * δ * (b / 2) * (a / 2) ≤ δ * δ * x * y :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx' hδδ.le) hy' (by positivity) (by positivity)
  nlinarith

end ErgodicThm

/-! ## Bounds on the criterion -/

section Bounds

variable [Fintype α] {θ : Param α}

omit [Fintype α] in
private theorem stepWeight_nonneg (hp : θ.Pos) (q : Option (Option α × Option α)) (s : PairState) :
    0 ≤ θ.toHMM.stepWeight q s := by
  rcases q with _ | p
  · exact (PairState.stationaryDist_pos hp.trans s).le
  · exact (hp.trans _ _).le

private theorem sum_stepWeight (hp : θ.Pos) (hs : θ.IsStochastic)
    (q : Option (Option α × Option α)) :
    θ.toHMM.stepWeight q .M + θ.toHMM.stepWeight q .X + θ.toHMM.stepWeight q .Y = 1 := by
  rcases q with _ | p
  · exact PairState.stationaryDist_sum (treeTotal_pos' hp).ne'
  · exact hs.trans_sum _

private theorem weight_le_stepWeight (hp : θ.Pos) (hs : θ.IsStochastic)
    (q : Option (Option α × Option α)) (c : Option α × Option α) :
    θ.toHMM.toAutomaton.weight q c ≤ θ.toHMM.stepWeight q (colState c) := by
  have h := emit_le_one hp hs q c
  calc θ.toHMM.toAutomaton.weight q c
      = θ.toHMM.stepWeight q (colState c) * θ.toHMM.emit q c := rfl
    _ ≤ θ.toHMM.stepWeight q (colState c) * 1 :=
        mul_le_mul_of_nonneg_left h (stepWeight_nonneg hp _ _)
    _ = _ := mul_one _

private theorem sumDP_le_one (hp : θ.Pos) (hs : θ.IsStochastic) :
    ∀ (n : ℕ) (q : Option (Option α × Option α)) (xs ys : List α),
      xs.length + ys.length ≤ n → θ.toHMM.toAutomaton.sumDP q xs ys ≤ 1 := by
  have hsw := sum_stepWeight hp hs
  have hw0 : ∀ q c, 0 ≤ θ.toHMM.toAutomaton.weight q c := fun q c =>
    mul_nonneg (stepWeight_nonneg hp _ _) (emit_nonneg hp _ _)
  have hs0 := stepWeight_nonneg hp
  intro n
  induction n with
  | zero =>
      intro q xs ys h
      have h1 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h1 h2
      simp [AlignmentAutomaton.sumDP_nil_nil, toAutomaton]
  | succ n ih =>
      intro q xs ys h
      rcases xs with _ | ⟨a, xs⟩ <;> rcases ys with _ | ⟨b, ys⟩
      · simp [AlignmentAutomaton.sumDP_nil_nil, toAutomaton]
      · rw [AlignmentAutomaton.sumDP_nil_cons]
        have h1 := ih (θ.toHMM.toAutomaton.next q (none, some b)) [] ys
          (by simp at h ⊢; omega)
        have hY := weight_le_stepWeight hp hs q (none, some b)
        simp only [colState] at hY
        have := mul_le_mul_of_nonneg_left h1 (hw0 q (none, some b))
        linarith [hsw q, hs0 q .M, hs0 q .X]
      · rw [AlignmentAutomaton.sumDP_cons_nil]
        have h1 := ih (θ.toHMM.toAutomaton.next q (some a, none)) xs []
          (by simp at h ⊢; omega)
        have hX := weight_le_stepWeight hp hs q (some a, none)
        simp only [colState] at hX
        have := mul_le_mul_of_nonneg_left h1 (hw0 q (some a, none))
        linarith [hsw q, hs0 q .M, hs0 q .Y]
      · rw [AlignmentAutomaton.sumDP_cons_cons]
        have h1 := ih (θ.toHMM.toAutomaton.next q (some a, some b)) xs ys
          (by simp at h ⊢; omega)
        have h2 := ih (θ.toHMM.toAutomaton.next q (some a, none)) xs (b :: ys)
          (by simp at h ⊢; omega)
        have h3 := ih (θ.toHMM.toAutomaton.next q (none, some b)) (a :: xs) ys
          (by simp at h ⊢; omega)
        have hM := weight_le_stepWeight hp hs q (some a, some b)
        have hX := weight_le_stepWeight hp hs q (some a, none)
        have hY := weight_le_stepWeight hp hs q (none, some b)
        simp only [colState] at hM hX hY
        have e1 := mul_le_mul_of_nonneg_left h1 (hw0 q (some a, some b))
        have e2 := mul_le_mul_of_nonneg_left h2 (hw0 q (some a, none))
        have e3 := mul_le_mul_of_nonneg_left h3 (hw0 q (none, some b))
        linarith [hsw q]

private theorem likelihood_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (xs ys : List α) :
    θ.toHMM.likelihood xs ys ≤ 1 :=
  sumDP_le_one hp hs _ none xs ys le_rfl

private theorem criterion_nonpos (hp : θ.Pos) (hs : θ.IsStochastic) (xs ys : List α) :
    θ.criterion xs ys ≤ 0 :=
  Real.log_nonpos (Param.likelihood_pos hp xs ys).le (likelihood_le_one hp hs xs ys)

private theorem trans_le_one (hp : θ.Pos) (hs : θ.IsStochastic) (a b : PairState) :
    θ.trans a b ≤ 1 := by
  have := hs.trans_sum a
  have h := hp.trans a
  cases b <;> linarith [h .M, h .X, h .Y]

private theorem stationaryDist_ge {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hs : θ.IsStochastic)
    (s : PairState) : δ * δ / 3 ≤ PairState.stationaryDist θ.trans s := by
  have hp := hθ.pos hδ
  have hb : ∀ a b c d, δ * δ ≤ θ.trans a b * θ.trans c d ∧ θ.trans a b * θ.trans c d ≤ 1 :=
    fun a b c d => ⟨mul_le_mul (hθ.trans a b) (hθ.trans c d) hδ.le (hp.trans a b).le,
      (mul_le_mul (trans_le_one hp hs a b) (trans_le_one hp hs c d) (hp.trans c d).le
        zero_le_one).trans_eq (one_mul 1)⟩
  have hT := treeTotal_pos' hp
  have hT9 : PairState.treeTotal θ.trans ≤ 9 := by
    unfold PairState.treeTotal PairState.treeWeight
    linarith [(hb .X .M .Y .M).2, (hb .X .Y .Y .M).2, (hb .Y .X .X .M).2, (hb .M .X .Y .X).2,
      (hb .M .Y .Y .X).2, (hb .Y .M .M .X).2, (hb .M .Y .X .Y).2, (hb .M .X .X .Y).2,
      (hb .X .M .M .Y).2]
  have hW : 3 * (δ * δ) ≤ PairState.treeWeight θ.trans s := by
    cases s <;> simp only [PairState.treeWeight]
    · linarith [(hb .X .M .Y .M).1, (hb .X .Y .Y .M).1, (hb .Y .X .X .M).1]
    · linarith [(hb .M .X .Y .X).1, (hb .M .Y .Y .X).1, (hb .Y .M .M .X).1]
    · linarith [(hb .M .Y .X .Y).1, (hb .M .X .X .Y).1, (hb .X .M .M .Y).1]
  rw [PairState.stationaryDist, le_div_iff₀ hT]
  have := mul_le_mul_of_nonneg_left hT9 (by positivity : (0 : ℝ) ≤ δ * δ / 3)
  linarith

omit [Fintype α] in
private theorem alignWeight_some_ge {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) :
    ∀ (A : Alignment α), (∀ c ∈ A, c ≠ (none, none)) → ∀ p : Option α × Option α,
      (δ * δ) ^ A.length ≤ θ.toHMM.toAutomaton.alignWeight (some p) A
  | [], _, p => by simp [AlignmentAutomaton.alignWeight, toAutomaton]
  | c :: A, hA, p => by
      rw [alignWeight_cons, List.length_cons, pow_succ]
      have h1 : δ * δ ≤ θ.toHMM.toAutomaton.weight (some p) c :=
        kern_ge hδ hθ p (hA c List.mem_cons_self)
      have h2 := alignWeight_some_ge hδ hθ A (fun c' hc' => hA c' (List.mem_cons_of_mem _ hc')) c
      calc (δ * δ) ^ A.length * (δ * δ) = (δ * δ) * (δ * δ) ^ A.length := mul_comm _ _
        _ ≤ θ.toHMM.toAutomaton.weight (some p) c *
            θ.toHMM.toAutomaton.alignWeight (some c) A :=
          mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

private theorem likelihood_ge {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hs : θ.IsStochastic)
    (xs ys : List α) :
    δ * δ / 3 * δ * (δ * δ) ^ (xs.length + ys.length) ≤ θ.toHMM.likelihood xs ys := by
  have hp := hθ.pos hδ
  have hδ1 : δ ≤ 1 := (hθ.trans .M .M).trans (trans_le_one hp hs _ _)
  have hdd1 : δ * δ ≤ 1 := by nlinarith
  set A : Alignment α := xs.map (fun a => (some a, none)) ++ ys.map (fun b => (none, some b))
    with hAdef
  have hA : IsAlignment A xs ys := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [A, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;> simp
    · simp [A, List.filterMap_append, List.filterMap_map]
    · simp [A, List.filterMap_append, List.filterMap_map]
  have hlen : A.length = xs.length + ys.length := by simp [A]
  have hle : θ.toHMM.alignProb A ≤ θ.toHMM.likelihood xs ys := by
    rw [likelihood_eq_sum]
    exact List.single_le_sum (fun x hx => by
      obtain ⟨B, -, rfl⟩ := List.mem_map.mp hx
      exact alignWeight_nonneg hp.toHMM.nonneg B none) _
      (List.mem_map_of_mem ((mem_alignments xs ys A).mpr hA))
  refine le_trans ?_ hle
  rcases hAc : A with _ | ⟨c, A'⟩
  · rw [hAc] at hlen
    simp only [List.length_nil] at hlen
    rw [← hlen, pow_zero, mul_one]
    simp only [alignProb, AlignmentAutomaton.alignWeight, toAutomaton]
    nlinarith
  · have hc : c ≠ (none, none) := hA.1 c (by rw [hAc]; exact List.mem_cons_self)
    have hA' : ∀ c' ∈ A', c' ≠ (none, none) := fun c' hc' =>
      hA.1 c' (by rw [hAc]; exact List.mem_cons_of_mem _ hc')
    rw [hAc] at hlen
    simp only [List.length_cons] at hlen
    change _ ≤ θ.toHMM.toAutomaton.weight none c * θ.toHMM.toAutomaton.alignWeight (some c) A'
    have h1 : δ * δ / 3 * δ ≤ θ.toHMM.toAutomaton.weight none c := by
      change δ * δ / 3 * δ ≤ PairState.stationaryDist θ.trans (colState c) * θ.toHMM.emit none c
      exact mul_le_mul (stationaryDist_ge hδ hθ hs _) (le_emit hθ _ _ hc) hδ.le
        (PairState.stationaryDist_pos hp.trans _).le
    have h2 := alignWeight_some_ge hδ hθ A' hA' c
    rw [← hlen, pow_succ]
    calc δ * δ / 3 * δ * ((δ * δ) ^ A'.length * (δ * δ))
        ≤ δ * δ / 3 * δ * ((δ * δ) ^ A'.length * 1) := by
          gcongr
      _ = δ * δ / 3 * δ * (δ * δ) ^ A'.length := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

/-- The criterion of the rows of the first `t` columns of a path of columns. -/
private noncomputable def critF (θ : Param α) (t : ℕ) (p : ℕ → Option α × Option α) : ℝ :=
  θ.criterion (((List.range t).map p).filterMap Prod.fst)
    (((List.range t).map p).filterMap Prod.snd)

private theorem critF_nonpos (hp : θ.Pos) (hs : θ.IsStochastic) (t : ℕ)
    (p : ℕ → Option α × Option α) :
    critF θ t p ≤ 0 :=
  criterion_nonpos hp hs _ _

private theorem critF_ge {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hs : θ.IsStochastic) (t : ℕ)
    (p : ℕ → Option α × Option α) :
    Real.log (δ * δ / 3 * δ) + 2 * t * Real.log (δ * δ) ≤ critF θ t p := by
  have hp := hθ.pos hδ
  have hδ1 : δ ≤ 1 := (hθ.trans .M .M).trans (trans_le_one hp hs _ _)
  set xs := ((List.range t).map p).filterMap Prod.fst
  set ys := ((List.range t).map p).filterMap Prod.snd
  have hlen : xs.length + ys.length ≤ 2 * t := by
    have h1 : xs.length ≤ t := (List.length_filterMap_le _ _).trans (by simp)
    have h2 : ys.length ≤ t := (List.length_filterMap_le _ _).trans (by simp)
    omega
  have hL := likelihood_ge hδ hθ hs xs ys
  have hpos : 0 < δ * δ / 3 * δ * (δ * δ) ^ (xs.length + ys.length) := by positivity
  have hlog := Real.log_le_log hpos hL
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hld : Real.log (δ * δ) ≤ 0 := Real.log_nonpos (by positivity) (by nlinarith)
  have : (2 * t : ℝ) * Real.log (δ * δ) ≤ ((xs.length + ys.length : ℕ) : ℝ) * Real.log (δ * δ) := by
    have : ((xs.length + ys.length : ℕ) : ℝ) ≤ 2 * t := by exact_mod_cast hlen
    nlinarith
  change _ ≤ Real.log (θ.toHMM.likelihood xs ys)
  push_cast at this hlog ⊢
  linarith

end Bounds

/-! ## Kingman's theorem along the stationary chain -/

section KingmanApp

variable [Fintype α]

omit [Fintype α] in
private theorem ofFn_eq_range_map {β : Type*} (p : ℕ → β) (n : ℕ) :
    List.ofFn (fun i : Fin n => p i) = (List.range n).map p := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

omit [Fintype α] in
private theorem measurable_critF [Finite α] (θ : Param α) (t : ℕ) : Measurable (critF θ t) := by
  have : critF θ t = (fun v : Fin t → Option α × Option α =>
      θ.criterion ((List.ofFn v).filterMap Prod.fst) ((List.ofFn v).filterMap Prod.snd)) ∘
        (fun p (i : Fin t) => p i) := by
    funext p
    simp only [critF, Function.comp, ofFn_eq_range_map]
  rw [this]
  exact (measurable_of_countable _).comp (measurable_restr t)

private theorem critF_append {θ : Param α} {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hs : θ.IsStochastic)
    (m n : ℕ) (p : ℕ → Option α × Option α) :
    critF θ m p + critF θ n (sh^[m] p) + 2 * Real.log δ ≤ critF θ (m + n) p := by
  have hrange : (List.range (m + n)).map p =
      (List.range m).map p ++ (List.range n).map (sh^[m] p) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [Function.comp, sh_iterate_apply, Nat.add_comm]
  simp only [critF, hrange, List.filterMap_append]
  have := Param.criterion_append_ge hδ hθ hs (((List.range m).map p).filterMap Prod.fst)
    (((List.range m).map p).filterMap Prod.snd) (((List.range n).map (sh^[m] p)).filterMap Prod.fst)
    (((List.range n).map (sh^[m] p)).filterMap Prod.snd)
  linarith

private theorem ae_tendsto_critF {ν : Measure (ℕ → Option α × Option α)} [IsProbabilityMeasure ν]
    (hE : Ergodic sh ν) {θ : Param α} {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
    (hs : θ.IsStochastic) :
    ∃ c : ℝ, ∀ᵐ p ∂ν, Tendsto (fun t : ℕ => critF θ t p / t) atTop (𝓝 c) := by
  have hp := hθ.pos hδ
  have hδ1 : δ ≤ 1 := (hθ.trans .M .M).trans (trans_le_one hp hs _ _)
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  set f : ℕ → (ℕ → Option α × Option α) → ℝ :=
    fun n p => if n = 0 then 0 else -critF θ n p - 2 * Real.log δ with hf
  have hf_meas : ∀ n, Measurable (f n) := by
    intro n
    by_cases hn : n = 0
    · simp only [f, hn, ite_true]; exact measurable_const
    · simp only [f, hn, ite_false]; exact ((measurable_critF θ n).neg).sub measurable_const
  have hf_nonneg : ∀ n p, 0 ≤ f n p := by
    intro n p
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [f, hn, ite_false]
      linarith [critF_nonpos hp hs n p]
  have hf_int : ∀ n, Integrable (f n) ν := by
    intro n
    refine Integrable.of_bound (hf_meas n).aestronglyMeasurable
      (-Real.log (δ * δ / 3 * δ) - 2 * n * Real.log (δ * δ) - 2 * Real.log δ) ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg n p)]
    by_cases hn : n = 0
    · simp only [f, hn, ite_true, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      have h1 : Real.log (δ * δ / 3 * δ) ≤ 0 :=
        Real.log_nonpos (by positivity) (by nlinarith)
      linarith
    · simp only [f, hn, ite_false]
      linarith [critF_ge hδ hθ hs n p]
  have hf_subadd : ∀ m n, ∀ᵐ p ∂ν, f (m + n) p ≤ f m p + f n (sh^[m] p) := by
    intro m n
    refine Eventually.of_forall fun p => ?_
    by_cases hm : m = 0
    · subst hm; simp [f]
    by_cases hn : n = 0
    · subst hn; simp [f]
    have hmn : m + n ≠ 0 := by omega
    simp only [f, hm, hn, hmn, ite_false]
    linarith [critF_append hδ hθ hs m n p]
  obtain ⟨g, hg_int, hg_inv, hg_lim⟩ :=
    MathlibExt.Dynamics.Ergodic.KingmanWanted.kingman_subadditive hE.toMeasurePreserving f
      hf_meas hf_int (fun n => Eventually.of_forall (hf_nonneg n)) (by simp [f]) hf_subadd
  obtain ⟨c, hc⟩ := hE.ae_eq_const_of_ae_eq_comp_ae hg_int.aestronglyMeasurable
    (by filter_upwards [hg_inv] with p hp; exact hp)
  refine ⟨-c, ?_⟩
  filter_upwards [hg_lim, hc] with p hp hpc
  rw [hpc] at hp
  have heq : ∀ᶠ n : ℕ in atTop, critF θ n p / n = -(f n p / n) - 2 * Real.log δ / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp only [f, hn0, ite_false]
    ring
  rw [tendsto_congr' heq]
  have h2 : Tendsto (fun n : ℕ => 2 * Real.log δ / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  simpa using hp.neg.sub h2

end KingmanApp

/-! ## Almost sure convergence of the normalized criterion -/

section AS

variable [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ₀ : Param α}
  {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}

omit [Fintype α] [MeasurableSpace Ω] in
private theorem pathAlignment_eq_ofFn_iff (ω : Ω) (N : ℕ) (v : Fin N → Option α × Option α) :
    pathAlignment (e ω) (x ω) (y ω) N = List.ofFn v ↔
      (fun i : Fin N => pathColumn (e ω) (x ω) (y ω) i) = v := by
  rw [pathAlignment, ← ofFn_eq_range_map]
  exact List.ofFn_inj

omit [Fintype α] in
private theorem measurable_columns [Finite α] (hlaw : IsPathLaw θ₀ P e x y) :
    Measurable fun ω (k : ℕ) => pathColumn (e ω) (x ω) (y ω) k := by
  refine Measurable.of_eval fun k => measurable_to_countable' fun c => ?_
  have hset : (fun ω => pathColumn (e ω) (x ω) (y ω) k) ⁻¹' {c} =
      ⋃ (v : Fin (k + 1) → Option α × Option α) (_ : v (Fin.last k) = c),
        {ω | pathAlignment (e ω) (x ω) (y ω) (k + 1) = List.ofFn v} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      pathAlignment_eq_ofFn_iff]
    constructor
    · intro h
      exact ⟨_, by simpa using h, rfl⟩
    · rintro ⟨v, hv, h⟩
      rw [← hv, ← h]
      simp
  rw [hset]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
    (hlaw (k + 1) (List.ofFn v) (by simp)).1

omit [Fintype α] in
private theorem map_columns_pre [Finite α] [IsFiniteMeasure P] (hlaw : IsPathLaw θ₀ P e x y) (N : ℕ)
    (v : Fin N → Option α × Option α) :
    P.map (fun ω (k : ℕ) => pathColumn (e ω) (x ω) (y ω) k) (pre N {v}) =
      ENNReal.ofReal (θ₀.toHMM.alignProb (List.ofFn v)) := by
  rw [Measure.map_apply (measurable_columns hlaw) (measurableSet_pre _ _)]
  have hset : (fun ω (k : ℕ) => pathColumn (e ω) (x ω) (y ω) k) ⁻¹' pre N {v} =
      {ω | pathAlignment (e ω) (x ω) (y ω) N = List.ofFn v} := by
    ext ω
    simp only [pre, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      pathAlignment_eq_ofFn_iff]
  rw [hset, ← ofReal_measureReal, (hlaw N (List.ofFn v) (by simp)).2]

private theorem ae_tendsto_pathCriterion_div_of_tendsto [IsProbabilityMeasure P]
    (hs₀ : θ₀.IsStochastic) (hlaw : IsPathLaw θ₀ P e x y) {δ : ℝ} (hδ : 0 < δ)
    (h₀δ : θ₀.Ge δ) {θ : Param α} (hθ : θ.Ge δ) (hs : θ.IsStochastic) {W : ℝ}
    (hW : Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
      (𝓝 W)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t) atTop (𝓝 W) := by
  set Φ : Ω → ℕ → Option α × Option α := fun ω k => pathColumn (e ω) (x ω) (y ω) k with hΦ
  have hΦm : Measurable Φ := measurable_columns hlaw
  set μ := P.map Φ with hμdef
  have hμ := map_columns_pre hlaw
  obtain ⟨ρ, hρ0, hρ1, hρK⟩ := exists_rho (h₀δ.pos hδ) hs₀
  have hP := isProbabilityMeasure_nuM hδ h₀δ hρ0 hρ1 hρK hμ
  have hE := ergodic_sh hδ h₀δ hρ0 hρ1 hρK hμ
  have hac := absolutelyContinuous_nuM hδ h₀δ hρ0 hρ1 hρK hμ
  obtain ⟨c, hc⟩ := ae_tendsto_critF hE hδ hθ hs
  have hcP : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t) atTop
      (𝓝 c) :=
    ae_of_ae_map hΦm.aemeasurable (hac.ae_le hc)
  have hp := hθ.pos hδ
  have hδ1 : δ ≤ 1 := (hθ.trans .M .M).trans (trans_le_one hp hs _ _)
  set B := -Real.log (δ * δ / 3 * δ) - 2 * Real.log (δ * δ) with hB
  have hbound : ∀ (t : ℕ) (ω : Ω), |θ.pathCriterion (e ω) (x ω) (y ω) t / t| ≤ B := by
    intro t ω
    have h1 : Real.log (δ * δ / 3 * δ) ≤ 0 := Real.log_nonpos (by positivity) (by nlinarith)
    have h2 : Real.log (δ * δ) ≤ 0 := Real.log_nonpos (by positivity) (by nlinarith)
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; simp; linarith
    · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hup := critF_nonpos hp hs t (Φ ω)
      have hlo := critF_ge hδ hθ hs t (Φ ω)
      change |critF θ t (Φ ω) / t| ≤ B
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ (by positivity)]
        nlinarith
      · exact (div_nonpos_of_nonpos_of_nonneg hup (by positivity)).trans (by linarith)
  have hint : Tendsto (fun t : ℕ => ∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t / t ∂P) atTop
      (𝓝 (∫ _ω, c ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun t => ?_)
      (integrable_const B) (fun t => Eventually.of_forall fun ω => ?_) hcP
    · exact (((measurable_critF θ t).comp hΦm).div_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hbound t ω
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hint' : Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
      (𝓝 c) := by
    simpa only [integral_div] using hint
  rw [tendsto_nhds_unique hW hint']
  exact hcP

end AS

/-! ## Uniformity and the estimator -/

section Final

@[instance_reducible]
private def pairStateFintype : Fintype PairState where
  elems := {PairState.M, PairState.X, PairState.Y}
  complete := fun s => by cases s <;> simp

attribute [local instance] pairStateFintype

/-- The parameters whose coordinates are within `r` of those of `θb β'`. -/
private def box {B : Type*} (θb : B → Param α) (β' : B) (r : ℝ) : Set B :=
  {β | (∀ s t, |(θb β).trans s t - (θb β').trans s t| < r) ∧
    (∀ a, |(θb β).f a - (θb β').f a| < r) ∧ (∀ b, |(θb β).g b - (θb β').g b| < r) ∧
    (∀ a b, |(θb β).h a b - (θb β').h a b| < r) ∧
    (∀ a b c d, |(θb β).hCtx a b c d - (θb β').hCtx a b c d| < r)}

variable {B : Type*} [TopologicalSpace B] {θb : B → Param α}

private theorem isOpen_box [Finite α] (hθb : ContinuousParam θb) (β' : B) (r : ℝ) :
    IsOpen (box θb β' r) := by
  have h1 : ∀ {g : B → ℝ}, Continuous g → IsOpen {β | |g β - g β'| < r} := fun hg =>
    isOpen_lt (hg.sub continuous_const).abs continuous_const
  simp only [box, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun t => h1 (hθb.trans s t)).inter
    ((isOpen_iInter_of_finite fun a => h1 (hθb.f a)).inter
    ((isOpen_iInter_of_finite fun b => h1 (hθb.g b)).inter
    ((isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => h1 (hθb.h a b)).inter
    (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun d => h1 (hθb.hCtx a b c d)))))

omit [TopologicalSpace B] in
private theorem mem_box_self {β' : B} {r : ℝ} (hr : 0 < r) : β' ∈ box θb β' r := by
  simp [box, hr]

omit [TopologicalSpace B] in
private theorem close_of_mem_box {β β' : B} {r : ℝ} (h : β ∈ box θb β' r) :
    (θb β').Close r (θb β) where
  trans s t := (h.1 s t).le
  f a := (h.2.1 a).le
  g b := (h.2.2.1 b).le
  h a b := (h.2.2.2.1 a b).le
  hCtx a b c d := (h.2.2.2.2 a b c d).le

private theorem exists_net [Finite α] (hθb : ContinuousParam θb) {K : Set B} (hK : IsCompact K)
    {r : ℝ}
    (hr : 0 < r) : ∃ t : Finset B, (∀ β ∈ t, β ∈ K) ∧ ∀ β ∈ K, ∃ β' ∈ t, β ∈ box θb β' r := by
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun β' => box θb β' r)
    (fun β' _ => (isOpen_box hθb β' r).mem_nhds (mem_box_self hr))
  refine ⟨t, htK, fun β hβ => ?_⟩
  have := hcov hβ
  simp only [Set.mem_iUnion] at this
  obtain ⟨β', hβ', hmem⟩ := this
  exact ⟨β', hβ', hmem⟩


end Final

/-- **Consistency of the maximum-criterion estimator** (Arribas-Gil and Matias 2011, Corollary, part
i). Let `α` be finite, `P` a probability measure, `θ₀ ∈ Θ₀` (`InThetaZero`), and let `e`, `x`, `y`
have the law of `θ₀` (`IsPathLaw θ₀ P e x y`). Let `θb : B → Param α` be a continuous
parametrization (`ContinuousParam`) into parameters whose rows of `π` and laws have total mass `1`
(`Param.IsStochastic`) and that satisfy (i)–(iii), let `δ > 0` with `B_δ = {β | (θb β).Ge δ}`
compact, let `β₀ ∈ B_δ` with `θb β₀ = θ₀`, let `W β` be the limit of
`t⁻¹ ∫ (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P` for every `β ∈ B_δ`, and assume that
`W β < W β₀` for every `β ∈ B_δ` other than `β₀`. Let `est xs ys ∈ B_δ` maximize
`β ↦ (θb β).criterion xs ys` over `B_δ`, for all sequences `xs`, `ys`. Then almost surely the
estimates `est` of the two rows of `pathAlignment (e ω) (x ω) (y ω) t` converge to `β₀` as `t` tends
to infinity.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part i). The
compactness of `B_δ` is a hypothesis here. -/
public theorem tendsto_estimator [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ : Param α} (h₀ : InThetaZero θ₀)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y)
    {B : Type*} [TopologicalSpace B] (θb : B → Param α) (hθb : ContinuousParam θb)
    (hΘ : ∀ β, (θb β).IsStochastic ∧ (θb β).Identifiable) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact {β | (θb β).Ge δ}) {β₀ : B} (hβ₀ : θb β₀ = θ₀) (hβ₀δ : (θb β₀).Ge δ)
    (W : B → ℝ)
    (hW : ∀ β, (θb β).Ge δ →
      Tendsto (fun t : ℕ => (∫ ω, (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
        (𝓝 (W β)))
    (huniq : ∀ β, (θb β).Ge δ → β ≠ β₀ → W β < W β₀) (est : List α → List α → B)
    (hest : ∀ xs ys, (θb (est xs ys)).Ge δ ∧
      ∀ β, (θb β).Ge δ → (θb β).criterion xs ys ≤ (θb (est xs ys)).criterion xs ys) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => est ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
      ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd)) atTop (𝓝 β₀) := by
  set K := {β | (θb β).Ge δ} with hK
  have h₀δ : θ₀.Ge δ := hβ₀ ▸ hβ₀δ
  have has : ∀ β ∈ K, ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ => (θb β).pathCriterion (e ω) (x ω) (y ω) t / t) atTop (𝓝 (W β)) :=
    fun β hβ => ae_tendsto_pathCriterion_div_of_tendsto h₀.1 hlaw hδ h₀δ hβ (hΘ β).1 (hW β hβ)
  have hWclose : ∀ β ∈ K, ∀ β' ∈ K, ∀ r, (θb β').Close r (θb β) →
      |W β' - W β| ≤ 8 * r / δ := by
    intro β hβ β' hβ' r hc
    obtain ⟨ω, h1, h2⟩ := ((has β hβ).and (has β' hβ')).exists
    have hb : ∀ᶠ t : ℕ in atTop, |(θb β').pathCriterion (e ω) (x ω) (y ω) t / t -
        (θb β).pathCriterion (e ω) (x ω) (y ω) t / t| ≤ 8 * r / δ := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact Param.abs_pathCriterion_div_sub_le hδ hβ' hβ hc _ _ _ ht
    exact le_of_tendsto (h2.sub h1).abs hb
  have hnet : ∀ n : ℕ, ∃ t : Finset B, (∀ β ∈ t, β ∈ K) ∧
      ∀ β ∈ K, ∃ β' ∈ t, β ∈ box θb β' (1 / ((n : ℝ) + 1)) :=
    fun n => exists_net hθb hcomp (by positivity)
  choose net hnetK hnetcov using hnet
  have hE : ∀ᵐ ω ∂P, (∀ n, ∀ β' ∈ net n, Tendsto
      (fun t : ℕ => (θb β').pathCriterion (e ω) (x ω) (y ω) t / t) atTop (𝓝 (W β'))) ∧
      Tendsto (fun t : ℕ => (θb β₀).pathCriterion (e ω) (x ω) (y ω) t / t) atTop
        (𝓝 (W β₀)) :=
    (ae_all_iff.mpr fun n => (eventually_all_finset (net n)).mpr fun β' hβ' =>
      has β' (hnetK n β' hβ')).and (has β₀ hβ₀δ)
  filter_upwards [hE] with ω hω
  obtain ⟨hnetω, -⟩ := hω
  set wt : B → ℕ → ℝ := fun β t => (θb β).pathCriterion (e ω) (x ω) (y ω) t / t with hwt
  have hunif : ∀ ε > 0, ∀ᶠ t : ℕ in atTop, ∀ β ∈ K, |wt β t - W β| ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε * δ / 24 by positivity)
    have hr : 8 * (1 / ((n : ℝ) + 1)) / δ ≤ ε / 3 := by
      rw [div_le_iff₀ hδ]
      have : 1 / ((n : ℝ) + 1) < ε * δ / 24 := hn
      nlinarith
    have hfin : ∀ᶠ t : ℕ in atTop, ∀ β' ∈ net n, |wt β' t - W β'| ≤ ε / 3 := by
      rw [eventually_all_finset]
      intro β' hβ'
      filter_upwards [(Metric.tendsto_nhds.mp (hnetω n β' hβ')) (ε / 3) (by positivity)]
        with t ht
      rw [Real.dist_eq] at ht
      exact ht.le
    filter_upwards [hfin, eventually_ge_atTop 1] with t ht ht1 β hβ
    obtain ⟨β', hβ'net, hβbox⟩ := hnetcov n β hβ
    have hc := close_of_mem_box hβbox
    have h1 : |wt β t - wt β' t| ≤ 8 * (1 / ((n : ℝ) + 1)) / δ :=
      Param.abs_pathCriterion_div_sub_le hδ hβ (hnetK n β' hβ'net) hc.symm _ _ _ ht1
    have h2 := ht β' hβ'net
    have h3 := hWclose β hβ β' (hnetK n β' hβ'net) _ hc
    have t1 := abs_sub_le (wt β t) (wt β' t) (W β)
    have t2 := abs_sub_le (wt β' t) (W β') (W β)
    calc |wt β t - W β| ≤ |wt β t - wt β' t| + |wt β' t - W β'| + |W β' - W β| := by linarith
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hWcont : ContinuousOn W K := by
    intro β hβ
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hr : 0 < ε * δ / 16 := by positivity
    filter_upwards [nhdsWithin_le_nhds ((isOpen_box hθb β _).mem_nhds (mem_box_self hr)),
      self_mem_nhdsWithin] with β'' hbox hK''
    rw [Real.dist_eq, abs_sub_comm]
    have := hWclose β'' hK'' β hβ _ (close_of_mem_box hbox)
    have h8 : 8 * (ε * δ / 16) / δ = ε / 2 := by field_simp; ring
    linarith
  rw [tendsto_nhds]
  intro U hU hβ₀U
  by_cases hK'e : (K \ U).Nonempty
  · obtain ⟨βs, hβsK', hmax⟩ := (hcomp.diff hU).exists_isMaxOn hK'e (hWcont.mono Set.sdiff_subset)
    have hne : βs ≠ β₀ := fun h => hβsK'.2 (h ▸ hβ₀U)
    have hγ : 0 < W β₀ - W βs := sub_pos.mpr (huniq βs hβsK'.1 hne)
    filter_upwards [hunif ((W β₀ - W βs) / 3) (by positivity), eventually_ge_atTop 1]
      with t ht ht1
    set xs := (pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst
    set ys := (pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd
    obtain ⟨hestK, hestmax⟩ := hest xs ys
    by_contra hnot
    have hmem : est xs ys ∈ K \ U := ⟨hestK, hnot⟩
    have h1 := ht (est xs ys) hestK
    have h2 := ht β₀ hβ₀δ
    have h3 : W (est xs ys) ≤ W βs := hmax hmem
    have h4 : wt β₀ t ≤ wt (est xs ys) t :=
      div_le_div_of_nonneg_right (hestmax β₀ hβ₀δ) (by positivity)
    rw [abs_le] at h1 h2
    linarith [h1.2, h2.1]
  · refine Eventually.of_forall fun t => ?_
    by_contra hnot
    exact hK'e ⟨_, (hest _ _).1, hnot⟩

end WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted
