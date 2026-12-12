/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Card
public import MathlibExt.Probability.Statistics.Measurement.StructuralEquation
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ancestor and descendant identification from single-gene perturbations

In the log-linear SEM, a guide adds a constant to one structural equation; it does not
replace that equation. We compare a guide and a control at the same positive depth and with
the same distribution of the exogenous terms. The distribution can be different for different
comparisons. Within a comparison the terms can be arbitrarily dependent across genes: they
include the intercepts, covariate effects, hidden common causes and structural errors.

The zero-count probability detects a nonzero total effect under both observation laws, without
requiring expression to have a finite mean. Total effects can cancel, but they cannot cancel
on a cover of the reachability order. Taking the transitive closure therefore recovers exactly
the strict descendant relation, and reversing it recovers the ancestors. Topological ranks are
witnesses of acyclicity, not data needed by the reconstruction.

The common comparison is available under interventions, or from observed assignment with
appropriate overlap and a common conditional nuisance law. Merely seeing every guide somewhere
is not the same condition: `noOverlap_same_counts_different_ancestry` gives an example.

## Reference

K. Park and H. Li, *Confounder-robust causal discovery and inference in Perturb-seq using
proxy and instrumental variables*, arXiv:2601.01830v2, §§2.1–3 and §4.1.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.PerturbSeq

open MeasureTheory ProbabilityTheory Matrix Relation
open MathlibExt.Probability.Statistics.Measurement

private theorem path_rank {V : Type*} {R : V → V → Prop} {r : V → ℕ}
    (hr : ∀ a b, R a b → r a < r b) {a b : V} (h : TransGen R a b) : r a < r b := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact ih.trans (hr _ _ h)

-- A nonzero term of the recursion either stays at the source or extends a path by one edge.
private theorem response_path_or_eq {V : Type*} [Fintype V] [DecidableEq V]
    (B S : Matrix V V ℝ) (r : V → ℕ)
    (hr : ∀ i j, B i j ≠ 0 → r j < r i) (hs : S = 1 + B * S)
    (j i : V) (hn : S i j ≠ 0) : j = i ∨ TransGen (fun u v => B v u ≠ 0) j i := by
  by_cases hji : j = i
  · exact Or.inl hji
  right
  have he := congrArg (fun M : Matrix V V ℝ => M i j) hs
  simp only [Matrix.add_apply, Matrix.one_apply_ne' hji, zero_add, Matrix.mul_apply] at he
  have hex : ∃ k, B i k * S k j ≠ 0 := by
    by_contra! h
    exact hn (he.trans (Finset.sum_eq_zero fun k _ => h k))
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hb, hS⟩ := mul_ne_zero_iff.mp hk
  have _hlt := hr i k hb
  rcases response_path_or_eq B S r hr hs j k hS with rfl | hp
  · exact .single hb
  · exact hp.tail hb
termination_by r i

private theorem response_diag {V : Type*} [Fintype V] [DecidableEq V]
    (B S : Matrix V V ℝ) (r : V → ℕ)
    (hr : ∀ i j, B i j ≠ 0 → r j < r i) (hs : S = 1 + B * S) (i : V) : S i i = 1 := by
  have he := congrArg (fun M : Matrix V V ℝ => M i i) hs
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply] at he
  have hz (k : V) : B i k * S k i = 0 := by
    by_contra hn
    obtain ⟨hb, hS⟩ := mul_ne_zero_iff.mp hn
    have hki := hr i k hb
    rcases response_path_or_eq B S r hr hs i k hS with h | hp
    · exact hki.ne (congrArg r h.symm)
    · exact (not_lt_of_ge hki.le) (path_rank (fun a b => hr b a) hp)
  simpa only [Finset.sum_eq_zero (fun k _ => hz k), add_zero] using he

-- A cover has just the direct edge: every other nonzero summand would give an intermediate node.
private theorem response_cover {V : Type*} [Fintype V] [DecidableEq V]
    (B S : Matrix V V ℝ) (r : V → ℕ)
    (hr : ∀ i j, B i j ≠ 0 → r j < r i) (hs : S = 1 + B * S) {j i : V}
    (hp : TransGen (fun u v => B v u ≠ 0) j i)
    (hc : ¬ ∃ k, TransGen (fun u v => B v u ≠ 0) j k ∧ TransGen (fun u v => B v u ≠ 0) k i) :
    S i j = B i j ∧ B i j ≠ 0 := by
  have hji : j ≠ i := fun h => (path_rank (fun a b => hr b a) hp).ne (congrArg r h)
  have hB : B i j ≠ 0 := by
    cases hp with
    | single h => exact h
    | tail h₁ h₂ => exact (hc ⟨_, h₁, .single h₂⟩).elim
  refine ⟨?_, hB⟩
  have he := congrArg (fun M : Matrix V V ℝ => M i j) hs
  simp only [Matrix.add_apply, Matrix.one_apply_ne' hji, zero_add, Matrix.mul_apply] at he
  rw [he, Fintype.sum_eq_single j, response_diag B S r hr hs, mul_one]
  intro k hkj
  by_contra hn
  obtain ⟨hb, hS⟩ := mul_ne_zero_iff.mp hn
  rcases response_path_or_eq B S r hr hs j k hS with h | h
  · exact hkj h.symm
  · exact hc ⟨k, h, .single hb⟩

-- Split any interval that is not a cover. Both new rank gaps are strictly smaller.
private theorem path_of_covers {V : Type*} {R Q : V → V → Prop} (r : V → ℕ)
    (hr : ∀ a b, R a b → r a < r b)
    (hc : ∀ a b, TransGen R a b → (¬ ∃ k, TransGen R a k ∧ TransGen R k b) → Q a b)
    {a b : V} (hp : TransGen R a b) : TransGen Q a b := by
  by_cases h : ∃ k, TransGen R a k ∧ TransGen R k b
  · obtain ⟨k, hak, hkb⟩ := h
    have _hak := path_rank hr hak
    have _hkb := path_rank hr hkb
    exact (path_of_covers r hr hc hak).trans (path_of_covers r hr hc hkb)
  · exact .single (hc a b hp h)
termination_by r b - r a
decreasing_by all_goals omega

/-- For a finite DAG with edge `j → i` exactly when `B i j ≠ 0`, its strict reachability
relation is the transitive closure of the nonzero off-diagonal entries of `(1 - B)⁻¹`.
Here `r` takes values below the number of vertices and increases strictly along edges.

Sources: Park and Li, arXiv:2601.01830v2, §3, Assumption 1 and Theorem 1; §4.1
(descendants of descendants). The cover argument is derived here. -/
theorem path_iff_chain_nonzero_response {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (r : V → ℕ)
    (hbound : ∀ i, r i < Fintype.card V) (hr : ∀ i j, B i j ≠ 0 → r j < r i) (j i : V) :
    TransGen (fun u v => B v u ≠ 0) j i ↔
      TransGen (fun u v => u ≠ v ∧ (1 - B)⁻¹ v u ≠ 0) j i := by
  let S := (1 - B)⁻¹
  have hmul : (1 - B) * S = 1 := Matrix.mul_nonsing_inv _
    (isUnit_det_one_sub_of_topologicalOrder B r hbound hr)
  rw [sub_mul, one_mul] at hmul
  have hs : S = 1 + B * S := eq_add_of_sub_eq hmul
  constructor
  · intro hp
    refine path_of_covers r (fun a b => hr b a) ?_ hp
    intro a b hab hc
    obtain ⟨he, hn⟩ := response_cover B S r hr hs hab hc
    exact ⟨fun h => (hr b a hn).ne (congrArg r h), ne_of_eq_of_ne he hn⟩
  · intro hp
    refine Relation.transGen_minimal (r := fun u v => u ≠ v ∧ S v u ≠ 0)
      (r' := TransGen (fun u v => B v u ≠ 0)) ?_ j i hp
    intro a b h
    exact (response_path_or_eq B S r hr hs a b h.2).resolve_left h.1

/-- The count law given log mean `t`: Poisson with mean `exp t` for `none`, or negative
binomial with that mean and positive size `s` for `some s` (dispersion `1/s`).

Sources: Park and Li, arXiv:2601.01830v2, §2.2, equation (1) and the two expression models. -/
def countLaw (size : Option {s : ℝ // 0 < s}) (t : ℝ) : Measure ℕ :=
  match size with
  | none => ProbabilityTheory.poissonMeasure (Real.exp t).toNNReal
  | some s => negBinomialMeasure s.val (Real.exp t)

private theorem zero_mass_none (t : ℝ) : (countLaw none t).real {0} = Real.exp (-Real.exp t) := by
  unfold countLaw
  simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    Real.coe_toNNReal _ (Real.exp_pos t).le] using
    ProbabilityTheory.poissonMeasure_real_singleton (Real.exp t).toNNReal 0

private theorem zero_mass_some (s : {x : ℝ // 0 < x}) (t : ℝ) :
    (countLaw (some s) t).real {0} = (s.val / (s.val + Real.exp t)) ^ s.val := by
  rw [countLaw, negBinomialMeasure_real_singleton s.property (Real.exp_pos _).le,
    negBinomialReal_zero]

private theorem zero_mass_measurable (s : Option {x : ℝ // 0 < x}) :
    Measurable (fun t => (countLaw s t).real {0}) := by
  cases s with
  | none => simp only [zero_mass_none]; fun_prop
  | some s => simp only [zero_mass_some]; fun_prop

private theorem zero_mass_strictAnti (s : Option {x : ℝ // 0 < x}) :
    StrictAnti (fun t => (countLaw s t).real {0}) := by
  intro a b hab
  cases s with
  | none => simpa only [zero_mass_none, Real.exp_lt_exp, neg_lt_neg_iff] using hab
  | some s =>
    simp only [zero_mass_some]
    exact Real.rpow_lt_rpow (div_nonneg s.property.le (add_pos s.property (Real.exp_pos _)).le)
      (div_lt_div_of_pos_left s.property (add_pos s.property (Real.exp_pos _))
        (add_lt_add_right (Real.exp_lt_exp.mpr hab) _)) s.property

private theorem zero_mass_bound (s : Option {x : ℝ // 0 < x}) (t : ℝ) :
    ‖(countLaw s t).real {0}‖ ≤ 1 := by
  cases s with
  | none =>
    rw [zero_mass_none, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.exp_pos t).le
  | some s =>
    have : IsProbabilityMeasure (negBinomialMeasure s.val (Real.exp t)) :=
      isProbabilityMeasure_negBinomialMeasure s.property (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one (μ := negBinomialMeasure s.val (Real.exp t))

private theorem integrated_zero_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : Ω → ℝ) (hz : Measurable z)
    (s : Option {x : ℝ // 0 < x}) :
    StrictAnti (fun d => ∫ ω, (countLaw s (z ω + d)).real {0} ∂P) := by
  have hint (d : ℝ) : Integrable (fun ω => (countLaw s (z ω + d)).real {0}) P :=
    (integrable_const (1 : ℝ)).mono' ((zero_mass_measurable s).comp
      (hz.add measurable_const)).aestronglyMeasurable (ae_of_all _ fun ω => zero_mass_bound s _)
  intro a b hab
  have hlt (ω : Ω) := zero_mass_strictAnti s (add_lt_add_right hab (z ω))
  have hle := ae_of_all P fun ω => (hlt ω).le
  refine (integral_mono_ae (hint b) (hint a) hle).lt_of_ne ?_
  intro heq
  have hae := (integral_eq_iff_of_ae_le (hint b) (hint a) hle).mp heq
  obtain ⟨ω, hω⟩ := hae.exists
  exact (hlt ω).ne hω

/-- The marginal probability of count zero at coordinate `i` for a fixed positive sequencing
depth `ℓ` (represented by `logDepth = log ℓ`). Given a common exogenous drive `e ω`, add the
soft intervention `d` to the structural equations and average the observation law at log mean
`logDepth + ((1 - B)⁻¹ (e ω + d))ᵢ` over `P`. The intended parameter domain is acyclic `B`.

Sources: Park and Li, arXiv:2601.01830v2, §2.2, equations (1)–(2); the zero-count observable
rather than the mean contrast of §4.1 is derived here. -/
def armZeroProb {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (P : Measure Ω) (B : Matrix V V ℝ)
    (e : Ω → V → ℝ) (logDepth : ℝ) (size : Option {s : ℝ // 0 < s}) (d : V → ℝ) (i : V) : ℝ :=
  ∫ ω, (countLaw size (logDepth + ((1 - B)⁻¹ *ᵥ (e ω + d)) i)).real {0} ∂P

/-- In an acyclic model the zero-count functional can be evaluated on any solution `y` of the
structural equations `y = B y + (e + d)`; it is not necessary to observe the exogenous drive.
Here the depth is `exp logDepth` and the measurement size has the convention of `countLaw`.

Sources: Park and Li, arXiv:2601.01830v2, §2.2, equations (1)–(2); reduced-form substitution
is derived here. -/
theorem armZeroProb_eq_of_structural {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] (P : Measure Ω)
    (B : Matrix V V ℝ) (r : V → ℕ) (hbound : ∀ i, r i < Fintype.card V)
    (hr : ∀ i j, B i j ≠ 0 → r j < r i) (e y : Ω → V → ℝ) (logDepth : ℝ)
    (size : Option {s : ℝ // 0 < s}) (d : V → ℝ) (i : V)
    (hy : ∀ ω, y ω = B *ᵥ y ω + (e ω + d)) :
    armZeroProb P B e logDepth size d i = ∫ ω, (countLaw size (logDepth + y ω i)).real {0} ∂P := by
  have hu := isUnit_det_one_sub_of_topologicalOrder B r hbound hr
  have hsol (ω : Ω) : (1 - B)⁻¹ *ᵥ (e ω + d) = y ω := by
    calc
      (1 - B)⁻¹ *ᵥ (e ω + d) = (1 - B)⁻¹ *ᵥ ((1 - B) *ᵥ y ω) := by
        congr 1
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, eq_sub_iff_add_eq]
        simpa [add_comm] using (hy ω).symm
      _ = y ω := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  simp only [armZeroProb, hsol]

/-- Fix a depth and covariate stratum with probability law `P`. Suppose each single-guide
assignment event is independent of a measurable hidden-state event `E` in this stratum.
Then conditioning on *any* arm of positive probability, including the non-targeting control,
leaves the probability of `E` unchanged. `D : Ω → Option V` enforces at most one guide.

Sources: Park and Li, arXiv:2601.01830v2, §§2.1–2.2, the single-guide design and assignment
independence following equation (2). The explicit positive-support formulation is derived here. -/
theorem conditional_hidden_event_of_single_guides {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → Option V)
    (hD : ∀ a, MeasurableSet {ω | D ω = a}) {E : Set Ω} (hE : MeasurableSet E)
    (hind : ∀ j, IndepSet {ω | D ω = some j} E P) (arm : Option V)
    (hpos : P {ω | D ω = arm} ≠ 0) :
    (ProbabilityTheory.cond P {ω | D ω = arm}).real E = P.real E := by
  classical
  let := Fintype.ofFinite V
  let A (a : Option V) : Set Ω := {ω | D ω = a}
  have partition (F : Set Ω) (hF : MeasurableSet F) :
      P.real (A none ∩ F) + ∑ j, P.real (A (some j) ∩ F) = P.real F := by
    rw [← Fintype.sum_option (fun a => P.real (A a ∩ F))]
    have hun : (⋃ a, A a ∩ F) = F := by
      ext ω
      simp [A]
    calc
      ∑ a, P.real (A a ∩ F) = P.real (⋃ a, A a ∩ F) := by
        apply (measureReal_iUnion_fintype (μ := P) _ (fun a => (hD a).inter hF)).symm
        intro a b hab
        exact Set.disjoint_left.mpr fun ω ha hb => hab (ha.1.symm.trans hb.1)
      _ = P.real F := congrArg P.real hun
  have hsome (j : V) : P.real (A (some j) ∩ E) = P.real (A (some j)) * P.real E := by
    rw [measureReal_def, (indepSet_iff_measure_inter_eq_mul (hD (some j)) hE P).mp (hind j),
      ENNReal.toReal_mul]
    rfl
  have hfactor : P.real (A arm ∩ E) = P.real (A arm) * P.real E := by
    cases arm with
    | some j => exact hsome j
    | none =>
      have htotal := partition E hE
      have hsum := partition Set.univ MeasurableSet.univ
      simp only [Set.inter_univ, probReal_univ] at hsum
      simp only [hsome, ← Finset.sum_mul] at htotal
      linear_combination htotal - P.real E * hsum
  change (ProbabilityTheory.cond P (A arm)).real E = _
  have hn : P.real (A arm) ≠ 0 := (ENNReal.toReal_pos hpos (measure_ne_top _ _)).ne'
  rw [measureReal_def, cond_apply (hD arm), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (P.real (A arm))⁻¹ * P.real (A arm ∩ E) = P.real E
  rw [hfactor, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- **Single-gene perturbation identifiability.** For each guide `j`, compare an untreated and
an exclusively `j`-treated arm with the same positive depth, exogenous law `P j` and drive `e j`.
The finite coefficient graph has exactly the nonzero coefficients as edges, and its rank `r`
increases along edges. All guide increments `τ j` are nonzero. For either observation family,
there is a directed path from `j` to `i` exactly when a nonempty chain of off-diagonal
zero-count probability changes leads from `j` to `i`. This identifies every strict descendant
set by fixing `j`, and every strict ancestor set by fixing `i`; the right side uses only arm
observations. No independence among coordinates of the common drive or moment bounds are needed.

Sources: Park and Li, arXiv:2601.01830v2, §2.2, equations (1)–(2); §3, Assumption 1 and
Theorem 1; §4.1, transitive closure. The zero-count proof and explicit common-stratum
interpretation are derived here. -/
theorem identifiable_ancestry {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (B : Matrix V V ℝ)
    (r : V → ℕ) (hbound : ∀ i, r i < Fintype.card V) (hr : ∀ i j, B i j ≠ 0 → r j < r i)
    (τ : V → ℝ) (hτ : ∀ j, τ j ≠ 0) (P : V → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (e : V → Ω → V → ℝ) (he : ∀ j k, Measurable fun ω => e j ω k) (logDepth : V → ℝ)
    (size : V → Option {s : ℝ // 0 < s}) (j i : V) :
    TransGen (fun u v => B v u ≠ 0) j i ↔ TransGen (fun u v => u ≠ v ∧
      armZeroProb (P u) B (e u) (logDepth u) (size v) (Pi.single u (τ u)) v ≠
        armZeroProb (P u) B (e u) (logDepth u) (size v) 0 v) j i := by
  rw [path_iff_chain_nonzero_response B r hbound hr]
  suffices hh : ∀ u v, armZeroProb (P u) B (e u) (logDepth u) (size v) (Pi.single u (τ u)) v ≠
      armZeroProb (P u) B (e u) (logDepth u) (size v) 0 v ↔ (1 - B)⁻¹ v u ≠ 0 by
    simp_rw [hh]
  intro u v
  let S := (1 - B)⁻¹
  let z (ω : Ω) := logDepth u + (S *ᵥ e u ω) v
  have hz : Measurable z := by
    simp only [z, Matrix.mulVec_apply_eq_sum]
    fun_prop (disch := exact he _ _)
  have ht := (integrated_zero_strictAnti (P u) z hz (size v)).injective
  have shift (ω : Ω) : logDepth u + (S *ᵥ (e u ω + Pi.single u (τ u))) v =
      z ω + S v u * τ u := by
    rw [Matrix.mulVec_add, Matrix.mulVec_single]
    change logDepth u + ((S *ᵥ e u ω) v + S v u * τ u) = _
    exact (add_assoc _ _ _).symm
  simp only [armZeroProb, ← show S = (1 - B)⁻¹ from rfl, shift, add_zero]
  change (∫ ω, (countLaw (size v) (z ω + S v u * τ u)).real {0} ∂P u) ≠
      (∫ ω, (countLaw (size v) (z ω)).real {0} ∂P u) ↔ _
  have h0 : (∫ ω, (countLaw (size v) (z ω + 0)).real {0} ∂P u) =
      ∫ ω, (countLaw (size v) (z ω)).real {0} ∂P u := by simp
  rw [← h0, ht.ne_iff]
  exact ⟨fun h h' => h (by rw [h', zero_mul]), fun h => mul_ne_zero h (hτ u)⟩

/-- The number of strict ancestors is a topological rank: every nonempty directed path leads
to a strictly larger ancestor set. Thus sorting by ancestor count (breaking ties arbitrarily)
gives a causal order. The rank `r` need only certify acyclicity.

Sources: Park and Li, arXiv:2601.01830v2, §3 and §4.3 (causal ordering from ancestral
information); the ancestor-count rank is derived here. -/
theorem ancestorCount_lt_of_path {V : Type*} [Finite V] (B : Matrix V V ℝ) (r : V → ℕ)
    (hr : ∀ i j, B i j ≠ 0 → r j < r i) {a b : V} (hp : TransGen (fun u v => B v u ≠ 0) a b) :
    {u | TransGen (fun x y => B y x ≠ 0) u a}.ncard <
      {u | TransGen (fun x y => B y x ≠ 0) u b}.ncard := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun u hu => TransGen.trans hu hp, fun hsub => ?_⟩
  exact (lt_irrefl (r a)) (path_rank (fun x y => hr y x) (hsub hp))

/-- Two-gene Poisson observation kernel at depth one, with a possible coefficient `b` from
first to second gene. The guide is `some false` or `some true`, or `none` for control.
Writing `d₀,d₁` for its two indicators, the structural log expressions are `z₀ = d₀`,
`z₁ = b z₀ + d₁ - b x`, at observed scalar covariate `x`, with no hidden or random drive.
Both direct guide increments are one. Given these means, counts are independent.

Sources: Derived example in the model of Park and Li, arXiv:2601.01830v2, §2.2,
equations (1)–(2); not an example attributed to the authors. -/
def twoGeneCounts (b x : ℝ) (arm : Option Bool) : Measure (ℕ × ℕ) :=
  let d₀ : ℝ := if arm = some false then 1 else 0
  let d₁ : ℝ := if arm = some true then 1 else 0
  (countLaw none d₀).prod (countLaw none (b * d₀ + d₁ - b * x))

/-- **No overlap.** If the observed covariate equals the first guide indicator, the edgeless
and one-edge two-gene SEMs give the same full count-pair law on each of the three observed
arms, but disagree on reachability from the first gene to the second. Giving positive mass
to each arm does not fix the lack of within-stratum overlap; no latent confounding is used.

Sources: Counterexample derived here for the observational reading of Park and Li,
arXiv:2601.01830v2, §2.2 and §3, Theorem 1, without overlap; not a counterexample to
identification from comparable interventional laws. -/
theorem noOverlap_same_counts_different_ancestry :
    (∀ a : Option Bool, let x : ℝ := if a = some false then 1 else 0
      twoGeneCounts 0 x a = twoGeneCounts 1 x a) ∧
    ¬ TransGen (fun u v : Bool => u = false ∧ v = true ∧ (0 : ℝ) ≠ 0) false true ∧
      TransGen (fun u v : Bool => u = false ∧ v = true ∧ (1 : ℝ) ≠ 0) false true := by
  refine ⟨fun a => ?_, ?_, .single ⟨rfl, rfl, one_ne_zero⟩⟩
  · dsimp [twoGeneCounts]
    congr 2
    ring
  · intro h
    obtain ⟨_, _, hh⟩ := TransGen.tail'_iff.mp h
    exact hh.2.2 rfl

end Domains.Biology.Omics.PerturbSeq
