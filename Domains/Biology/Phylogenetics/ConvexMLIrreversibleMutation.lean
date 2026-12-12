/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Causality.MissingData.ObservedLikelihood
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ConvexML for reconstructed irreversible mutations

The optimization starts with the ancestor–descendant transitions in the conservative reconstruction.
`maskedLikelihood_eq` separates the independent mask from the reconstructed transition product;
`maskedLikelihood_of_prunable` derives its prefix law by summing over the original forest.
`logLikelihood_eq_groupedScore` groups repeated observations into cut and uncut
counts, and `penalizedScore_concave` permits fractional pseudocounts on individual edges. The
only topology data required by the optimization are the edge sets on the observed paths and
on the root-to-leaf paths. The results therefore apply to arbitrary fixed path families as well.

The objective used for comparing maxima is the probability itself, including zero. Its real
logarithm is used only on the positive-likelihood domain. No optimizer existence, uniqueness,
or strict concavity is assumed in the normalization result.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ConvexML

open Finset Set

/-- An indexed reconstructed transition records a finite ancestor–descendant edge path and its
endpoint states. `none` is uncut; `some n` is mutated label number `n + 1`. Missing entries are
skipped in selecting the nearest observed ancestor, not represented by `none`.

Sources: Prillo, Ravoor, Yosef and Song, *ConvexML*, doi:10.1093/sysbio/syaf054, Eqs. (11)–(12). -/
structure Observation (E : Type*) where
  /-- Edges from the nearest observed ancestor to the observed descendant for one character.
Sources: Prillo et al., *ConvexML*, Eq. (11), doi:10.1093/sysbio/syaf054. -/
  path : Finset E
  /-- Character state at the ancestor (`none` means uncut).
Sources: Prillo et al., *ConvexML*, Eq. (12), doi:10.1093/sysbio/syaf054. -/
  initial : Option ℕ
  /-- Character state at the descendant (`none` means uncut).
Sources: Prillo et al., *ConvexML*, Eq. (12), doi:10.1093/sysbio/syaf054. -/
  final : Option ℕ

/-- For a probability mass function `q` on mutated labels, initial and final states `u, v`, and
exposure `x` (cut rate times path length), the uncut-to-uncut probability is `exp (-x)`, and
uncut-to-mutated label `j` has probability `(1 - exp (-x)) * q j`. A mutated state is absorbing.
The formula is defined for all real `x`; the probability interpretation requires `0 ≤ x`.

Sources: Prillo et al., *ConvexML*, Eqs. (2), (12), doi:10.1093/sysbio/syaf054. -/
noncomputable def transition (q : PMF ℕ) : Option ℕ → Option ℕ → ℝ → ℝ
  | none, none, x => Real.exp (-x)
  | none, some j, x => (1 - Real.exp (-x)) * (q j).toReal
  | some _, none, _ => 0
  | some i, some j, _ => if i = j then 1 else 0

/-- The length of a finite edge path `p` is the linear functional `l ↦ ∑ e ∈ p, l e` on real
edge assignments. The empty path has length zero.

Sources: Prillo et al., *ConvexML*, notation preceding Eq. (12), doi:10.1093/sysbio/syaf054. -/
noncomputable def pathLength {E : Type*} (p : Finset E) : (E → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ p, LinearMap.proj e

private theorem pathLength_apply {E : Type*} (p : Finset E) (l : E → ℝ) :
    pathLength p l = ∑ e ∈ p, l e := by simp [pathLength, LinearMap.sum_apply]

/-- For fixed root-to-leaf paths `p`, a chronogram of depth `d` is an assignment `l` with `d ≥ 0`,
every edge length nonnegative and the sum of lengths on every leaf path equal to `d`.

Sources: Prillo et al., *ConvexML*, Eqs. (3), (14)–(15), doi:10.1093/sysbio/syaf054. -/
def Chronogram {E L : Type*} (p : L → Finset E) (d : ℝ) (l : E → ℝ) : Prop :=
  0 ≤ d ∧ (∀ e, 0 ≤ l e) ∧ ∀ v, pathLength (p v) l = d

/-- For fixed root-to-leaf paths `p`, the unit-depth parameter set consists of pairs `(c,l)`
with positive real cut rate `c` and a nonnegative ultrametric length assignment `l` of depth one.

Sources: Prillo et al., *ConvexML*, Eq. (15), doi:10.1093/sysbio/syaf054. -/
def unitParameters {E L : Type*} (p : L → Finset E) : Set (ℝ × (E → ℝ)) :=
  {z | 0 < z.1 ∧ Chronogram p 1 z.2}

/-- Given a finite indexed family `o` of observed transitions after reconstruction, a mutation
label law `q`, cut rate `c` and edge assignment `l`, multiply the transition probabilities at
exposures `c * ∑ e ∈ (o i).path, l e`. The empty product is one. For the probability
interpretation the rate and lengths must be nonnegative and the observations are the factors
in the reconstructed likelihood; the missingness-mask factor is not included.

Sources: Prillo et al., *ConvexML*, Eqs. (11)–(13), doi:10.1093/sysbio/syaf054. -/
noncomputable def likelihood {E I : Type*} [Fintype I] (q : PMF ℕ) (o : I → Observation E)
    (c : ℝ) (l : E → ℝ) : ℝ :=
  ∏ i, transition q (o i).initial (o i).final (c * pathLength (o i).path l)

/-- For finitely many reconstructed transitions `o` and two mutation label laws `q, r`, suppose
that each label reached by an observed fresh cut has positive probability under **both** laws.
Then changing from `r` to `q` multiplies the likelihood by one positive constant independent of
both cut rate and lengths, so it preserves their ordering. No support assumption is needed on
labels not reached by a fresh cut. The identity extends algebraically to real exposures.

Sources: Prillo et al., *ConvexML*, Eqs. (12)–(14), doi:10.1093/sysbio/syaf054. -/
theorem likelihood_proportional {E I : Type*} [Fintype I] (o : I → Observation E) (q r : PMF ℕ)
    (hs : ∀ i j, (o i).initial = none → (o i).final = some j →
      0 < (q j).toReal ∧ 0 < (r j).toReal) :
    ∃ k > (0 : ℝ), ∀ c l, likelihood q o c l = k * likelihood r o c l := by
  let w (i : I) := match (o i).initial, (o i).final with
    | none, some j => (q j).toReal / (r j).toReal
    | _, _ => 1
  have hi (i : I) : 0 < w i ∧ ∀ x, transition q (o i).initial (o i).final x =
      w i * transition r (o i).initial (o i).final x := by
    cases hu : (o i).initial with
    | some s => cases hv : (o i).final <;> simp [w, hu, hv, transition]
    | none =>
      cases hv : (o i).final with
      | none => simp [w, hu, hv, transition]
      | some j =>
        obtain ⟨hq, hr⟩ := hs i j hu hv
        simp only [w, hu, hv, transition]
        refine ⟨div_pos hq hr, fun x => ?_⟩
        calc
          _ = (1 - Real.exp (-x)) * ((q j).toReal / (r j).toReal * (r j).toReal) := by
            rw [div_mul_cancel₀ _ hr.ne']
          _ = _ := by ring
  refine ⟨∏ i, w i, prod_pos fun i _ => (hi i).1, fun c l => ?_⟩
  unfold likelihood
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (hi i).2 _

private theorem cutLogConcave :
    ConcaveOn ℝ (Ioi 0) (fun x : ℝ => Real.log (1 - Real.exp (-x))) := by
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  have hpos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
    rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
    linarith
  have hx' := hpos hx
  have hy' := hpos hy
  have hm := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) hx' hy' ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  have hExp := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at hExp hlog hm ⊢
  rw [show a * -x + b * -y = -(a * x + b * y) by ring] at hExp
  have hbound : a * (1 - Real.exp (-x)) + b * (1 - Real.exp (-y)) ≤
      1 - Real.exp (-(a * x + b * y)) := by nlinarith only [hExp, hab]
  exact hlog.trans (Real.log_le_log hm hbound)

private theorem transitionLogConcave (q : PMF ℕ) (u v : Option ℕ) :
    ConcaveOn ℝ {x | 0 ≤ x ∧ 0 < transition q u v x} (fun x => Real.log (transition q u v x)) := by
  cases u with
  | none =>
    cases v with
    | none =>
      have hs : {x : ℝ | 0 ≤ x ∧ 0 < transition q none none x} = Set.Ici 0 := by
        ext x
        simp [transition, Real.exp_pos]
      rw [hs]
      change ConcaveOn ℝ (Set.Ici 0) (fun x => Real.log (Real.exp (-x)))
      simp only [Real.log_exp]
      exact (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn (convex_Ici _)
    | some j =>
      by_cases hq : (q j).toReal = 0
      · simpa [transition, hq] using
          (concaveOn_const (0 : ℝ) (convex_empty : Convex ℝ (∅ : Set ℝ)))
      have hq' := lt_of_le_of_ne (ENNReal.toReal_nonneg : 0 ≤ (q j).toReal) (Ne.symm hq)
      have hs : {x : ℝ | 0 ≤ x ∧ 0 < transition q none (some j) x} = Set.Ioi 0 := by
        ext x
        change (0 ≤ x ∧ 0 < (1 - Real.exp (-x)) * (q j).toReal) ↔ 0 < x
        rw [mul_pos_iff_of_pos_right hq', sub_pos, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
        exact and_iff_right_of_imp le_of_lt
      rw [hs]
      refine (cutLogConcave.add_const (Real.log (q j).toReal)).congr fun x hx => ?_
      have h : 0 < 1 - Real.exp (-x) := by
        rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]; exact hx
      exact (Real.log_mul h.ne' hq).symm
  | some i =>
    cases v with
    | none =>
      simpa [transition] using (concaveOn_const (0 : ℝ) (convex_empty : Convex ℝ (∅ : Set ℝ)))
    | some j =>
      by_cases h : i = j
      · simpa [transition, h, Set.Ici] using
          (concaveOn_const (0 : ℝ) (convex_Ici (𝕜 := ℝ) (0 : ℝ)))
      · simpa [transition, h] using
          (concaveOn_const (0 : ℝ) (convex_empty : Convex ℝ (∅ : Set ℝ)))

private theorem Chronogram.smul {E L : Type*} {p : L → Finset E} {d a : ℝ} {l : E → ℝ}
    (h : Chronogram p d l) (ha : 0 ≤ a) : Chronogram p (a * d) (a • l) :=
  ⟨mul_nonneg ha h.1, fun e => mul_nonneg ha (h.2.1 e), fun v => by simp [h.2.2 v]⟩

private theorem Chronogram.add {E L : Type*} {p : L → Finset E} {d d' : ℝ} {x y : E → ℝ}
    (hx : Chronogram p d x) (hy : Chronogram p d' y) : Chronogram p (d + d') (x + y) :=
  ⟨add_nonneg hx.1 hy.1, fun e => add_nonneg (hx.2.1 e) (hy.2.1 e), fun v => by
    simp [hx.2.2 v, hy.2.2 v]⟩

private theorem transition_nonneg (q : PMF ℕ) (u v : Option ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ transition q u v x := by
  have h : 0 ≤ 1 - Real.exp (-x) := by
    rw [sub_nonneg, ← Real.exp_zero, Real.exp_le_exp]; linarith
  cases u <;> cases v <;> simp [transition, (Real.exp_pos _).le, mul_nonneg h ENNReal.toReal_nonneg]
  split <;> norm_num

/-- For any fixed leaf paths `p`, finitely many reconstructed observations `o`, mutation label
law `q` and nonnegative cut rate `c`, the log of their likelihood is concave, and its negative
convex, on nonnegative ultrametric edge assignments of any depth with positive likelihood.
Zero-length edges are allowed. A positive-probability fresh cut must have positive exposure;
impossible transitions have zero likelihood and do not acquire a finite value from `Real.log 0`.

Sources: Prillo et al., *ConvexML*, Eqs. (11)–(15), doi:10.1093/sysbio/syaf054. -/
theorem logLikelihood_concave {E L I : Type*} [Fintype I] (p : L → Finset E) (q : PMF ℕ)
    (o : I → Observation E) {c : ℝ} (hc : 0 ≤ c) :
    let S := {l : E → ℝ | (∃ d, Chronogram p d l) ∧ 0 < likelihood q o c l}
    ConcaveOn ℝ S (fun l => Real.log (likelihood q o c l)) ∧
      ConvexOn ℝ S (fun l => -Real.log (likelihood q o c l)) := by
  classical
  intro S
  let A (i : I) : (E → ℝ) →ₗ[ℝ] ℝ := c • pathLength (o i).path
  let f (i : I) := transition q (o i).initial (o i).final
  let D (i : I) := {x : ℝ | 0 ≤ x ∧ 0 < f i x}
  have hlog (i : I) : ConcaveOn ℝ (D i) (fun x => Real.log (f i x)) :=
    transitionLogConcave q _ _
  have hdom {l : E → ℝ} (hl : l ∈ S) (i : I) : A i l ∈ D i := by
    obtain ⟨⟨d, hd⟩, hp⟩ := hl
    have hn : 0 ≤ A i l := mul_nonneg hc (by
      rw [pathLength_apply]; exact sum_nonneg fun e _ => hd.2.1 e)
    refine ⟨hn, lt_of_le_of_ne (transition_nonneg q _ _ hn) fun heq => ?_⟩
    exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i) heq.symm)
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb _
    obtain ⟨d, hd⟩ := hx.1
    obtain ⟨d', hd'⟩ := hy.1
    refine ⟨⟨_, (hd.smul ha).add (hd'.smul hb)⟩, Finset.prod_pos fun i _ => ?_⟩
    have h := (hlog i).1 (hdom hx i) (hdom hy i) ha hb ‹a + b = 1›
    change 0 < f i (A i (a • x + b • y))
    simpa only [map_add, map_smul] using h.2
  have heq {l : E → ℝ} (hl : l ∈ S) : Real.log (likelihood q o c l) =
      ∑ i, Real.log (f i (A i l)) := Real.log_prod fun i _ => (hdom hl i).2.ne'
  have H : ConcaveOn ℝ S (fun l => Real.log (likelihood q o c l)) := by
    refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
    change a • Real.log (likelihood q o c x) + b • Real.log (likelihood q o c y) ≤
      Real.log (likelihood q o c (a • x + b • y))
    rw [heq hx, heq hy, heq (hS hx hy ha hb hab)]
    simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simpa only [map_add, map_smul, smul_eq_mul] using
      (hlog i).2 (hdom hx i) (hdom hy i) ha hb hab
  exact ⟨H, H.neg⟩

private theorem likelihood_scale {E I : Type*} [Fintype I] (q : PMF ℕ) (o : I → Observation E)
    (c a : ℝ) (l : E → ℝ) : likelihood q o c (a • l) = likelihood q o (c * a) l := by
  simp [likelihood, mul_assoc]

private theorem continuous_likelihood {E I : Type*} [Fintype I] (q : PMF ℕ)
    (o : I → Observation E) (c : ℝ) : Continuous (likelihood q o c) := by
  unfold likelihood
  apply continuous_finsetProd
  intro i _
  have hp : Continuous (fun l : E → ℝ => c * pathLength (o i).path l) := by
    simp only [pathLength_apply]; fun_prop
  cases (o i).initial <;> cases (o i).final <;> simp only [transition] <;> fun_prop

/-- For arbitrary leaf paths `p`, finitely many observed transitions `o`, law `q`, and a feasible
ultrametric assignment `l` of **positive** depth `d`, `l` maximizes the rate-one likelihood over
all nonnegative ultrametric assignments (zero depth included) if and only if `(d,l/d)` maximizes
the likelihood over positive rates and unit-depth assignments. The normalized pair is feasible.
No existence of a maximizer is asserted.

Sources: Prillo et al., *ConvexML*, Eqs. (14)–(15), doi:10.1093/sysbio/syaf054; positive-depth
qualification and converse at the boundary derived here. -/
theorem normalize_isMaxOn_iff {E L I : Type*} [Fintype I] (p : L → Finset E) (q : PMF ℕ)
    (o : I → Observation E) {l : E → ℝ} {d : ℝ} (hl : Chronogram p d l) (hd : 0 < d) :
    (d, d⁻¹ • l) ∈ unitParameters p ∧
      (IsMaxOn (likelihood q o 1) {y | ∃ t, Chronogram p t y} l ↔
        IsMaxOn (fun z : ℝ × (E → ℝ) => likelihood q o z.1 z.2) (unitParameters p)
          (d, d⁻¹ • l)) := by
  have hunit {t : ℝ} {y : E → ℝ} (hy : Chronogram p t y) (ht : 0 < t) :
      (t, t⁻¹ • y) ∈ unitParameters p :=
    ⟨ht, by simpa [ht.ne'] using hy.smul (inv_nonneg.mpr ht.le)⟩
  have heval {t : ℝ} (ht : 0 < t) (y : E → ℝ) :
      likelihood q o t (t⁻¹ • y) = likelihood q o 1 y := by
    rw [likelihood_scale, mul_inv_cancel₀ ht.ne']
  refine ⟨hunit hl hd, ⟨?_, ?_⟩⟩
  · intro hm
    refine isMaxOn_iff.2 fun z hz => ?_
    have h := isMaxOn_iff.1 hm (z.1 • z.2) ⟨_, hz.2.smul hz.1.le⟩
    simpa only [heval hd, likelihood_scale, one_mul] using h
  · intro hm
    have hbound {t : ℝ} {y : E → ℝ} (hy : Chronogram p t y) (ht : 0 < t) :
        likelihood q o 1 y ≤ likelihood q o 1 l := by
      have h := isMaxOn_iff.1 hm (t, t⁻¹ • y) (hunit hy ht)
      simpa only [heval ht, heval hd] using h
    refine isMaxOn_iff.2 fun y ⟨t, hy⟩ => ?_
    -- Approach a possibly zero-depth competitor by ultrametric assignments of positive depth.
    have hclosed : IsClosed {s : ℝ | likelihood q o 1 (y + s • l) ≤ likelihood q o 1 l} :=
      isClosed_le ((continuous_likelihood q o 1).comp (continuous_const.add
        (continuous_id.smul continuous_const))) continuous_const
    have hsub : Ioi (0 : ℝ) ⊆ {s : ℝ | likelihood q o 1 (y + s • l) ≤ likelihood q o 1 l} :=
      fun s hs => hbound (hy.add (hl.smul hs.le)) (add_pos_of_nonneg_of_pos hy.1 (mul_pos hs hd))
    have hz : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
    have h := closure_minimal hsub hclosed hz
    simpa only [Set.mem_ofPred_eq, zero_smul, add_zero] using h

/-- For arbitrary leaf paths `p`, finitely many observed transitions `o`, and law `q`, if `(c,l)`
is feasible at unit depth (in particular `c > 0`) and maximizes the likelihood there, then `c • l`
has depth `c` and maximizes the rate-one likelihood over **all** nonnegative ultrametric lengths.

Sources: Prillo et al., *ConvexML*, Eqs. (14)–(15), doi:10.1093/sysbio/syaf054. -/
theorem rateOne_of_unitMaximum {E L I : Type*} [Fintype I] (p : L → Finset E) (q : PMF ℕ)
    (o : I → Observation E) {c : ℝ} {l : E → ℝ} (hl : (c, l) ∈ unitParameters p)
    (hm : IsMaxOn (fun z : ℝ × (E → ℝ) => likelihood q o z.1 z.2) (unitParameters p) (c, l)) :
    Chronogram p c (c • l) ∧ IsMaxOn (likelihood q o 1) {y | ∃ t, Chronogram p t y} (c • l) := by
  have h : Chronogram p c (c • l) := by simpa using hl.2.smul hl.1.le
  refine ⟨h, (normalize_isMaxOn_iff p q o h hl.1).2.mpr ?_⟩
  simpa only [smul_smul, inv_mul_cancel₀ hl.1.ne', one_smul] using hm

/-- On a two-leaf star with one uncut character at the root and both leaves, for **every** label
law `q`, the zero edge assignment is the unique feasible rate-one maximizer. At unit depth the
only possible lengths are both one, and for each feasible `(c,l)` the positive rate `c/2` at the
same lengths strictly improves the likelihood. Hence there is no unit-depth maximizer.

Sources: Prillo et al., *ConvexML*, Eqs. (12), (14)–(15), doi:10.1093/sysbio/syaf054;
the counterexample to unconditional normalization is derived here. -/
theorem twoLeaf_allUncut (q : PMF ℕ) :
    let p := fun i : Bool => ({i} : Finset Bool)
    let o := fun i : Bool => (⟨p i, none, none⟩ : Observation Bool)
    let F := {l : Bool → ℝ | ∃ d, Chronogram p d l}
    let U := unitParameters p
    let f := fun z : ℝ × (Bool → ℝ) => likelihood q o z.1 z.2
    (∀ l, (l ∈ F ∧ IsMaxOn (likelihood q o 1) F l) ↔ l = 0) ∧
      (∀ z ∈ U, z.2 = 1 ∧ (z.1 / 2, z.2) ∈ U ∧ f z < f (z.1 / 2, z.2)) ∧
      ¬∃ z ∈ U, IsMaxOn f U z := by
  intro p o F U f
  have hlen {l : Bool → ℝ} {d : ℝ} (hl : Chronogram p d l) (v : Bool) : l v = d := by
    simpa [p, pathLength_apply] using hl.2.2 v
  have hev (c : ℝ) {l : Bool → ℝ} {d : ℝ} (hl : Chronogram p d l) :
      likelihood q o c l = Real.exp (-(c * d) - c * d) := by
    simp [likelihood, o, p, pathLength_apply, transition, hlen hl, Real.exp_add,
      sub_eq_add_neg, pow_two]
  have hz : Chronogram p 0 (0 : Bool → ℝ) := ⟨le_rfl, fun _ => le_rfl, by simp⟩
  have better (z : ℝ × (Bool → ℝ)) (h : z ∈ U) :
      z.2 = 1 ∧ (z.1 / 2, z.2) ∈ U ∧ f z < f (z.1 / 2, z.2) := by
    refine ⟨funext (hlen h.2), ⟨half_pos h.1, h.2⟩, ?_⟩
    change likelihood q o z.1 z.2 < likelihood q o (z.1 / 2) z.2
    rw [hev _ h.2, hev _ h.2, Real.exp_lt_exp]
    linarith [h.1]
  refine ⟨fun l => ⟨?_, ?_⟩, better, ?_⟩
  · rintro ⟨⟨d, hd⟩, hm⟩
    have h := isMaxOn_iff.1 hm 0 ⟨0, hz⟩
    rw [hev _ hz, hev _ hd, Real.exp_le_exp] at h
    have hzero : d = 0 := by linarith [hd.1]
    exact funext fun v => (hlen hd v).trans hzero
  · rintro rfl
    refine ⟨⟨0, hz⟩, isMaxOn_iff.2 fun l ⟨d, hd⟩ => ?_⟩
    rw [hev _ hd, hev _ hz, Real.exp_le_exp]
    linarith [hd.1]
  · rintro ⟨z, hu, hm⟩
    exact (better z hu).2.2.not_ge (isMaxOn_iff.1 hm _ (better z hu).2.1)

section Grouping

/-- At nonnegative exposure, a recorded fresh cut is supported exactly when the exposure is
positive and its label has nonzero mass under `q`. An uncut-to-uncut transition is always
supported; a mutated ancestor must retain its label. This predicate is defined for all exposures.

Sources: Prillo et al., *ConvexML*, Eq. (12), doi:10.1093/sysbio/syaf054. -/
def Supported (q : PMF ℕ) : Option ℕ → Option ℕ → ℝ → Prop
  | none, none, _ => True
  | none, some j, x => 0 < x ∧ q j ≠ 0
  | some _, none, _ => False
  | some j, some k, _ => j = k

private theorem transition_pos_iff (q : PMF ℕ) (u v : Option ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < transition q u v x ↔ Supported q u v x := by
  cases u with
  | none =>
    cases v with
    | none => simp [transition, Supported, Real.exp_pos]
    | some j =>
      have h : 0 ≤ 1 - Real.exp (-x) := by simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      rw [transition, Supported, mul_pos_iff]
      simp only [not_lt_of_ge h, false_and, or_false, sub_pos, Real.exp_lt_one_iff, neg_lt_zero,
        ENNReal.toReal_pos_iff, lt_top_iff_ne_top, pos_iff_ne_zero]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, q.apply_ne_top j⟩⟩
  | some j =>
    cases v with
    | none => simp [transition, Supported]
    | some k => by_cases h : j = k <;> simp [transition, Supported, h]

/-- For a finite family of reconstructed transitions `o`, mutation label law `q`, nonnegative
rate `c` and nonnegative edge lengths `l`, the likelihood is positive exactly when all recorded
transitions are supported, and is zero exactly when one is not. In particular a fresh cut on a
zero-length path or to a zero-mass label makes the entire likelihood zero. An empty family is
supported and has likelihood one.

Sources: Prillo et al., *ConvexML*, Eqs. (11)–(12), doi:10.1093/sysbio/syaf054. -/
theorem likelihood_support {E I : Type*} [Fintype I] (q : PMF ℕ) (o : I → Observation E)
    {c : ℝ} {l : E → ℝ} (hc : 0 ≤ c) (hl : ∀ e, 0 ≤ l e) :
    let ok := fun i => Supported q (o i).initial (o i).final (c * pathLength (o i).path l)
    (0 < likelihood q o c l ↔ ∀ i, ok i) ∧ (likelihood q o c l = 0 ↔ ∃ i, ¬ok i) := by
  classical
  intro ok
  have hx (i : I) : 0 ≤ c * pathLength (o i).path l := mul_nonneg hc (by
    rw [pathLength_apply]; exact sum_nonneg fun e _ => hl e)
  have hn : 0 ≤ likelihood q o c l := prod_nonneg fun i _ => transition_nonneg q _ _ (hx i)
  have hp : 0 < likelihood q o c l ↔ ∀ i, ok i := by
    constructor
    · intro h i
      apply (transition_pos_iff q _ _ (hx i)).mp
      refine lt_of_le_of_ne (transition_nonneg q _ _ (hx i)) fun hz => ?_
      exact h.ne' (prod_eq_zero (mem_univ i) hz.symm)
    · exact fun h => prod_pos fun i _ => (transition_pos_iff q _ _ (hx i)).mpr (h i)
  refine ⟨hp, ?_⟩
  rw [← not_forall, ← hp, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h hn⟩

/-- The rate-dependent grouped log score for finitely many reconstructed transitions `o` sums
`-uncuts(p) * x + cuts(p) * log (1 - exp (-x))` over distinct observed paths `p`, where
`x = c * pathLength p l`. Counts are the numbers of uncut-to-uncut and uncut-to-mutated
observations on `p`. The total real expression agrees with a log-likelihood up to label terms
on its positive-likelihood domain only; zero counts contribute zero even at zero exposure.

Sources: Prillo et al., *ConvexML*, Eqs. (13)–(14), doi:10.1093/sysbio/syaf054. -/
noncomputable def groupedScore {E I : Type*} [Fintype I] (o : I → Observation E)
    (c : ℝ) (l : E → ℝ) : ℝ := by
  classical
  let u := univ.filter fun i => (o i).initial = none ∧ (o i).final = none
  let k := univ.filter fun i => (o i).initial = none ∧ (o i).final ≠ none
  exact ∑ p ∈ univ.image (fun i => (o i).path),
    ((↑(u.filter fun i => (o i).path = p).card : ℝ) * (-(c * pathLength p l)) +
      (↑(k.filter fun i => (o i).path = p).card : ℝ) *
        Real.log (1 - Real.exp (-(c * pathLength p l))))

private theorem sum_by_path {E I : Type*} [Fintype I] [DecidableEq E] (g : I → Finset E)
    (s : Finset I) (f : Finset E → ℝ) :
    (∑ i ∈ s, f (g i)) = ∑ p ∈ univ.image g, (↑(s.filter fun i => g i = p).card : ℝ) * f p := by
  have h := sum_fiberwise_of_maps_to' (s := s) (t := univ.image g) (g := g)
    (fun i _ => mem_image_of_mem g (mem_univ i)) f
  simpa only [sum_const, nsmul_eq_mul] using h.symm

/-- For finite reconstructed observations `o` and a label law `q`, whenever their product
likelihood at `c,l` is positive, its log is the grouped path score plus the sum of `log (q j)`
for each observed fresh cut to `j`. The label sum does not depend on the rate or lengths.
For nonnegative rates and lengths `likelihood_support` characterizes exactly when the formula
is a finite log-likelihood. The identity itself needs only positivity of the product.

Sources: Prillo et al., *ConvexML*, Eqs. (12)–(14), doi:10.1093/sysbio/syaf054. -/
theorem logLikelihood_eq_groupedScore {E I : Type*} [Fintype I] (q : PMF ℕ)
    (o : I → Observation E) {c : ℝ} {l : E → ℝ} (hp : 0 < likelihood q o c l) :
    Real.log (likelihood q o c l) = groupedScore o c l + ∑ i,
      match (o i).initial, (o i).final with
      | none, some j => Real.log (q j).toReal
      | _, _ => 0 := by
  classical
  let g (i : I) := (o i).path
  let x (p : Finset E) := c * pathLength p l
  let u (i : I) := (o i).initial = none ∧ (o i).final = none
  let k (i : I) := (o i).initial = none ∧ (o i).final ≠ none
  let label (i : I) := match (o i).initial, (o i).final with
    | none, some j => Real.log (q j).toReal
    | _, _ => 0
  have hn (i : I) : transition q (o i).initial (o i).final (x (g i)) ≠ 0 :=
    fun h => hp.ne' (prod_eq_zero (mem_univ i) h)
  have hterm (i : I) : Real.log (transition q (o i).initial (o i).final (x (g i))) =
      (if u i then -x (g i) else 0) +
        (if k i then Real.log (1 - Real.exp (-x (g i))) else 0) + label i := by
    have hi := hn i
    have splitState (s : Option ℕ) : s = none ∨ ∃ j, s = some j := by cases s <;> simp
    rcases splitState (o i).initial with ha | ⟨j, ha⟩ <;>
      rcases splitState (o i).final with hb | ⟨t, hb⟩
    · simp [transition, u, k, label, ha, hb]
    · simp only [ha, hb, transition, mul_ne_zero_iff] at hi
      simp [transition, u, k, label, ha, hb, Real.log_mul hi.1 hi.2]
    · simp [ha, hb, transition] at hi
    · by_cases h : j = t
      · simp [transition, u, k, label, ha, hb, h]
      · simp [transition, ha, hb, h] at hi
  change Real.log (∏ i, transition q (o i).initial (o i).final (x (g i))) = _ + ∑ i, label i
  rw [Real.log_prod (fun i _ => hn i), sum_congr rfl (fun i _ => hterm i), sum_add_distrib,
    sum_add_distrib, ← sum_filter, ← sum_filter, sum_by_path g (univ.filter u) (fun p => -x p),
    sum_by_path g (univ.filter k) (fun p => Real.log (1 - Real.exp (-x p))), ← sum_add_distrib]
  rfl

end Grouping

section Regularization

/-- For a mutation label law `q`, real exposure `x` and weight `w`, the weighted sum of the log
probabilities of one uncut and one cut of unspecified label is `w * (-x + log (1 - exp (-x)))`.
In particular the linear term is negative. The real identity extends to every real `x,w`;
it represents finite pseudocount log probabilities for `x > 0` and `w ≥ 0`. At `w = 0` the
penalty is zero, including at zero exposure.

Sources: Prillo et al., *ConvexML*, Eq. (12) and the pseudocount description preceding Eq. (16),
doi:10.1093/sysbio/syaf054. The displayed expression following Eq. (16) prints the opposite
sign on the uncut term; the sign here follows from the transition probability. -/
theorem pseudocount_from_transitions (q : PMF ℕ) (w x : ℝ) :
    w * (Real.log (transition q none none x) +
      Real.log (∑' j : ℕ, transition q none (some j) x)) =
        w * (-x + Real.log (1 - Real.exp (-x))) := by
  have hq : (∑' j, (q j).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (q.apply_ne_top), q.tsum_coe, ENNReal.toReal_one]
  simp only [transition, Real.log_exp, tsum_mul_left, hq, mul_one]

/-- For a finite edge set and finite family `o` of reconstructed observations, law `q`, rate `c`,
real edge assignment `l` and real pseudocount weight `w`, add to the observed transition log
likelihood the sum of `w * (-x + log (1 - exp (-x)))` on individual edges, `x = c * l e`.
For `w ≥ 0` this is the finite penalized log-likelihood when the data likelihood is positive
and, if `w > 0`, all edge exposures are positive. No positivity of individual exposures is
required for zero pseudocount weight.

Sources: Prillo et al., *ConvexML*, Eqs. (12), (14), (16), doi:10.1093/sysbio/syaf054;
the uncut sign is derived in `pseudocount_from_transitions`. -/
noncomputable def penalizedScore {E I : Type*} [Fintype E] [Fintype I] (q : PMF ℕ)
    (o : I → Observation E) (c w : ℝ) (l : E → ℝ) : ℝ :=
  Real.log (likelihood q o c l) + ∑ e, w * (-(c * l e) + Real.log (1 - Real.exp (-(c * l e))))

/-- For finite edge and observation types, fixed leaf paths `p`, observations `o`, a mutation
label law `q`, nonnegative cut rate `c`, minimum edge length `ε ≥ 0` and real weight `w ≥ 0`,
the penalized score is concave on nonnegative ultrametric assignments of any depth with positive
data likelihood and all lengths at least `ε`. Its finite domain additionally requires positive
exposure on every edge when `w > 0`, but not when `w = 0`. The minimum here is in the units of
the given lengths at fixed rate; no assertion of existence, uniqueness or strong concavity is made.

Sources: Prillo et al., *ConvexML*, Eqs. (12), (14)–(16), doi:10.1093/sysbio/syaf054. -/
theorem penalizedScore_concave {E L I : Type*} [Fintype E] [Fintype I] (p : L → Finset E)
    (q : PMF ℕ) (o : I → Observation E) (ε : NNReal) {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    ConcaveOn ℝ {l : E → ℝ | ((∃ d, Chronogram p d l) ∧ 0 < likelihood q o c l) ∧
      (∀ e, (ε : ℝ) ≤ l e) ∧ (0 < w → ∀ e, 0 < c * l e)} (penalizedScore q o c w) := by
  let D := {l : E → ℝ | (∃ d, Chronogram p d l) ∧ 0 < likelihood q o c l}
  let S := {l : E → ℝ | l ∈ D ∧ (∀ e, (ε : ℝ) ≤ l e) ∧ (0 < w → ∀ e, 0 < c * l e)}
  have H : ConcaveOn ℝ D (fun l => Real.log (likelihood q o c l)) :=
    (logLikelihood_concave p q o hc).1
  let A (e : E) : (E → ℝ) →ₗ[ℝ] ℝ := c • LinearMap.proj e
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨H.1 hx.1 hy.1 ha hb hab, fun e => ?_, fun hw' e => ?_⟩
    · exact (convex_Ici (𝕜 := ℝ) (ε : ℝ)) (hx.2.1 e) (hy.2.1 e) ha hb hab
    · change 0 < A e (a • x + b • y)
      rw [map_add, map_smul, map_smul]
      exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (hx.2.2 hw' e) (hy.2.2 hw' e) ha hb hab
  let P (e : E) (l : E → ℝ) := w * (-(A e l) + Real.log (1 - Real.exp (-(A e l))))
  have hP (e : E) : ConcaveOn ℝ S (P e) := by
    rcases hw.eq_or_lt with hz | hw'
    · simpa [P, ← hz] using (concaveOn_const (0 : ℝ) hS)
    · have hcut := (cutLogConcave.comp_linearMap (A e)).subset
          (fun l (hl : l ∈ S) => hl.2.2 hw' e) hS
      exact (((-(A e)).concaveOn hS).add hcut).smul hw
  have hsum : ConcaveOn ℝ S (fun l => ∑ e, P e l) := by
    refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
    change a * (∑ e, P e x) + b * (∑ e, P e y) ≤ ∑ e, P e (a • x + b • y)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun e _ => (hP e).2 hx hy ha hb hab
  exact (H.subset (fun _ (h : _ ∈ S) => h.1) hS).add hsum

end Regularization

section Missingness

open scoped ENNReal
open MeasureTheory ProbabilityTheory

/-- Mask a complete node–character history `z` by the finite set `m` of recorded coordinates.
Return `none` outside `m`, and `some (z j)` on it. Thus missing and observed uncut (`some none`)
are different. A coordinate may index both a tree node and a character.

Sources: Prillo et al., *ConvexML*, Definition 1 and Proposition 1, doi:10.1093/sysbio/syaf054. -/
def maskedHistory {J : Type*} [DecidableEq J] (z : J → Option ℕ) (m : Finset J) :
    J → Option (Option ℕ) := fun j => if j ∈ m then some (z j) else none

/-- For a discrete complete-history space `Y` with coordinate readings `z`, a realized history
`y₀`, and an ordered enumeration `j` of `n` observed node–character coordinates, the prefix
event of length `k` consists of the histories agreeing with `y₀` at all `j i` for `i < k`.
The zero prefix imposes no constraints and the full prefix is the observed-data fiber.

Sources: Prillo et al., *ConvexML*, Eqs. (8)–(11) and supplement Theorem A.4,
doi:10.1093/sysbio/syaf054; the prefix representation is used here for the chain rule. -/
def prefixEvent {Y J : Type*} {n : ℕ} (z : Y → J → Option ℕ) (y₀ : Y) (j : Fin n → J)
    (k : ℕ) : Set Y := {y | ∀ i : Fin n, i.val < k → z y (j i) = z y₀ (j i)}

private theorem prefix_product {M : Type*} [CommMonoid M] (a : ℕ → M) (ha : a 0 = 1) :
    ∀ (n : ℕ) (f : Fin n → M), (∀ i : Fin n, a (i.val + 1) = a i.val * f i) →
      a n = ∏ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f _
    simpa using ha
  | succ n ih =>
    intro f hs
    rw [Fin.prod_univ_castSucc, ← ih (fun i => f i.castSucc) (fun i => hs i.castSucc)]
    exact hs (Fin.last n)

/-- For a discrete complete-history model `F` normalized under counting measure, let `z` read
its states, `y₀` be the realized history, and `j` enumerate the recorded coordinates of its
mask `m`. The mask law `g ψ` is independent of the complete history and its parameter `ψ` is
unrestricted by the model parameters `(c,l)`. Let `o` record the nearest-observed-ancestor
transitions in topological order, with final states equal to the readings of `y₀`. Assume the
local reconstructed-tree Markov law: for each observed prefix and **every possible next state**
`s`, the joint prefix-and-next-state mass is the prefix mass times the transition from that
observation's initial state. This is the conditional independence supplied by the conservative
reconstruction in Supplementary Theorem A.4, not a consequence of mask independence alone.
At nonnegative rate `c` and nonnegative lengths `l`, the sum of complete-history and mask masses
over the realized observed-data fiber equals the mask probability times the transition product.
Both sides may be zero. The result does not assume the whole-fiber product identity.

Sources: Prillo et al., *ConvexML*, Proposition 1, Eqs. (6)–(12), Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054; Seaman et al., *What Is Meant by Missing at Random?*, Theorem 1(i). -/
theorem maskedLikelihood_eq {Y J E Ψ : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [DecidableEq J] {n : ℕ} (F : NormalizedDensityFamily Y (ℝ × (E → ℝ)) Measure.count)
    (z : Y → J → Option ℕ) (y₀ : Y) (j : Fin n → J) (g : Ψ → PMF (Finset J)) (ψ : Ψ)
    (q : PMF ℕ) (o : Fin n → Observation E) {c : ℝ} {l : E → ℝ} (hc : 0 ≤ c)
    (hl : ∀ e, 0 ≤ l e) (hend : ∀ i, z y₀ (j i) = (o i).final) :
    let θ := (c, l)
    let m : Finset J := Finset.univ.image j
    let mass := fun A : Set Y => ∑' y, A.indicator (F.dens θ) y
    (∀ (i : Fin n) (s : Option ℕ),
      mass (prefixEvent z y₀ j i.val ∩ {y | z y (j i) = s}) = mass (prefixEvent z y₀ j i.val) *
        ENNReal.ofReal (transition q (o i).initial s (c * pathLength (o i).path l))) →
      (∑' y, {y | maskedHistory (z y) m = maskedHistory (z y₀) m}.indicator
        (fun y => F.dens θ y * g ψ m) y) = g ψ m * ENNReal.ofReal (likelihood q o c l) := by
  classical
  let _ : Nonempty Ψ := ⟨ψ⟩
  intro θ m mass hs
  let P := prefixEvent z y₀ j
  let view (y : Y) := maskedHistory (z y)
  have hfiber : {y | view y m = view y₀ m} = P n := by
    ext y
    constructor
    · intro h i _
      have hmem : j i ∈ m := mem_image_of_mem _ (mem_univ i)
      simpa [view, maskedHistory, hmem] using congrFun h (j i)
    · intro h
      funext x
      by_cases hx : x ∈ m
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        simp [view, maskedHistory, hx, h i i.isLt]
      · simp [view, maskedHistory, hx]
  have h0 : mass (P 0) = 1 := by
    have hp : P 0 = Set.univ := by ext; simp [P, prefixEvent]
    simpa [mass, hp, ← lintegral_count] using F.normalized θ
  have hrec (i : Fin n) : P (i.val + 1) = P i.val ∩ {y | z y (j i) = (o i).final} := by
    ext y
    constructor
    · intro h
      exact ⟨fun k hk => h k (by omega), (h i (by omega)).trans (hend i)⟩
    · rintro ⟨h, he⟩ k hk
      rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hk' | hk'
      · exact h k hk'
      · rw [show k = i from Fin.ext hk']
        exact he.trans (hend i).symm
  have hprod := prefix_product (fun k => mass (P k)) h0 n
    (fun i => ENNReal.ofReal (transition q (o i).initial (o i).final (c * pathLength (o i).path l)))
    (fun i => (congrArg mass (hrec i)).trans (hs i (o i).final))
  have hn (i : Fin n) : 0 ≤ transition q (o i).initial (o i).final (c * pathLength (o i).path l) :=
    transition_nonneg q _ _ (mul_nonneg hc (by
      rw [pathLength_apply]; exact sum_nonneg fun e _ => hl e))
  have hfac := MathlibExt.Probability.Causality.MissingData.likelihood_factorization F
    (fun a _ => g a) view y₀ m Set.univ (fun _ _ _ _ _ _ => rfl) (by simp) θ ψ
  have hmask : (∑' y, {y | view y m = view y₀ m}.indicator (fun y => F.dens θ y * g ψ m) y) =
      g ψ m * mass (P n) := by simpa [mass, hfiber] using hfac
  rw [hmask, hprod, likelihood, ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]

end Missingness

/-- For finite edges and observations, fixed leaf paths `p`, observations `o`, label law `q`,
nonnegative rate `c`, real weight `w ≥ 0`, and minimum relative length `ε ≥ 0`, the penalized
score is concave over ultrametric assignments of some depth `d` with `l e ≥ ε * d` for every
edge. Its finite domain requires positive data likelihood, and positive exposure on every edge
if `w > 0`. The depth varies with the candidate; this is not a constant lower bound.

Sources: Prillo et al., *ConvexML*, paragraph following Eq. (16), doi:10.1093/sysbio/syaf054. -/
theorem penalizedScore_concave_relative {E L I : Type*} [Fintype E] [Fintype I]
    (p : L → Finset E) (q : PMF ℕ) (o : I → Observation E) (ε : NNReal) {c w : ℝ}
    (hc : 0 ≤ c) (hw : 0 ≤ w) :
    ConcaveOn ℝ {l : E → ℝ | (∃ d, Chronogram p d l ∧ ∀ e, (ε : ℝ) * d ≤ l e) ∧
      0 < likelihood q o c l ∧ (0 < w → ∀ e, 0 < c * l e)} (penalizedScore q o c w) := by
  have H := penalizedScore_concave p q o 0 hc hw
  let S := {l : E → ℝ | (∃ d, Chronogram p d l ∧ ∀ e, (ε : ℝ) * d ≤ l e) ∧
    0 < likelihood q o c l ∧ (0 < w → ∀ e, 0 < c * l e)}
  have sub (l : E → ℝ) (h : l ∈ S) :=
    let ⟨d, hd, _⟩ := h.1
    And.intro (And.intro (Exists.intro d hd) h.2.1) (And.intro hd.2.1 h.2.2)
  refine H.subset (fun _ h => sub _ h) ?_
  intro x hx y hy a b ha hb hab
  obtain ⟨dx, hdx, hex⟩ := hx.1
  obtain ⟨dy, hdy, hey⟩ := hy.1
  have hz := H.1 (sub _ hx) (sub _ hy) ha hb hab
  refine ⟨⟨_, (hdx.smul ha).add (hdy.smul hb), fun e => ?_⟩, hz.1.2, hz.2.2⟩
  change (ε : ℝ) * (a * dx + b * dy) ≤ a * x e + b * y e
  calc
    _ = a * ((ε : ℝ) * dx) + b * ((ε : ℝ) * dy) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hex e) ha)
      (mul_le_mul_of_nonneg_left (hey e) hb)

/-- Given a chronogram `l` of positive depth `d`, finite edge and observation types, label law
`q`, reconstructed observations `o`, relative minimum `ε ≥ 0`, and weight `w`, normalization
`(1,l) ↦ (d,l/d)` produces a positive-rate unit-depth pair, preserves the penalized score, and
carries `l e ≥ ε*d` exactly to `(l/d) e ≥ ε`. It also preserves the finite-domain conditions:
positive data likelihood and positive edge exposures if `w > 0`. The algebraic score identity
holds for every real `w`; the statistical interpretation uses `w ≥ 0`.

Sources: Prillo et al., *ConvexML*, Eqs. (15)–(16) and the following paragraph,
doi:10.1093/sysbio/syaf054. -/
theorem normalize_penalizedScore {E L I : Type*} [Fintype E] [Fintype I] (p : L → Finset E)
    (q : PMF ℕ) (o : I → Observation E) (ε : NNReal) (w : ℝ) {l : E → ℝ} {d : ℝ}
    (hl : Chronogram p d l) (hd : 0 < d) :
    let u := d⁻¹ • l
    (d, u) ∈ unitParameters p ∧ penalizedScore q o d w u = penalizedScore q o 1 w l ∧
      ((∀ e, (ε : ℝ) * d ≤ l e) ↔ ∀ e, (ε : ℝ) ≤ u e) ∧
      ((0 < likelihood q o 1 l ∧ (0 < w → ∀ e, 0 < l e)) ↔
        (0 < likelihood q o d u ∧ (0 < w → ∀ e, 0 < d * u e))) := by
  intro u
  have he (e : E) : d * u e = l e := by
    change d * (d⁻¹ * l e) = l e
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have hL : likelihood q o d u = likelihood q o 1 l := by
    rw [likelihood_scale, mul_inv_cancel₀ hd.ne']
  refine ⟨(normalize_isMaxOn_iff p q o hl hd).1, ?_, ?_, ?_⟩
  · simp only [penalizedScore, hL, he, one_mul]
  · apply forall_congr'
    intro e
    rw [← le_div_iff₀ hd, div_eq_inv_mul]
    rfl
  · simp only [hL, he]

section Pruning
open scoped ENNReal

private noncomputable def stay (t : NNReal) := ENNReal.ofReal (Real.exp (-(t : ℝ)))
private noncomputable def cut (t : NNReal) := ENNReal.ofReal (1 - Real.exp (-(t : ℝ)))

private theorem cut_nonneg (t : NNReal) : 0 ≤ 1 - Real.exp (-(t : ℝ)) := by
  rw [sub_nonneg, Real.exp_le_one_iff]; exact neg_nonpos.mpr t.2

private theorem stay_add_cut (t : NNReal) : stay t + cut t = 1 := by
  rw [stay, cut, ← ENNReal.ofReal_add (Real.exp_pos _).le (cut_nonneg t)]
  simp

private theorem stay_add (x y : NNReal) : stay (x + y) = stay x * stay y := by
  simp [stay, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

private theorem cut_add (x y : NNReal) : cut (x + y) = stay x * cut y + cut x := by
  unfold cut stay
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
    (mul_nonneg (Real.exp_pos _).le (cut_nonneg y)) (cut_nonneg x)]
  congr 1
  simp only [NNReal.coe_add, neg_add, Real.exp_add]
  ring

/-- Propagate a nonnegative extended-real subtree likelihood `f` backward through one edge
of nonnegative exposure `t` with mutation label law `q`. From an uncut parent, sum the uncut
outcome and all possible cut outcomes: `exp(-t) f(none) + (1-exp(-t)) ∑ⱼ qⱼ f(some j)`.
From an already cut parent the state is retained and the result is `f` at that state.

Sources: Prillo et al., *ConvexML*, Eq. (12) and Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054. -/
noncomputable def propagate (q : PMF ℕ) (t : NNReal) (f : Option ℕ → ℝ≥0∞) : Option ℕ → ℝ≥0∞
  | none => ENNReal.ofReal (Real.exp (-(t : ℝ))) * f none +
      ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) * ∑' j, q j * f (some j)
  | some j => f (some j)

private theorem propagate_none (q : PMF ℕ) (t : NNReal) (f : Option ℕ → ℝ≥0∞) :
    propagate q t f none = stay t * f none + cut t * ∑' j, q j * f (some j) := rfl

private theorem propagate_one (q : PMF ℕ) (t : NNReal) (a : Option ℕ) :
    propagate q t (fun _ => 1) a = 1 := by
  cases a with
  | some => rfl
  | none => simp [propagate_none, q.tsum_coe, stay_add_cut]

private theorem propagate_zero (q : PMF ℕ) (f : Option ℕ → ℝ≥0∞) (a : Option ℕ) :
    propagate q 0 f a = f a := by cases a <;> simp [propagate]

private theorem propagate_mul_const (q : PMF ℕ) (t : NNReal) (f : Option ℕ → ℝ≥0∞)
    (k : ℝ≥0∞) (a : Option ℕ) : propagate q t (fun s => f s * k) a = propagate q t f a * k := by
  cases a with
  | some => rfl
  | none =>
    simp only [propagate, add_mul, mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_right]
    simp only [mul_assoc]

private theorem propagate_point (q : PMF ℕ) (t : NNReal) (a b : Option ℕ) :
    propagate q t (fun s => if s = b then 1 else 0) a = ENNReal.ofReal (transition q a b t) := by
  cases a with
  | none =>
    cases b with
    | none => simp [propagate, transition]
    | some j =>
      simp [propagate, transition, mul_ite, ENNReal.ofReal_mul (cut_nonneg t),
        ENNReal.ofReal_toReal (q.apply_ne_top j)]
  | some i =>
    cases b with
    | none => simp [propagate, transition]
    | some j => by_cases h : i = j <;> simp [propagate, transition, h]

/-- For a label law `q`, nonnegative exposures `x,y`, any subtree likelihood `f` valued in
`ℝ≥0∞`, and any parent state `a`, summing through two edges in succession equals summing through
one edge of exposure `x+y`. This includes the countably many mutation labels and zero exposure.

Sources: Prillo et al., *ConvexML*, Eq. (2) and the edge contraction in Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054. -/
theorem propagate_comp (q : PMF ℕ) (x y : NNReal) (f : Option ℕ → ℝ≥0∞) (a : Option ℕ) :
    propagate q x (propagate q y f) a = propagate q (x + y) f a := by
  cases a with
  | some => rfl
  | none =>
    simp only [propagate_none, stay_add, cut_add]
    change _ * (_ * _ + _ * _) + _ * (∑' j, q j * f (some j)) = _
    ring

/-- A finite descendant forest for one character. `empty` has no child edges, `fork` joins
conditionally independent sibling forests at the same parent, and `edge t m T` leads to a node
of exposure `t ≥ 0` and recorded state `m`, with descendants `T`. `m = none` means unobserved;
`m = some none` records an uncut state. Inputs are arbitrary, not necessarily prunable.

Sources: Prillo et al., *ConvexML*, Eqs. (2), (11) and Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054. -/
inductive RecordingForest where
  /-- No descendants.
Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
  | empty
  /-- Two independent sibling forests conditionally on the parent's state.
Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
  | fork (left right : RecordingForest)
  /-- An edge with nonnegative exposure, a possibly missing recording, and a descendant forest.
Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
  | edge (t : NNReal) (recording : Option (Option ℕ)) (descendants : RecordingForest)

/-- The conditional probability of the recorded states of `T` given the parent state `a` under
mutation label law `q`. Multiply sibling likelihoods, sum over all states at a missing node, and
at a recorded node use its transition probability times its descendants' likelihood.

Sources: Prillo et al., *ConvexML*, Eqs. (11)–(12), Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054. -/
noncomputable def RecordingForest.marginal (q : PMF ℕ) : RecordingForest → Option ℕ → ℝ≥0∞
  | .empty, _ => 1
  | .fork l r, a => l.marginal q a * r.marginal q a
  | .edge t none T, a => propagate q t (T.marginal q) a
  | .edge t (some b) T, a => ENNReal.ofReal (transition q a b t) * T.marginal q b

/-- A forest is completely missing when every edge leads to an unrecorded node; at a fork both
sides must be completely missing, and the empty forest qualifies.

Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
def RecordingForest.Blank : RecordingForest → Prop
  | .empty => True
  | .fork l r => l.Blank ∧ r.Blank
  | .edge _ m T => m = none ∧ T.Blank

private theorem marginal_blank (q : PMF ℕ) (T : RecordingForest) (h : T.Blank) :
    T.marginal q = fun _ => 1 := by
  induction T with
  | empty => rfl
  | fork l r il ir => funext a; simp [RecordingForest.marginal, il h.1, ir h.2]
  | edge t m T ih =>
    obtain ⟨rfl, hT⟩ := h
    funext a
    simp [RecordingForest.marginal, ih hT, propagate_one]

/-- A rooted tree with one distinguished next coordinate, decomposed along the path to it.
`target` stores the incoming edge and all descendants of that coordinate. `step` stores an
intermediate edge, its endpoint recording, the entire forest of off-path siblings below that
endpoint, and the remaining path. This decomposition does not restrict the number of siblings.

Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054;
the pointed representation is used here to compare successive observed prefixes. -/
inductive ObservationSpine where
  /-- Incoming edge of the next observed coordinate and its descendants.
Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
  | target (t : NNReal) (below : RecordingForest)
  /-- An intermediate edge, the recording there, its off-path forest, and the continuation.
Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
  | step (t : NNReal) (m : Option (Option ℕ)) (side : RecordingForest) (rest : ObservationSpine)

/-- Restore the full uncontracted forest on a distinguished path, recording `m` at its target
and keeping every original edge, side forest, and intermediate recording.

Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
def ObservationSpine.fill (m : Option (Option ℕ)) : ObservationSpine → RecordingForest
  | .target t T => .edge t m T
  | .step t b T r => .edge t b (.fork T (r.fill m))

/-- The single-observed-child condition for a topological prefix with a distinguished next
node: its descendants are entirely missing, and at every missing intermediate node on its path
all off-path sibling subtrees are entirely missing. Recorded intermediate nodes may have any
side observations; no constraint is imposed on branches unrelated to this conditional step.

Sources: Prillo et al., *ConvexML*, Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
def ObservationSpine.Prunable : ObservationSpine → Prop
  | .target _ T => T.Blank
  | .step _ m T r => (m = none → T.Blank) ∧ r.Prunable

/-- Given a previously observed state `a` and accumulated nonnegative exposure `d`, read off the
nearest recorded ancestor of the target and sum exposures from it to the target. A recorded
intermediate node resets the state and distance; a missing intermediate node adds its exposure.

Sources: Prillo et al., *ConvexML*, nearest observed ancestor in Eqs. (11)–(12) and
Supplementary Theorem A.4, doi:10.1093/sysbio/syaf054. -/
def ObservationSpine.nearest : ObservationSpine → Option ℕ → NNReal → Option ℕ × NNReal
  | .target t _, a, d => (a, d + t)
  | .step t none _ r, a, d => r.nearest a (d + t)
  | .step _ (some b) _ r, _, _ => r.nearest b 0

private theorem propagate_spine (q : PMF ℕ) (r : ObservationSpine) (hr : r.Prunable)
    (b : Option ℕ) : ∀ (a : Option ℕ) (d : NNReal),
    propagate q d ((r.fill (some b)).marginal q) a = propagate q d ((r.fill none).marginal q) a *
      ENNReal.ofReal (transition q (r.nearest a d).1 b (r.nearest a d).2) := by
  induction r with
  | target t T =>
    intro a d
    have h := marginal_blank q T hr
    simp only [ObservationSpine.fill, RecordingForest.marginal, h, propagate_one, mul_one,
      ObservationSpine.nearest, one_mul]
    simp_rw [← propagate_point q t _ b]
    rw [propagate_comp, propagate_point]
  | step t m T r ih =>
    intro a d
    cases m with
    | none =>
      have hT := marginal_blank q T (hr.1 rfl)
      simpa only [ObservationSpine.fill, RecordingForest.marginal, hT, one_mul,
        ObservationSpine.nearest, propagate_comp] using ih hr.2 a (d + t)
    | some v =>
      have h := ih hr.2 v 0
      simp only [propagate_zero] at h
      simp only [ObservationSpine.fill, RecordingForest.marginal, ObservationSpine.nearest, h,
        ← mul_assoc]
      exact propagate_mul_const q d _ _ a

/-- Given a forest of root siblings, a path to the next coordinate satisfying the
single-observed-child condition, label law `q`, fixed root state `a`, and any candidate state
`b`, the uncontracted marginal with `b` observed equals the previous marginal times the
irreversible transition from the nearest recorded ancestor over the sum of intervening edge
exposures. Neither a nonzero prefix mass nor an assumed conditional-product formula is needed.

Sources: Prillo et al., *ConvexML*, Eq. (11) and Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054. -/
theorem pruned_prefix_law (q : PMF ℕ) (side : RecordingForest) (r : ObservationSpine)
    (hr : r.Prunable) (a b : Option ℕ) :
    (RecordingForest.fork side (r.fill (some b))).marginal q a =
      (RecordingForest.fork side (r.fill none)).marginal q a *
        ENNReal.ofReal (transition q (r.nearest a 0).1 b (r.nearest a 0).2) := by
  have h := propagate_spine q r hr b a 0
  simp only [propagate_zero] at h
  simp only [RecordingForest.marginal, h, mul_assoc]

end Pruning

open scoped ENNReal in
/-- For a discrete normalized complete-history law `F` under counting measure, independent
mask law `g ψ`, realized history `y₀`, observed coordinates `j` and transitions `o`, suppose
that, for each next coordinate, `side i` and `r i` describe the original Markov forest for
that topological prefix: for either a free or a specified target state, the event mass is
its **uncontracted** tree marginal given an uncut root. Assume the single-observed-child
condition on each distinguished path and agreement of the realized endpoint, nearest ancestor,
and accumulated exposure with `o`. For nonnegative `c,l`, the masked likelihood is the mask
probability times the transition product. The conditional transition premise in
`maskedLikelihood_eq` is derived, not assumed. This does not implement ancestral reconstruction.

Sources: Prillo et al., *ConvexML*, Proposition 1, Eqs. (11)–(12), Supplementary Theorem A.4,
doi:10.1093/sysbio/syaf054. -/
theorem maskedLikelihood_of_prunable {Y J E Ψ : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [DecidableEq J] {n : ℕ}
    (F : ProbabilityTheory.NormalizedDensityFamily Y (ℝ × (E → ℝ)) MeasureTheory.Measure.count)
    (z : Y → J → Option ℕ) (y₀ : Y) (j : Fin n → J) (g : Ψ → PMF (Finset J)) (ψ : Ψ)
    (q : PMF ℕ) (o : Fin n → Observation E) (side : Fin n → RecordingForest)
    (r : Fin n → ObservationSpine) {c : ℝ} {l : E → ℝ} (hc : 0 ≤ c) (hl : ∀ e, 0 ≤ l e)
    (hend : ∀ i, z y₀ (j i) = (o i).final) (hr : ∀ i, (r i).Prunable)
    (ha : ∀ i, ((r i).nearest none 0).1 = (o i).initial)
    (ht : ∀ i, (((r i).nearest none 0).2 : ℝ) = c * pathLength (o i).path l) :
    let θ := (c, l)
    let m := Finset.univ.image j
    let mass := fun A : Set Y => ∑' y, A.indicator (F.dens θ) y
    (∀ i : Fin n, ∀ b : Option (Option ℕ),
      mass (prefixEvent z y₀ j i.val ∩ {y | ∀ s, b = some s → z y (j i) = s}) =
        (RecordingForest.fork (side i) ((r i).fill b)).marginal q none) →
      (∑' y, {y | maskedHistory (z y) m = maskedHistory (z y₀) m}.indicator
        (fun y => F.dens θ y * g ψ m) y) = g ψ m * ENNReal.ofReal (likelihood q o c l) := by
  intro θ m mass htree
  apply maskedLikelihood_eq F z y₀ j g ψ q o hc hl hend
  intro i s
  have hbefore := htree i none
  have hafter := htree i (some s)
  simp only [reduceCtorEq, false_implies, implies_true, Set.ofPred_true, inter_univ] at hbefore
  simp only [Option.some.injEq, forall_eq'] at hafter
  change mass _ = mass _ * ENNReal.ofReal _
  rw [hafter, hbefore, pruned_prefix_law q (side i) (r i) (hr i), ha i, ht i]

end Domains.Biology.Phylogenetics.ConvexML
