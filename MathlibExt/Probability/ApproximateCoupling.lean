/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TotalVariationCoupling

@[expose] public section

/-! # Approximate couplings of discrete distributions

Probability mass functions `p` and `q` on a type `α` are *coupled within* `ε : ℝ≥0∞` when some
coupling of them assigns probability at most `ε` to the event that the two coordinates differ. A
coupling is a law `r` on `α × α` with `IsCoupling p q r`: its coordinate marginals, computed with
`PMF.map`, are `p` and `q`. These are couplings of probability mass functions, not of general
probability measures. The probability of the disagreement event is its value under
`PMF.toOuterMeasure`, so `α` may be infinite and needs no measurable structure.

## Main statements

* `coupledWithin_iff`: the relation in terms of the two marginals.
* `coupledWithin_zero_iff`: probability mass functions are coupled within `0` exactly when they
  are equal.
* `CoupledWithin.symm`, `CoupledWithin.mono` and `CoupledWithin.map`: the relation is symmetric,
  monotone in the bound, and preserved by applying a common map to both coordinates.

## References

* David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society, 2017, §4.2 "Coupling and Total Variation Distance" (from p. 49), for
  couplings and the probability that coupled samples differ. The properties above are proved
  directly from the definition.
-/

open scoped ENNReal

namespace MathlibExt.Probability.TotalVariationCoupling

variable {α β : Type*}

/-- **Approximate coupling.** Probability mass functions `p` and `q` on a type `α` are coupled
within `ε` if some coupling `r` of `p` and `q`, a law on `α × α` with marginals `p` and `q`,
assigns outer-measure probability at most `ε` to the event `{x | x.1 ≠ x.2}` that the two
coordinates differ. -/
def CoupledWithin (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∃ r : PMF (α × α), IsCoupling p q r ∧ r.toOuterMeasure {x | x.1 ≠ x.2} ≤ ε

/-- The two marginal equations that `IsCoupling` packages. This is the only place where this
file uses the definition of `IsCoupling`. -/
private theorem isCoupling_iff_map {p q : PMF α} {r : PMF (α × α)} :
    IsCoupling p q r ↔ r.map Prod.fst = p ∧ r.map Prod.snd = q :=
  Iff.rfl

/-- **Approximate couplings through marginals.** Probability mass functions `p` and `q` are
coupled within `ε` exactly when some law `r` on `α × α` has first marginal `p` and second
marginal `q` and assigns outer-measure probability at most `ε` to the event `{x | x.1 ≠ x.2}`. -/
theorem coupledWithin_iff {p q : PMF α} {ε : ℝ≥0∞} :
    CoupledWithin p q ε ↔ ∃ r : PMF (α × α), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧
      r.toOuterMeasure {x | x.1 ≠ x.2} ≤ ε := by
  constructor
  · rintro ⟨r, hr, hε⟩
    exact ⟨r, (isCoupling_iff_map.mp hr).1, (isCoupling_iff_map.mp hr).2, hε⟩
  · rintro ⟨r, hp, hq, hε⟩
    exact ⟨r, isCoupling_iff_map.mpr ⟨hp, hq⟩, hε⟩

/-- **Coupled within zero means equal.** Probability mass functions `p` and `q` are coupled
within `0` exactly when `p = q`. -/
theorem coupledWithin_zero_iff {p q : PMF α} : CoupledWithin p q 0 ↔ p = q := by
  rw [coupledWithin_iff]
  constructor
  · rintro ⟨r, rfl, rfl, hr⟩
    -- The coupling puts no mass off the diagonal.
    have hdiag : ∀ x ∈ r.support, x.1 = x.2 := fun x hx => by
      by_contra hne
      exact Set.disjoint_left.mp
        ((r.toOuterMeasure_apply_eq_zero_iff _).mp (le_antisymm hr zero_le)) hx hne
    refine PMF.ext fun a => ?_
    have hset : Prod.fst ⁻¹' {a} ∩ r.support = Prod.snd ⁻¹' {a} ∩ r.support := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨(hdiag x h.2).symm.trans h.1, h.2⟩,
        fun h => ⟨(hdiag x h.2).trans h.1, h.2⟩⟩
    have h := r.toOuterMeasure_apply_eq_of_inter_support_eq hset
    rwa [← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
  · intro hpq
    -- The diagonal coupling.
    refine ⟨p.map fun a => (a, a), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id p
    · rw [PMF.map_comp, ← hpq]
      exact PMF.map_id p
    · have hempty : (fun a : α => (a, a)) ⁻¹' {x : α × α | x.1 ≠ x.2} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ha => ha rfl
      rw [PMF.toOuterMeasure_map_apply, hempty]
      exact ((p.toOuterMeasure_apply_eq_zero_iff ∅).mpr (Set.disjoint_empty _)).le

/-- **Symmetry of approximate coupling.** If `p` and `q` are coupled within `ε`, then `q` and `p`
are coupled within `ε`. -/
theorem CoupledWithin.symm {p q : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin p q ε) :
    CoupledWithin q p ε := by
  obtain ⟨r, hp, hq, hr⟩ := coupledWithin_iff.mp h
  refine coupledWithin_iff.mpr ⟨r.map Prod.swap, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact hq
  · rw [PMF.map_comp]
    exact hp
  · have hswap : Prod.swap ⁻¹' {x : α × α | x.1 ≠ x.2} = {x : α × α | x.1 ≠ x.2} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      exact ne_comm
    rwa [PMF.toOuterMeasure_map_apply, hswap]

/-- **Monotonicity of approximate coupling.** If `p` and `q` are coupled within `ε` and `ε ≤ δ`,
then `p` and `q` are coupled within `δ`. -/
theorem CoupledWithin.mono {p q : PMF α} {ε δ : ℝ≥0∞} (h : CoupledWithin p q ε) (hεδ : ε ≤ δ) :
    CoupledWithin p q δ := by
  obtain ⟨r, hp, hq, hr⟩ := coupledWithin_iff.mp h
  exact coupledWithin_iff.mpr ⟨r, hp, hq, hr.trans hεδ⟩

/-- **Approximate coupling under a common map.** If `p` and `q` are coupled within `ε`, then for
every map `f` the images `p.map f` and `q.map f` are coupled within `ε`. -/
theorem CoupledWithin.map {p q : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin p q ε) (f : α → β) :
    CoupledWithin (p.map f) (q.map f) ε := by
  obtain ⟨r, hp, hq, hr⟩ := coupledWithin_iff.mp h
  refine coupledWithin_iff.mpr ⟨r.map (Prod.map f f), ?_, ?_, ?_⟩
  · rw [PMF.map_comp, Prod.map_fst', ← PMF.map_comp, hp]
  · rw [PMF.map_comp, Prod.map_snd', ← PMF.map_comp, hq]
  · -- The images of the coupled points can differ only where the points themselves differ.
    have hsub : Prod.map f f ⁻¹' {y : β × β | y.1 ≠ y.2} ⊆ {x : α × α | x.1 ≠ x.2} :=
      fun x hx heq => hx (congrArg f heq)
    rw [PMF.toOuterMeasure_map_apply]
    exact (MeasureTheory.measure_mono (μ := r.toOuterMeasure) hsub).trans hr

end MathlibExt.Probability.TotalVariationCoupling
