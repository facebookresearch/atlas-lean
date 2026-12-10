/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Lebesgue decomposition with respect to an arbitrary positive measure

A vector measure that is both absolutely continuous and singular with respect to another vector
measure is zero. A vector measure with values in a normed additive commutative group and with
finite total variation splits uniquely as the sum of a part absolutely continuous with respect to
a positive measure `μ` and a part singular with respect to `μ`; no σ-finiteness of `μ` is assumed,
and the absolutely continuous part need not have a density. Complex and real measures have finite
total variation, which gives the Lebesgue decomposition theorem of Axler, *Measure, Integration &
Real Analysis*, results 9.34 and 9.35.

The construction takes a `μ`-null measurable set `B` of maximal total variation, so that the total
variation of `ν` vanishes on every `μ`-null measurable set disjoint from `B`; the singular part is
the restriction of `ν` to `B` and the absolutely continuous part its restriction to `Bᶜ`.
-/

@[expose] public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

namespace VectorMeasure

/-- **A vector measure that is absolutely continuous and singular with respect to the same vector
measure is zero.** Let $(X, \mathcal{S})$ be a measurable space, let $M$ and $N$ be additive
commutative monoids equipped with topologies, with $M$ Hausdorff, and let $v$ and $w$
be set functions on $\mathcal{S}$ with values in $M$ and $N$ respectively, vanishing at
$\varnothing$ and countably additive (for every disjoint sequence in $\mathcal{S}$ the series of
values converges unconditionally to the value on the union). Suppose that $v(E) = 0$ for every
$E \in \mathcal{S}$ with $w(E) = 0$, and that there is $A \in \mathcal{S}$ such that $v(E) = 0$ for
every $E \in \mathcal{S}$ with $E \subseteq A$ and $w(E) = 0$ for every $E \in \mathcal{S}$ with
$E \subseteq X \setminus A$. Then $v(E) = 0$ for every $E \in \mathcal{S}$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), §9B,
result 9.34, p. 270, https://measure.axler.net/. The source states the case where $v$ is a
complex measure and $w$ is a (positive) measure; the general form is derived here. -/
theorem eq_zero_of_absolutelyContinuous_of_mutuallySingular {M N : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [T2Space M] [AddCommMonoid N] [TopologicalSpace N]
    {v : VectorMeasure α M} {w : VectorMeasure α N} (hac : v ≪ᵥ w) (hs : v ⟂ᵥ w) : v = 0 := by
  obtain ⟨s, hsm, hv, hw⟩ := hs
  ext E hE
  rw [zero_apply, ← Set.inter_union_sdiff E s,
    of_union Set.disjoint_sdiff_inter.symm (hE.inter hsm) (hE.diff hsm),
    hv _ Set.inter_subset_right, hac (hw _ (Set.sdiff_subset_compl E s)), add_zero]

/-- **Lebesgue decomposition of a vector measure of finite total variation with respect to an
arbitrary positive measure: existence.** Let $(X, \mathcal{S})$ be a measurable space, let $V$ be a
normed additive commutative group, and let $\nu$ be a countably additive set function on
$\mathcal{S}$ with values in $V$ (for every disjoint sequence in $\mathcal{S}$ the series of values
converges unconditionally to the value on the union) whose total variation measure $|\nu|$ is
finite, where for $E\in\mathcal{S}$,
$|\nu|(E) = \sup \sum_{k=1}^n \|\nu(E_k)\|$ over all finite families of disjoint sets
$E_1, \dots, E_n \in \mathcal{S}$ contained in $E$. Let $\mu$ be a (positive) measure on
$(X, \mathcal{S})$, not necessarily σ-finite. Then there are countably additive set functions
$\nu_a$ and $\nu_s$ on $\mathcal{S}$ with values in $V$ such that

* $\nu = \nu_a + \nu_s$;
* $\nu_a(E) = 0$ for every $E \in \mathcal{S}$ with $\mu(E) = 0$;
* there is $A \in \mathcal{S}$ such that $\nu_s(E) = 0$ for every $E \in \mathcal{S}$ with
  $E \subseteq A$, and $\mu(E) = 0$ for every $E \in \mathcal{S}$ with $E \subseteq X \setminus A$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), §9B,
result 9.35, p. 271, https://measure.axler.net/. The source states the case of complex measures;
the form for finite total variation in a normed group is derived here, following the source's
proof. -/
theorem exists_lebesgueDecomposition_of_isFiniteMeasure_variation {V : Type*}
    [NormedAddCommGroup V] (ν : VectorMeasure α V) [IsFiniteMeasure ν.variation]
    (μ : Measure α) :
    ∃ νa νs : VectorMeasure α V, νa + νs = ν ∧ νa ≪ᵥ μ.toENNRealVectorMeasure ∧
      νs ⟂ᵥ μ.toENNRealVectorMeasure := by
  -- A `μ`-null measurable set on which `ν.variation` is as large as possible.
  set S : Set (Set α) := {B | MeasurableSet B ∧ μ B = 0}
  set T : Set ℝ≥0∞ := (fun B => ν.variation B) '' S
  have hTne : T.Nonempty := ⟨_, ∅, ⟨MeasurableSet.empty, measure_empty⟩, rfl⟩
  obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hTne (OrderTop.bddAbove T)
  choose C hCS hC using hu_mem
  set B : Set α := ⋃ n, C n
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (hCS n).1
  have hBμ : μ B = 0 := measure_iUnion_null fun n => (hCS n).2
  have hsup : sSup T ≤ ν.variation B := by
    refine le_of_tendsto' hu_tend fun n => ?_
    rw [← hC n]
    exact measure_mono (subset_iUnion C n)
  have hmax : ∀ E, MeasurableSet E → μ E = 0 → ν.variation (E \ B) = 0 := by
    intro E hE hEμ
    have hBE : ν.variation (B ∪ E) ≤ ν.variation B :=
      (le_sSup (show ν.variation (B ∪ E) ∈ T from
        ⟨B ∪ E, ⟨hBm.union hE, measure_union_null hBμ hEμ⟩, rfl⟩)).trans hsup
    rw [← Set.union_sdiff_self, measure_union Set.disjoint_sdiff_right (hE.diff hBm)] at hBE
    have h0 : ν.variation B + ν.variation (E \ B) ≤ ν.variation B + 0 := by
      rwa [add_zero]
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h0) bot_le
  refine ⟨ν.restrict Bᶜ, ν.restrict B, ?_, ?_, ?_⟩
  · ext E hE
    rw [add_apply, restrict_apply _ hBm.compl hE, restrict_apply _ hBm hE]
    conv_rhs => rw [← Set.inter_union_compl E B]
    rw [of_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
      (hE.inter hBm) (hE.inter hBm.compl), add_comm]
  · refine AbsolutelyContinuous.mk fun E hE hEμ => ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hEμ
    rw [restrict_apply _ hBm.compl hE, ← Set.sdiff_eq]
    exact eNorm_eq_zero.1 (le_antisymm
      ((eNorm_measure_le_variation ν _).trans (hmax E hE hEμ).le) bot_le)
  · refine MutuallySingular.mk Bᶜ hBm.compl (fun t htB ht => ?_) (fun t htB ht => ?_)
    · rw [restrict_apply _ hBm ht,
        Set.disjoint_iff_inter_eq_empty.1 (Set.subset_compl_iff_disjoint_right.1 htB), ν.empty]
    · rw [Measure.toENNRealVectorMeasure_apply_measurable ht]
      exact measure_mono_null (by simpa using htB) hBμ

/-- **Lebesgue decomposition with respect to a positive measure: uniqueness.** Let
$(X, \mathcal{S})$ be a measurable space, let $M$ be a Hausdorff topological additive commutative
group, and let $\mu$ be a (positive) measure on $(X, \mathcal{S})$, not necessarily σ-finite. Let
$\nu_1, \nu_2, \nu_1', \nu_2'$ be countably additive set functions on $\mathcal{S}$ with values in
$M$ (for every disjoint sequence in $\mathcal{S}$ the series of values converges unconditionally to
the value on the union) such that $\nu_1 + \nu_2 = \nu_1' + \nu_2'$, such that $\nu_1(E) = 0$ and
$\nu_1'(E) = 0$ for every $E \in \mathcal{S}$ with $\mu(E) = 0$, and such that each of $\nu_2$ and
$\nu_2'$ is singular with respect to $\mu$: for $\nu_2$ there is $A \in \mathcal{S}$ with
$\nu_2(E) = 0$ for every $E \in \mathcal{S}$ with $E \subseteq A$ and $\mu(E) = 0$ for every
$E \in \mathcal{S}$ with $E \subseteq X \setminus A$, and likewise for $\nu_2'$ with its own set
$A'$. Then $\nu_1 = \nu_1'$ and $\nu_2 = \nu_2'$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), §9B,
result 9.35, p. 271, https://measure.axler.net/. The source states the uniqueness for complex
measures; the general form is derived here, following the source's proof. -/
theorem lebesgueDecomposition_unique {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [T2Space M] {μ : Measure α} {ν₁ ν₂ ν₁' ν₂' : VectorMeasure α M}
    (h : ν₁ + ν₂ = ν₁' + ν₂') (h₁ : ν₁ ≪ᵥ μ.toENNRealVectorMeasure)
    (h₂ : ν₂ ⟂ᵥ μ.toENNRealVectorMeasure) (h₁' : ν₁' ≪ᵥ μ.toENNRealVectorMeasure)
    (h₂' : ν₂' ⟂ᵥ μ.toENNRealVectorMeasure) : ν₁ = ν₁' ∧ ν₂ = ν₂' := by
  have hd : ν₁ - ν₁' = ν₂' - ν₂ := by
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hsing : ν₁ - ν₁' ⟂ᵥ μ.toENNRealVectorMeasure := by
    rw [hd, sub_eq_add_neg]
    exact h₂'.add_left h₂.neg_left
  have hz : ν₁ - ν₁' = 0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular (h₁.sub h₁') hsing
  have h1 : ν₁ = ν₁' := sub_eq_zero.1 hz
  refine ⟨h1, ?_⟩
  rw [h1] at h
  exact add_left_cancel h

/-- **Lebesgue decomposition of a vector measure of finite total variation with respect to an
arbitrary positive measure.** Let $(X, \mathcal{S})$ be a measurable space, let $V$ be a normed
additive commutative group, and let $\nu$ be a countably additive set function on $\mathcal{S}$ with
values in $V$ (for every disjoint sequence in $\mathcal{S}$ the series of values converges
unconditionally to the value on the union) whose total variation measure $|\nu|$ is finite, where
for $E\in\mathcal{S}$, $|\nu|(E) = \sup \sum_{k=1}^n \|\nu(E_k)\|$ over all finite families
of disjoint sets $E_1, \dots, E_n \in \mathcal{S}$ contained in $E$. Let $\mu$ be a (positive)
measure on
$(X, \mathcal{S})$, not necessarily σ-finite. Then there is exactly one pair $(\nu_a, \nu_s)$ of
countably additive set functions on $\mathcal{S}$ with values in $V$ such that

* $\nu = \nu_a + \nu_s$;
* $\nu_a(E) = 0$ for every $E \in \mathcal{S}$ with $\mu(E) = 0$;
* there is $A \in \mathcal{S}$ such that $\nu_s(E) = 0$ for every $E \in \mathcal{S}$ with
  $E \subseteq A$, and $\mu(E) = 0$ for every $E \in \mathcal{S}$ with $E \subseteq X \setminus A$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), §9B,
result 9.35, p. 271, https://measure.axler.net/. The source states the case of complex measures;
the form for finite total variation in a normed group is derived here, following the source's
proof. -/
theorem existsUnique_lebesgueDecomposition {V : Type*} [NormedAddCommGroup V]
    (ν : VectorMeasure α V) [IsFiniteMeasure ν.variation] (μ : Measure α) :
    ∃! p : VectorMeasure α V × VectorMeasure α V, p.1 + p.2 = ν ∧
      p.1 ≪ᵥ μ.toENNRealVectorMeasure ∧ p.2 ⟂ᵥ μ.toENNRealVectorMeasure := by
  obtain ⟨νa, νs, h, ha, hs⟩ := exists_lebesgueDecomposition_of_isFiniteMeasure_variation ν μ
  refine ⟨(νa, νs), ⟨h, ha, hs⟩, ?_⟩
  rintro ⟨ν₁, ν₂⟩ ⟨h', h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ := lebesgueDecomposition_unique (h'.trans h.symm) h₁ h₂ ha hs
  rfl

end VectorMeasure

namespace ComplexMeasure

/-- **Lebesgue decomposition theorem for complex measures.** Let $(X, \mathcal{S})$ be a measurable
space, let $\mu$ be a (positive) measure on $(X, \mathcal{S})$, not necessarily σ-finite, and let
$\nu$ be a complex measure on $(X, \mathcal{S})$, that is, a countably additive function
$\mathcal{S} \to \mathbb{C}$. Then there is exactly one pair $(\nu_a, \nu_s)$ of complex measures on
$(X, \mathcal{S})$ such that

* $\nu = \nu_a + \nu_s$;
* $\nu_a$ is absolutely continuous with respect to $\mu$: $\nu_a(E) = 0$ for every
  $E \in \mathcal{S}$ with $\mu(E) = 0$;
* $\nu_s$ and $\mu$ are singular with respect to each other: there is $A \in \mathcal{S}$ such that
  $\nu_s(E) = 0$ for every $E \in \mathcal{S}$ with $E \subseteq A$, and $\mu(E) = 0$ for every
  $E \in \mathcal{S}$ with $E \subseteq X \setminus A$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), §9B,
result 9.35, p. 271, https://measure.axler.net/. -/
theorem existsUnique_lebesgueDecomposition (ν : ComplexMeasure α) (μ : Measure α) :
    ∃! p : ComplexMeasure α × ComplexMeasure α, p.1 + p.2 = ν ∧
      p.1 ≪ᵥ μ.toENNRealVectorMeasure ∧ p.2 ⟂ᵥ μ.toENNRealVectorMeasure := by
  have := isFiniteMeasure_variation ν
  exact VectorMeasure.existsUnique_lebesgueDecomposition ν μ

end ComplexMeasure

namespace SignedMeasure

/-- **Lebesgue decomposition theorem for real measures.** Let $(X, \mathcal{S})$ be a measurable
space, let $\mu$ be a (positive) measure on $(X, \mathcal{S})$, not necessarily σ-finite, and let
$\nu$ be a real measure on $(X, \mathcal{S})$, that is, a countably additive function
$\mathcal{S} \to \mathbb{R}$. Then there is exactly one pair $(\nu_a, \nu_s)$ of real measures on
$(X, \mathcal{S})$ such that

* $\nu = \nu_a + \nu_s$;
* $\nu_a$ is absolutely continuous with respect to $\mu$: $\nu_a(E) = 0$ for every
  $E \in \mathcal{S}$ with $\mu(E) = 0$;
* $\nu_s$ and $\mu$ are singular with respect to each other: there is $A \in \mathcal{S}$ such that
  $\nu_s(E) = 0$ for every $E \in \mathcal{S}$ with $E \subseteq A$, and $\mu(E) = 0$ for every
  $E \in \mathcal{S}$ with $E \subseteq X \setminus A$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020), §9B,
result 9.35, p. 271, https://measure.axler.net/. The source states the theorem for complex
measures, and a margin note beside its proof observes that the construction gives real measures
$\nu_a$ and $\nu_s$ when $\nu$ is a real measure. The real version is derived here. -/
theorem existsUnique_lebesgueDecomposition (ν : SignedMeasure α) (μ : Measure α) :
    ∃! p : SignedMeasure α × SignedMeasure α, p.1 + p.2 = ν ∧
      p.1 ≪ᵥ μ.toENNRealVectorMeasure ∧ p.2 ⟂ᵥ μ.toENNRealVectorMeasure := by
  have := isFiniteMeasure_variation ν
  exact VectorMeasure.existsUnique_lebesgueDecomposition ν μ

end SignedMeasure

end MeasureTheory
