/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RecursiveIndependence
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Marginals of PCWT laws

The marginal clause of Theorem 5 of Peña, Nilsson, Björkegren and Tegnér, for probability laws on
the product of finitely many standard Borel spaces: composition and weak transitivity pass from the
joint law to the marginal law of any block of coordinates, because a block-independence statement
about the marginal is the same statement about the joint law. On finitely many finite coordinate
spaces, positivity with respect to counting measure passes to the marginal as well, since the
preimage of every marginal cell contains a joint cell. Unlike the conditional clause of that
theorem, the marginal clause needs no context-invariance assumption.

## Main results

* `blockCI_map_restrict_iff`: for a probability law on the product of finitely many standard
  Borel spaces and a block `K` of coordinates, blocks of `K` are block-independent under the
  marginal law of `K` exactly when their images among all coordinates are block-independent under
  the joint law.
* `IsCWT.map_restrict`: for a probability law on the product of finitely many standard Borel
  spaces, composition and weak transitivity pass to the marginal law of every block.
* `isPCWT_marginal`: for a probability law on the product of finitely many finite standard Borel
  spaces that is PCWT with respect to counting measure on each coordinate, the marginal law of
  every block is PCWT with respect to counting measure.

## Implementation notes

Conditional independence under the marginal law is read off the joint law through Mathlib's
description of conditional independence by conditional distributions
(`condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib`) and the conditional
distributions of an image law (`condDistrib_map`).

Reference: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), numbering of arXiv:1206.6847v1 (the version read): Section 4,
Theorem 5 and its proof.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory

section Pushforward

variable {Ω Ω' β β' γ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mβ : MeasurableSpace β} {mβ' : MeasurableSpace β'} {mγ : MeasurableSpace γ}
  {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → Ω'} {X : Ω' → β} {Y : Ω' → β'}

-- For a finite measure and measurable maps, independence under an image law is independence of
-- the composed observations.
private lemma indepFun_map_iff (hF : Measurable F) (hX : Measurable X) (hY : Measurable Y) :
    X ⟂ᵢ[μ.map F] Y ↔ (X ∘ F) ⟂ᵢ[μ] (Y ∘ F) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map (hX.comp hF).aemeasurable (hY.comp hF).aemeasurable,
    Measure.map_map (hX.prodMk hY) hF, Measure.map_map hX hF, Measure.map_map hY hF]
  rfl

-- For a finite measure and measurable maps between standard Borel spaces, with nonempty standard
-- Borel targets, conditional independence under an image law is conditional independence of the
-- composed observations given the composed conditioning observation.
private lemma condIndepFun_map_iff [StandardBorelSpace Ω] [StandardBorelSpace Ω']
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace β'] [Nonempty β'] {Z : Ω' → γ}
    (hF : Measurable F) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    X ⟂ᵢ[Z, hZ; μ.map F] Y ↔ (X ∘ F) ⟂ᵢ[Z ∘ F, hZ.comp hF; μ] (Y ∘ F) := by
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (hX.comp hF) (hY.comp hF)
      (hZ.comp hF), Measure.map_map (hZ.prodMk (hX.prodMk hY)) hF, Measure.map_map hZ hF]
  have h₁ := condDistrib_map (ν := μ) (f := F) (X := Z) (Y := X) hZ.aemeasurable hX.aemeasurable
    hF.aemeasurable
  have h₂ := condDistrib_map (ν := μ) (f := F) (X := Z) (Y := Y) hZ.aemeasurable hY.aemeasurable
    hF.aemeasurable
  rw [Measure.comp_congr (η := Kernel.id ×ₖ (condDistrib (X ∘ F) (Z ∘ F) μ ×ₖ
    condDistrib (Y ∘ F) (Z ∘ F) μ)) ?_]
  · rfl
  · filter_upwards [h₁, h₂] with a ha hb
    simp only [Kernel.prod_apply, ha, hb]

-- Conditional independence depends on the conditioning σ-algebra only.
private lemma condIndepFun_congr_left [StandardBorelSpace Ω] {m₁ m₂ : MeasurableSpace Ω}
    (e : m₁ = m₂) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) {f : Ω → β} {g : Ω → β'} :
    CondIndepFun m₁ h₁ f g μ ↔ CondIndepFun m₂ h₂ f g μ := by
  subst e; rfl

end Pushforward

section Reindex

variable {V : Type*} {E : V → Type*} {K : Finset V}

private lemma mem_of_mem_map {A : Finset K} {v : V} (hv : v ∈ A.map (.subtype (· ∈ K))) :
    v ∈ K := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
  exact a.2

private lemma mk_mem_of_mem_map {A : Finset K} {v : V} (hv : v ∈ A.map (.subtype (· ∈ K))) :
    (⟨v, mem_of_mem_map hv⟩ : K) ∈ A := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
  exact ha

-- The coordinates in a block `A` of `K`, read off those in the image of `A` among all coordinates.
private def fromImage (A : Finset K) (x : ∀ j : A.map (.subtype (· ∈ K)), E j) :
    ∀ j : A, E j.1.1 :=
  fun j => x ⟨j.1.1, Finset.mem_map_of_mem _ j.2⟩

-- The coordinates in the image of a block `A` of `K`, read off those in `A`.
private def toImage (A : Finset K) (y : ∀ j : A, E j.1.1) :
    ∀ j : A.map (.subtype (· ∈ K)), E j :=
  fun j => y ⟨⟨j.1, mem_of_mem_map j.2⟩, mk_mem_of_mem_map j.2⟩

private lemma restrict_comp_restrict (A : Finset K) :
    A.restrict ∘ K.restrict (π := E) = fromImage A ∘ (A.map (.subtype (· ∈ K))).restrict :=
  rfl

private lemma restrict_map_eq (A : Finset K) :
    (A.map (.subtype (· ∈ K))).restrict (π := E) = toImage A ∘ (A.restrict ∘ K.restrict) :=
  rfl

variable [∀ i, MeasurableSpace (E i)]

private lemma measurable_fromImage (A : Finset K) : Measurable (fromImage (E := E) A) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private lemma measurable_toImage (A : Finset K) : Measurable (toImage (E := E) A) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

-- A block of `K` and its image among all coordinates generate the same σ-algebra.
private lemma comap_restrict_comp_restrict (A : Finset K) :
    MeasurableSpace.comap (A.restrict ∘ K.restrict (π := E)) inferInstance =
      MeasurableSpace.comap (A.map (.subtype (· ∈ K))).restrict inferInstance := by
  apply le_antisymm
  · rw [restrict_comp_restrict]
    exact ((measurable_fromImage A).comp (comap_measurable _)).comap_le
  · rw [restrict_map_eq]
    exact ((measurable_toImage A).comp (comap_measurable _)).comap_le

end Reindex

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]

/-- **Block independence in a marginal law.** Let `μ` be a probability law on the product of
finitely many standard Borel spaces `E i`, and `K` a block of coordinates. For blocks `A`, `B` and
`S` of `K`, the marginal law of the coordinates in `K` makes `A` and `B` independent given `S`
(block independence `BlockCI`, which is independence outright when `S` is empty) exactly when `μ`
makes the images of `A` and `B` among all coordinates independent given the image of `S`. The
blocks need not be disjoint; Peña et al. state this for mutually disjoint blocks.

Source: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), numbering of arXiv:1206.6847v1 (the version read): Section 4,
first step of the proof of Theorem 5. -/
theorem blockCI_map_restrict_iff (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (K : Finset V) (A B S : Finset K) :
    BlockCI (μ.map K.restrict) A B S ↔ BlockCI μ (A.map (.subtype (· ∈ K)))
      (B.map (.subtype (· ∈ K))) (S.map (.subtype (· ∈ K))) := by
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  have : ∀ i, Nonempty (E i) := fun i => ⟨x₀ i⟩
  have hF : Measurable (K.restrict (π := E)) := K.measurable_restrict
  unfold BlockCI
  by_cases hS : S = ∅
  · rw [ite_eq_left hS, ite_eq_left (by simp [hS]),
      indepFun_map_iff hF A.measurable_restrict B.measurable_restrict]
    exact ⟨fun h => h.comp (measurable_toImage A) (measurable_toImage B),
      fun h => h.comp (measurable_fromImage A) (measurable_fromImage B)⟩
  · rw [ite_eq_right hS, ite_eq_right (by simpa using hS),
      condIndepFun_map_iff hF A.measurable_restrict B.measurable_restrict S.measurable_restrict,
      condIndepFun_congr_left (comap_restrict_comp_restrict S) _
        (S.map (.subtype (· ∈ K))).measurable_restrict.comap_le]
    exact ⟨fun h => h.comp (measurable_toImage A) (measurable_toImage B),
      fun h => h.comp (measurable_fromImage A) (measurable_fromImage B)⟩

/-- **Composition and weak transitivity pass to marginal laws.** Let `μ` be a probability law on
the product of finitely many standard Borel spaces `E i` that satisfies composition and weak
transitivity over disjoint blocks of coordinates (`IsCWT`). Then for every block `K` of
coordinates, the marginal law of the coordinates in `K` satisfies composition and weak
transitivity over disjoint blocks of `K`. No positivity assumption is needed.

Source: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), numbering of arXiv:1206.6847v1 (the version read): Section 4,
Theorem 5, first claim, and its proof. -/
theorem IsCWT.map_restrict {μ : Measure (∀ i, E i)} [IsProbabilityMeasure μ] (h : IsCWT μ)
    (K : Finset V) : IsCWT (μ.map K.restrict) where
  composition A B C S hAB hAC hAS hBC hBS hCS h₁ h₂ := by
    rw [blockCI_map_restrict_iff] at h₁ h₂ ⊢
    rw [Finset.map_union]
    exact h.composition _ _ _ _ (Finset.disjoint_map _ |>.2 hAB) (Finset.disjoint_map _ |>.2 hAC)
      (Finset.disjoint_map _ |>.2 hAS) (Finset.disjoint_map _ |>.2 hBC)
      (Finset.disjoint_map _ |>.2 hBS) (Finset.disjoint_map _ |>.2 hCS) h₁ h₂
  weakTransitivity A B S k hAB hAS hBS hkA hkB hkS h₁ h₂ := by
    rw [blockCI_map_restrict_iff] at h₁ h₂
    rw [blockCI_map_restrict_iff, blockCI_map_restrict_iff, Finset.map_singleton]
    rw [Finset.map_insert] at h₂
    exact h.weakTransitivity _ _ _ k.1 (Finset.disjoint_map _ |>.2 hAB)
      (Finset.disjoint_map _ |>.2 hAS) (Finset.disjoint_map _ |>.2 hBS)
      (by simpa using hkA) (by simpa using hkB) (by simpa using hkS) h₁ h₂

section FiniteTables

-- On a finite product of finite spaces with measurable singletons, a set has counting mass zero
-- exactly when it is empty.
private lemma pi_count_eq_zero_iff {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
    {s : Set (∀ i, α i)} :
    Measure.pi (fun i => (Measure.count : Measure (α i))) s = 0 ↔ s = ∅ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have := measure_mono_null (Set.singleton_subset_iff.2 hx) h
  simp [Measure.pi_singleton] at this

variable [∀ i, Finite (E i)]

-- On finitely many finite standard Borel coordinate spaces, a probability law is PCWT with respect
-- to counting measure on each coordinate exactly when every joint cell has positive mass and the
-- law satisfies composition and weak transitivity.
theorem isPCWT_count_iff (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] :
    IsPCWT μ (fun _ => Measure.count) ↔ (∀ x, μ {x} ≠ 0) ∧ IsCWT μ := by
  refine ⟨fun h => ⟨fun x hx => Set.singleton_ne_empty x (pi_count_eq_zero_iff.1 (h.2.1 hx)),
    h.2.2⟩, fun h => ⟨fun s hs => by rw [pi_count_eq_zero_iff.1 hs]; simp, fun s hs => ?_, h.2⟩⟩
  rw [pi_count_eq_zero_iff]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  exact h.1 x (measure_mono_null (Set.singleton_subset_iff.2 hx) hs)

/-- **PCWT laws of finite tables have PCWT marginals.** Let `μ` be a probability law on the
product of finitely many finite standard Borel spaces `E i` that is PCWT with respect to counting
measure on each coordinate: every joint cell has positive mass, and `μ` satisfies composition and
weak transitivity. Then for every block `K` of coordinates, the marginal law of the coordinates in
`K` is PCWT with respect to counting measure on each of them. This is the marginal clause of Peña
et al., Theorem 5, for positive finite tables, together with the positivity of the marginal:
retaining an arbitrary block preserves PCWT, and no context-invariance assumption is needed.
Counting measure on each coordinate makes positivity a requirement on every joint cell.

Source: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), numbering of arXiv:1206.6847v1 (the version read): Section 4,
Theorem 5, first claim (composition and weak transitivity of the marginal); the positivity of the
marginal is derived here. -/
theorem isPCWT_marginal (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (h : IsPCWT μ (fun _ => Measure.count)) (K : Finset V) :
    IsPCWT (μ.map K.restrict) (fun _ => Measure.count) := by
  rw [isPCWT_count_iff] at h ⊢
  refine ⟨fun y hy => ?_, h.2.map_restrict K⟩
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  -- A joint cell inside the preimage of the marginal cell of `y`.
  let x : ∀ i, E i := fun i => if hi : i ∈ K then y ⟨i, hi⟩ else x₀ i
  have hx : K.restrict x = y := by
    funext j
    simp [x, Finset.restrict, j.2]
  exact h.1 x (measure_mono_null (by simp [hx]) (nonpos_iff_eq_zero.1
    ((Measure.le_map_apply K.measurable_restrict.aemeasurable {y}).trans hy.le)))

end FiniteTables

end MathlibExt.Probability.RecursiveIndependence
