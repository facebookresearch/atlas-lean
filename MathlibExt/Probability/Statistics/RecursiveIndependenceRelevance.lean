/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RecursiveIndependence
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Relevance under PCWT laws is reachability through marginal dependencies

Theorem 1 of Nilsson, Peña, Björkegren and Tegnér: for a PCWT law, a predictor is relevant to the
response, that is, dependent on it given some context of other observations, exactly when it is
reachable from the response through marginal dependencies.

If `k` is not reachable from `y`, every reachable observation is marginally independent of every
unreachable one, so by composition the reachable block is independent of the unreachable block,
and decomposition and weak union give the independence of `y` and `k` given any context.
Conversely, for `k` among the observations exactly `n + 1` marginal edges away from `y`, induction
on `n` gives a context, within `n` edges of `y`, in which `y` and `k` are dependent: weak
transitivity passes the dependence of `y` on a predecessor `w` of `k` on to `k`, and contraction
rules out the other alternative, because `k` is marginally independent of that context and
marginally dependent on `w`.

Symmetry, decomposition, weak union and contraction hold for block independence under every
probability law; they are derived here from Mathlib's description of conditional independence by
conditional distributions (`condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight`).

Source: R. Nilsson, J. M. Peña, J. Björkegren and J. Tegnér, *Detecting multivariate
differentially expressed genes*, BMC Bioinformatics 8 (2007), 150, in its PubMed Central full text
(PMC1885271, the version read): Theorem 1, in the subsection *Consistency of the RIT algorithm* of
*Results*, and Additional file 1, Section 2, *Proof of theorem 1*, pp. 1–2, which states it as its
Theorem 2 and proves it on p. 2 from symmetry, decomposition, weak union and contraction (its
Theorem 1) and the composition and weak transitivity of the PCWT class (its Definition 1, p. 1).
Its proof of the converse is by induction on the length of a shortest path and conditions on the
whole interior of the path; the induction here is on the distance, with a context inside the
smaller ball.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory

section Generic

variable {Ω α β δ γ X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace δ] [MeasurableSpace γ] [MeasurableSpace X] [MeasurableSpace Y]

-- Pushing a composition-product forward along a map of its first component.
private lemma map_compProd_left (ρ : Measure X) [IsFiniteMeasure ρ] {φ : X → Y} (hφ : Measurable φ)
    (κ : Kernel Y α) [IsFiniteKernel κ] :
    (ρ ⊗ₘ κ.comap φ hφ).map (Prod.map φ id) = ρ.map φ ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs,
    Measure.compProd_apply (hφ.prodMap measurable_id hs), Measure.compProd_apply hs,
    lintegral_map (κ.measurable_kernel_prodMk_left hs) hφ]
  rfl

variable [StandardBorelSpace Ω] [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β]
  [Nonempty β] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α} {g : Ω → β} {k : Ω → γ}

private lemma condIndepFun_iff_map_eq (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    g ⟂ᵢ[k, hk; μ] f ↔ μ.map (fun ω => ((k ω, g ω), f ω)) =
      μ.map (fun ω => (k ω, g ω)) ⊗ₘ (condDistrib f k μ).prodMkRight β := by
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hf hg hk]
  exact condDistrib_ae_eq_iff_measure_eq_compProd (hk.prodMk hg).aemeasurable hf.aemeasurable _

private lemma condIndepFun_of_map_eq (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (η : Kernel γ α) [IsMarkovKernel η]
    (h : μ.map (fun ω => ((k ω, g ω), f ω)) = μ.map (fun ω => (k ω, g ω)) ⊗ₘ η.prodMkRight β) :
    g ⟂ᵢ[k, hk; μ] f := by
  have hkg : Measurable (fun ω => (k ω, g ω)) := hk.prodMk hg
  have hmarg : μ.map (fun ω => (k ω, f ω)) = μ.map k ⊗ₘ η := by
    have h1 := congrArg (Measure.map (Prod.map Prod.fst id)) h
    rw [Measure.map_map (measurable_fst.prodMap measurable_id) (hkg.prodMk hf)] at h1
    calc μ.map (fun ω => (k ω, f ω))
        = μ.map (Prod.map Prod.fst id ∘ fun ω => ((k ω, g ω), f ω)) := rfl
      _ = (μ.map (fun ω => (k ω, g ω)) ⊗ₘ η.prodMkRight β).map (Prod.map Prod.fst id) := h1
      _ = (μ.map (fun ω => (k ω, g ω))).map Prod.fst ⊗ₘ η := map_compProd_left _ measurable_fst η
      _ = μ.map k ⊗ₘ η := by rw [Measure.map_map measurable_fst hkg]; rfl
  have hae : condDistrib f k μ =ᵐ[μ.map k] η :=
    condDistrib_ae_eq_of_measure_eq_compProd hk.aemeasurable hf.aemeasurable hmarg
  rw [condIndepFun_iff_map_eq hf hg hk, h]
  refine Measure.compProd_congr ?_
  have hfst : (μ.map (fun ω => (k ω, g ω))).map Prod.fst = μ.map k := by
    rw [Measure.map_map measurable_fst hkg]; rfl
  rw [← hfst] at hae
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with p hp
  exact hp.symm

variable [StandardBorelSpace δ] [Nonempty δ] {u : Ω → δ}

-- Weak union.
private lemma condIndepFun_weakUnion (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hk : Measurable k) (h : (fun ω => (g ω, u ω)) ⟂ᵢ[k, hk; μ] f) :
    g ⟂ᵢ[fun ω => (k ω, u ω), hk.prodMk hu; μ] f := by
  rw [condIndepFun_iff_map_eq hf (hg.prodMk hu) hk] at h
  refine condIndepFun_of_map_eq hf hg (hk.prodMk hu) ((condDistrib f k μ).prodMkRight δ) ?_
  have hr : Measurable (fun p : γ × (β × δ) => ((p.1, p.2.2), p.2.1)) := by fun_prop
  have e1 : μ.map (fun ω => (((k ω, u ω), g ω), f ω)) =
      (μ.map (fun ω => ((k ω, (g ω, u ω)), f ω))).map
        (Prod.map (fun p : γ × (β × δ) => ((p.1, p.2.2), p.2.1)) id) := by
    rw [Measure.map_map (hr.prodMap measurable_id) (by fun_prop)]; rfl
  have e2 : μ.map (fun ω => ((k ω, u ω), g ω)) =
      (μ.map (fun ω => (k ω, (g ω, u ω)))).map (fun p : γ × (β × δ) => ((p.1, p.2.2), p.2.1)) := by
    rw [Measure.map_map hr (by fun_prop)]; rfl
  rw [e1, e2, h, ← map_compProd_left _ hr]
  rfl

-- Contraction.
private lemma condIndepFun_contraction (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hk : Measurable k) (h₁ : g ⟂ᵢ[fun ω => (k ω, u ω), hk.prodMk hu; μ] f)
    (h₂ : u ⟂ᵢ[k, hk; μ] f) : (fun ω => (g ω, u ω)) ⟂ᵢ[k, hk; μ] f := by
  have hku : Measurable (fun ω => (k ω, u ω)) := hk.prodMk hu
  rw [condIndepFun_iff_map_eq hf hg hku] at h₁
  rw [condIndepFun_iff_map_eq hf hu hk] at h₂
  have hae : condDistrib f (fun ω => (k ω, u ω)) μ =ᵐ[μ.map (fun ω => (k ω, u ω))]
      (condDistrib f k μ).prodMkRight δ :=
    condDistrib_ae_eq_of_measure_eq_compProd hku.aemeasurable hf.aemeasurable h₂
  have h₁' : μ.map (fun ω => (((k ω, u ω), g ω), f ω)) = μ.map (fun ω => ((k ω, u ω), g ω)) ⊗ₘ
      ((condDistrib f k μ).prodMkRight δ).prodMkRight β := by
    rw [h₁]
    refine Measure.compProd_congr ?_
    have hfst : (μ.map (fun ω => ((k ω, u ω), g ω))).map Prod.fst =
        μ.map (fun ω => (k ω, u ω)) := by
      rw [Measure.map_map measurable_fst (hku.prodMk hg)]; rfl
    rw [← hfst] at hae
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with p hp
    exact hp
  refine condIndepFun_of_map_eq hf (hg.prodMk hu) hk (condDistrib f k μ) ?_
  have hr : Measurable (fun p : (γ × δ) × β => (p.1.1, (p.2, p.1.2))) := by fun_prop
  have e1 : μ.map (fun ω => ((k ω, (g ω, u ω)), f ω)) =
      (μ.map (fun ω => (((k ω, u ω), g ω), f ω))).map
        (Prod.map (fun p : (γ × δ) × β => (p.1.1, (p.2, p.1.2))) id) := by
    rw [Measure.map_map (hr.prodMap measurable_id) (by fun_prop)]; rfl
  have e2 : μ.map (fun ω => (k ω, (g ω, u ω))) =
      (μ.map (fun ω => ((k ω, u ω), g ω))).map (fun p : (γ × δ) × β => (p.1.1, (p.2, p.1.2))) := by
    rw [Measure.map_map hr (by fun_prop)]; rfl
  rw [e1, e2, h₁', ← map_compProd_left _ hr]
  rfl

end Generic


section Comap

variable {Ω : Type*}

private lemma comap_eq_of_comp {γ₁ γ₂ : Type*} [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {k₁ : Ω → γ₁} {k₂ : Ω → γ₂} {φ : γ₂ → γ₁} {ψ : γ₁ → γ₂} (hφ : Measurable φ)
    (hψ : Measurable ψ) (h₁ : k₁ = φ ∘ k₂) (h₂ : k₂ = ψ ∘ k₁) :
    MeasurableSpace.comap k₁ ‹_› = MeasurableSpace.comap k₂ ‹_› := by
  apply le_antisymm
  · rw [h₁, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ.comap_le
  · rw [h₂, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hψ.comap_le

end Comap

section Trivial

variable {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → α} {g : Ω → β}

private lemma condIndepFun_congr_sigma (m₁ m₂ : MeasurableSpace Ω) (h : m₁ = m₂)
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) :
    CondIndepFun m₁ h₁ f g μ ↔ CondIndepFun m₂ h₂ f g μ := by
  subst h; rfl

-- Conditioning on a variable with values in a subsingleton is no conditioning.
private lemma condIndepFun_iff_indepFun_of_subsingleton [Subsingleton γ] {k : Ω → γ}
    (hk : Measurable k) (hf : Measurable f) (hg : Measurable g) :
    f ⟂ᵢ[k, hk; μ] g ↔ IndepFun f g μ := by
  have hbot : MeasurableSpace.comap k ‹MeasurableSpace γ› = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro s ⟨t, -, rfl⟩
    rcases t.eq_empty_or_nonempty with ht | ⟨c, hc⟩
    · simp [ht]
    · have : t = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim c x ▸ hc
      simp [this]
  rw [condIndepFun_congr_sigma _ _ hbot _ bot_le,
    condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg,
    indepFun_iff_measure_inter_preimage_eq_mul]
  refine forall₄_congr fun s t hs ht => ?_
  simp only [condExp_bot, integral_indicator_const _ ((hf hs).inter (hg ht)),
    integral_indicator_const _ (hf hs), integral_indicator_const _ (hg ht), smul_eq_mul, mul_one,
    Filter.EventuallyEq, Filter.eventually_const, measureReal_def]
  rw [← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]

end Trivial

section Block

variable {V : Type*} [DecidableEq V] {E : V → Type*} [∀ i, MeasurableSpace (E i)]

-- The values on `B ∪ U`, from the values on `B` and on `U`.
private def joinFn (B U : Finset V) (p : (∀ i : B, E i) × ∀ i : U, E i) :
    ∀ i : (B ∪ U : Finset V), E i := fun i =>
  if h : i.1 ∈ B then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left h⟩

private lemma measurable_joinFn (B U : Finset V) : Measurable (joinFn (E := E) B U) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold joinFn
  split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

omit [∀ i, MeasurableSpace (E i)] in
private lemma joinFn_restrict (B U : Finset V) :
    joinFn B U ∘ (fun x : ∀ i, E i => (B.restrict x, U.restrict x)) = (B ∪ U).restrict := by
  funext x i
  simp only [Function.comp_apply, joinFn]
  split_ifs <;> rfl

omit [∀ i, MeasurableSpace (E i)] in
private lemma split_restrict (B U : Finset V) :
    (fun p : ∀ i : (B ∪ U : Finset V), E i =>
      (Finset.restrict₂ Finset.subset_union_left p, Finset.restrict₂ Finset.subset_union_right p)) ∘
      (B ∪ U).restrict = fun x : ∀ i, E i => (B.restrict x, U.restrict x) := rfl

private lemma measurable_split (B U : Finset V) :
    Measurable (fun p : ∀ i : (B ∪ U : Finset V), E i =>
      (Finset.restrict₂ Finset.subset_union_left p,
        Finset.restrict₂ Finset.subset_union_right p)) :=
  (Finset.measurable_restrict₂ _).prodMk (Finset.measurable_restrict₂ _)

private lemma comap_restrict_union (B U : Finset V) :
    MeasurableSpace.comap (B ∪ U).restrict
        (inferInstance : MeasurableSpace (∀ i : (B ∪ U : Finset V), E i)) =
      MeasurableSpace.comap (fun x : ∀ i, E i => (B.restrict x, U.restrict x)) inferInstance :=
  comap_eq_of_comp (measurable_joinFn B U) (measurable_split B U) (joinFn_restrict B U).symm
    (split_restrict B U).symm

variable [Fintype V] [∀ i, StandardBorelSpace (E i)] (μ : Measure (∀ i, E i))
  [IsProbabilityMeasure μ]

private lemma blockCI_iff (A B S : Finset V) :
    BlockCI μ A B S ↔ A.restrict ⟂ᵢ[S.restrict, S.measurable_restrict; μ] B.restrict := by
  unfold BlockCI
  split_ifs with hS
  · subst hS
    exact (condIndepFun_iff_indepFun_of_subsingleton (Finset.measurable_restrict _)
      A.measurable_restrict B.measurable_restrict).symm
  · rfl

end Block

section Nonempty

variable {V : Type*} {E : V → Type*} [∀ i, MeasurableSpace (E i)]

private lemma nonempty_coord (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (i : V) :
    Nonempty (E i) :=
  have := nonempty_of_isProbabilityMeasure μ
  ⟨Classical.arbitrary (∀ i, E i) i⟩

end Nonempty

section BlockGraphoid

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  {μ : Measure (∀ i, E i)} [IsProbabilityMeasure μ]

private lemma blockCI_symm {A B S : Finset V} (h : BlockCI μ A B S) : BlockCI μ B A S := by
  rw [blockCI_iff] at h ⊢
  exact h.symm

private lemma blockCI_mono {A B S A' B' : Finset V} (h : BlockCI μ A B S) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : BlockCI μ A' B' S := by
  rw [blockCI_iff] at h ⊢
  have := h.comp (Finset.measurable_restrict₂ hA) (Finset.measurable_restrict₂ hB)
  rwa [Finset.restrict₂_comp_restrict, Finset.restrict₂_comp_restrict] at this

private lemma blockCI_empty_right (A S : Finset V) : BlockCI μ A ∅ S := by
  rw [blockCI_iff]
  have he : (∅ : Finset V).restrict (π := E) = fun _ i => absurd i.2 (Finset.notMem_empty _) := by
    funext x i
    exact absurd i.2 (Finset.notMem_empty _)
  rw [he]
  exact condIndepFun_const_right _ _

private lemma blockCI_weakUnion {A B U S : Finset V} (h : BlockCI μ A (B ∪ U) S) :
    BlockCI μ A B (S ∪ U) := by
  have := nonempty_coord μ
  rw [blockCI_iff] at h ⊢
  have h1 : (fun x => (B.restrict x, U.restrict x)) ⟂ᵢ[S.restrict, S.measurable_restrict; μ]
      A.restrict := h.symm.comp (measurable_split B U) measurable_id
  have h2 := condIndepFun_weakUnion A.measurable_restrict B.measurable_restrict
    U.measurable_restrict S.measurable_restrict h1
  exact (condIndepFun_congr_sigma _ _ (comap_restrict_union S U) _ _).2 h2.symm

private lemma blockCI_contraction {A B U S : Finset V} (h₁ : BlockCI μ A B (S ∪ U))
    (h₂ : BlockCI μ A U S) : BlockCI μ A (B ∪ U) S := by
  have := nonempty_coord μ
  rw [blockCI_iff] at h₁ h₂ ⊢
  have h₁' : B.restrict ⟂ᵢ[fun x => (S.restrict x, U.restrict x),
      S.measurable_restrict.prodMk U.measurable_restrict; μ] A.restrict :=
    (condIndepFun_congr_sigma _ _ (comap_restrict_union S U) _ _).1 h₁.symm
  have h3 := condIndepFun_contraction A.measurable_restrict B.measurable_restrict
    U.measurable_restrict S.measurable_restrict h₁' h₂.symm
  have := h3.symm.comp measurable_id (measurable_joinFn B U)
  rwa [joinFn_restrict] at this

-- Composition over the singletons of a block, with the empty context.
private lemma blockCI_of_forall_singleton (hc : IsCWT μ) {A T : Finset V} (hAT : Disjoint A T)
    (h : ∀ j ∈ T, BlockCI μ A {j} ∅) : BlockCI μ A T ∅ := by
  induction T using Finset.induction_on with
  | empty => exact blockCI_empty_right A ∅
  | insert j T hjT ih =>
      have hAj : Disjoint A {j} :=
        Finset.disjoint_singleton_right.2 fun hj => Finset.disjoint_left.1 hAT hj
          (Finset.mem_insert_self _ _)
      have hAT' : Disjoint A T := hAT.mono_right (Finset.subset_insert _ _)
      rw [Finset.insert_eq]
      exact hc.composition A {j} T ∅ hAj hAT' (Finset.disjoint_empty_right _)
        (Finset.disjoint_singleton_left.2 hjT) (Finset.disjoint_empty_right _)
        (Finset.disjoint_empty_right _) (h j (Finset.mem_insert_self _ _))
        (ih hAT' fun i hi => h i (Finset.mem_insert_of_mem hi))

end BlockGraphoid

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  {μ : Measure (∀ i, E i)} [IsProbabilityMeasure μ]

-- (→): a predictor that is not reachable is independent of the response in every context.
private lemma blockCI_of_not_reachable (hc : IsCWT μ) {y k : V}
    (hk : ¬ Relation.ReflTransGen (MarginalEdge μ) y k) (S : Finset V) : BlockCI μ {y} {k} S := by
  classical
  set R : Finset V := Finset.univ.filter fun v => Relation.ReflTransGen (MarginalEdge μ) y v
    with hR
  set U : Finset V := Finset.univ.filter fun v => ¬ Relation.ReflTransGen (MarginalEdge μ) y v
    with hU
  have hRU : Disjoint R U := Finset.disjoint_filter.2 fun _ _ h₁ h₂ => h₂ h₁
  have hpair : ∀ i ∈ R, ∀ j ∈ U, BlockCI μ {i} {j} ∅ := by
    intro i hi j hj
    by_contra hdep
    have hji : j ≠ i := fun e => Finset.disjoint_left.1 hRU hi (e ▸ hj)
    exact (Finset.mem_filter.1 hj).2 ((Finset.mem_filter.1 hi).2.tail ⟨hji, hdep⟩)
  have hUR : BlockCI μ U R ∅ := by
    refine blockCI_of_forall_singleton hc hRU.symm fun i hi => blockCI_symm ?_
    exact blockCI_of_forall_singleton hc
      (Finset.disjoint_singleton_left.2 fun h => Finset.disjoint_left.1 hRU hi h)
      fun j hj => hpair i hi j hj
  have hyR : y ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hkU : k ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  have h1 : BlockCI μ (insert k (S ∩ U)) (insert y (S ∩ R)) ∅ :=
    blockCI_mono hUR (Finset.insert_subset hkU Finset.inter_subset_right)
      (Finset.insert_subset hyR Finset.inter_subset_right)
  rw [Finset.insert_eq y] at h1
  have h2 := blockCI_symm (blockCI_weakUnion h1)
  rw [Finset.insert_eq k] at h2
  have h3 := blockCI_weakUnion h2
  have hS : ∅ ∪ S ∩ R ∪ S ∩ U = S := by
    ext v
    by_cases hv : Relation.ReflTransGen (MarginalEdge μ) y v <;> simp [R, U, hv]
  rwa [hS] at h3

-- The vertices within `n` marginal edges of `y`.
private noncomputable def ball (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (y : V) :
    ℕ → Finset V
  | 0 => {y}
  | n + 1 => ball μ y n ∪ @Finset.filter V (fun v => ∃ w ∈ ball μ y n, MarginalEdge μ w v)
      (Classical.decPred _) Finset.univ

private lemma ball_mono (y : V) {n m : ℕ} (h : n ≤ m) : ball μ y n ⊆ ball μ y m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma mem_ball_succ {y v : V} {n : ℕ} :
    v ∈ ball μ y (n + 1) ↔ v ∈ ball μ y n ∨ ∃ w ∈ ball μ y n, MarginalEdge μ w v := by
  classical
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma exists_mem_ball {y k : V} (h : Relation.ReflTransGen (MarginalEdge μ) y k) :
    ∃ n, k ∈ ball μ y n := by
  induction h with
  | refl => exact ⟨0, Finset.mem_singleton_self _⟩
  | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, mem_ball_succ.2 (Or.inr ⟨_, hn, hbc⟩)⟩

-- (←), on the shells of the balls.
private lemma exists_dependent_context (hc : IsCWT μ) (y : V) : ∀ (n : ℕ) (v : V),
    v ∈ ball μ y (n + 1) → v ∉ ball μ y n →
      ∃ S ⊆ ball μ y n, y ∉ S ∧ ¬ BlockCI μ {y} {v} S := by
  intro n
  induction n with
  | zero =>
      intro v hv hv0
      obtain ⟨w, hw, hwv⟩ := (mem_ball_succ.1 hv).resolve_left hv0
      rw [show w = y from Finset.mem_singleton.1 hw] at hwv
      exact ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, hwv.2⟩
  | succ n ih =>
      intro v hv hvn
      obtain ⟨w, hw, hwv⟩ := (mem_ball_succ.1 hv).resolve_left hvn
      have hwn : w ∉ ball μ y n := fun h => hvn (mem_ball_succ.2 (Or.inr ⟨w, h, hwv⟩))
      obtain ⟨T, hT, hyT, hdep⟩ := ih w hw hwn
      have hy0 : ∀ m, y ∈ ball μ y m := fun m =>
        ball_mono y (Nat.zero_le m) (Finset.mem_singleton_self y)
      have hvy : v ≠ y := fun e => hvn (e ▸ hy0 _)
      have hwy : w ≠ y := fun e => hwn (e ▸ hy0 _)
      have hwv' : w ≠ v := fun e => hvn (e ▸ hw)
      have hvT : v ∉ T := fun h => hvn (ball_mono y (Nat.le_succ n) (hT h))
      have hwT : w ∉ T := fun h => hwn (hT h)
      -- `v` is marginally independent of the context `T`, which lies in the smaller ball.
      have hvT' : BlockCI μ {v} T ∅ := by
        refine blockCI_of_forall_singleton hc (Finset.disjoint_singleton_left.2 hvT)
          fun s hs => ?_
        by_contra hdep'
        have hvs : v ≠ s := fun e => hvT (e ▸ hs)
        exact hvn (mem_ball_succ.2 (Or.inr ⟨s, hT hs, hvs, fun h => hdep' (blockCI_symm h)⟩))
      -- so `w` and `v` stay dependent given `T`
      have hwvT : ¬ BlockCI μ {w} {v} T := by
        intro h
        have h1 : BlockCI μ {v} {w} (∅ ∪ T) := by
          rw [Finset.empty_union]; exact blockCI_symm h
        exact hwv.2 (blockCI_symm (blockCI_mono (blockCI_contraction h1 hvT') le_rfl
          Finset.subset_union_left))
      by_cases h₁ : BlockCI μ {y} {v} T
      · by_cases h₂ : BlockCI μ {y} {v} (insert w T)
        · exfalso
          rcases hc.weakTransitivity {y} {v} T w
            (Finset.disjoint_singleton.2 hvy.symm) (Finset.disjoint_singleton_left.2 hyT)
            (Finset.disjoint_singleton_left.2 hvT) (by simpa using hwy)
            (by simpa using hwv') hwT h₁ h₂ with h | h
          · exact hdep h
          · exact hwvT h
        · refine ⟨insert w T, Finset.insert_subset hw
            (hT.trans (ball_mono y (Nat.le_succ n))), ?_, h₂⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨hwy.symm, hyT⟩
      · exact ⟨T, hT.trans (ball_mono y (Nat.le_succ n)), hyT, h₁⟩

end Main

section Theorem

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]

/-- For a PCWT joint law, a predictor is conditionally relevant in some context exactly when
it is reachable from the response through pairwise *unconditional* dependencies (Theorem 1 of
Nilsson, Peña, Björkegren and Tegnér, *Detecting multivariate differentially expressed genes*).
This is not a criterion for necessity in a minimal predictor. -/
theorem relevant_iff_marginal_path (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (ν : ∀ i, Measure (E i)) [∀ i, SigmaFinite (ν i)] (h : IsPCWT μ ν) (y k : V) :
    Relevant μ y k ↔ k ≠ y ∧ Relation.ReflTransGen (MarginalEdge μ) y k := by
  obtain ⟨-, -, hc⟩ := h
  constructor
  · rintro ⟨hky, S, -, -, hdep⟩
    exact ⟨hky, by_contra fun hk => hdep (blockCI_of_not_reachable hc hk S)⟩
  · rintro ⟨hky, hr⟩
    have hex := exists_mem_ball (μ := μ) hr
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hky ?_
      have := Nat.find_spec hex
      rw [h0] at this
      exact Finset.mem_singleton.1 this
    have hk1 : k ∈ ball μ y (n + 1) := hn ▸ Nat.find_spec hex
    have hk0 : k ∉ ball μ y n := Nat.find_min hex (by omega)
    obtain ⟨S, hS, hyS, hdep⟩ := exists_dependent_context hc y n k hk1 hk0
    exact ⟨hky, S, hyS, fun h => hk0 (hS h), hdep⟩

end Theorem

end MathlibExt.Probability.RecursiveIndependence
