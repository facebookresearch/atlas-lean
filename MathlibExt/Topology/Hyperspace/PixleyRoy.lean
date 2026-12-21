/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic

/-! # Compact subspaces of the Pixley–Roy hyperspace -/

public noncomputable section

open Set Function TopologicalSpace Topology Filter

namespace PixleyRoy

variable {X : Type*} [TopologicalSpace X]

local notation "box(" F "," U ")" =>
  Set.ofPred (fun G : Finset _ ↦ And (LE.le F G) (LE.le (G : Set _) U))
local notation "pack(" F ")" =>
  Compacts.mk (F : Set X) (Set.Finite.isCompact (Finset.finite_toSet F))

/-- **Pixley–Roy topology on finite subsets.**

A neighborhood basis at a finite set $F$ consists of the families of finite sets $G$ with
$F\subseteq G\subseteq U$, for $U$ open and containing $F$. We allow the empty finite set;
it is isolated, and deleting it gives the nonempty convention.

Source: A. Bella and S. Spadaro, [*On some questions on selectively highly divergent
spaces*](https://arxiv.org/pdf/2309.11954v3), arXiv:2309.11954v3 (2023), p. 5, immediately before
Theorem 2.6, for the Pixley–Roy basic neighborhoods. -/
@[expose, instance_reducible]
def topology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Finset X) where
  IsOpen s := ∀ F ∈ s, ∃ U : Set X, IsOpen U ∧ ↑F ⊆ U ∧ box(F,U) ⊆ s
  isOpen_univ := fun _ _ ↦ ⟨univ,isOpen_univ,subset_univ _,subset_univ _⟩
  isOpen_inter := by
    intro s t hs ht F hF; obtain ⟨U,hu,hU,h₁⟩ := hs F hF.1; obtain ⟨V,hv,hV,h₂⟩ := ht F hF.2
    exact ⟨U ∩ V,hu.inter hv,subset_inter hU hV,fun _ ⟨incl,sub⟩ ↦
      ⟨h₁ ⟨incl,sub.trans inter_subset_left⟩,h₂ ⟨incl,sub.trans inter_subset_right⟩⟩⟩
  isOpen_sUnion := by
    rintro S hS F ⟨s,hs,hF⟩; obtain ⟨U,hu,hU,h⟩ := hS s hs F hF
    exact ⟨U,hu,hU,h.trans (subset_sUnion_of_mem hs)⟩

attribute [local instance] topology

private lemma box_open (F : Finset X) {U : Set X} (hu : IsOpen U) : IsOpen box(F,U) :=
  fun _ ⟨hFG,hGU⟩ ↦ ⟨U,hu,hGU,fun _ ⟨hi,hs⟩ ↦ ⟨hFG.trans hi,hs⟩⟩

/-- **Neighborhood test at a finite set in the Pixley–Roy topology.**

A family is a neighborhood of $F$ exactly when it contains every finite extension of $F$
staying inside some open neighborhood of $F$ in the base space.

Source: A. Bella and S. Spadaro, [*On some questions on selectively highly divergent
spaces*](https://arxiv.org/pdf/2309.11954v3), arXiv:2309.11954v3 (2023), p. 5, just before Theorem
2.6. -/
theorem neighborhood (F : Finset X) (s : Set (Finset X)) : s ∈ 𝓝 F ↔
    ∃ U : Set X, IsOpen U ∧ ↑F ⊆ U ∧ box(F,U) ⊆ s := by
  constructor
  · intro h; obtain ⟨t,ht,op,mem⟩ := mem_nhds_iff.mp h; obtain ⟨U,hU,incl,sub⟩ := op F mem
    exact ⟨U,hU,incl,sub.trans ht⟩
  · rintro ⟨U,hU,incl,sub⟩; exact mem_of_superset ((box_open F hU).mem_nhds ⟨le_rfl,incl⟩) sub

private lemma occ_open (x : X) : IsOpen {F : Finset X | x ∈ F} :=
  fun _ hx ↦ ⟨univ,isOpen_univ,subset_univ _,fun _ h ↦ h.1 hx⟩

private lemma pack_cont : Continuous (fun F : Finset X ↦ pack(F)) := by
  let := TopologicalSpace.vietoris X
  apply Compacts.isEmbedding_coe.continuous_iff.mpr; apply vietoris.continuous_iff.mpr
  constructor
  · intro U hu F hF; exact ⟨U,hu,hF,fun _ h ↦ h.2⟩
  · intro K hK; apply isOpen_compl_iff.mp; intro F hF
    obtain ⟨x,hx,hk⟩ := not_subset.mp hF
    exact ⟨univ,isOpen_univ,subset_univ _,fun _ h sub ↦ hk (sub (h.1 hx))⟩

private lemma into {Z : Type*} [TopologicalSpace Z] (g : Z → Finset X)
    (c : Continuous (fun z ↦ pack(g z))) (occ : ∀ x, IsOpen {z | x ∈ g z}) : Continuous g := by
  apply continuous_iff_continuousAt.mpr; intro z; apply tendsto_def.mpr; intro s hs
  obtain ⟨U,hu,hU,sub⟩ := (neighborhood _ _).mp hs
  let V := ⋂ x ∈ (g z : Set X), {w | x ∈ g w}
  have hv : IsOpen V := (g z).finite_toSet.isOpen_biInter (fun x _ ↦ occ x)
  have hw := (Compacts.isOpen_subsets_of_isOpen hu).preimage c
  exact mem_of_superset ((hv.inter hw).mem_nhds (x := z) ⟨mem_iInter₂.mpr (fun _ h ↦ h),hU⟩)
    fun _ h ↦ sub ⟨fun x hx ↦ mem_iInter₂.mp h.1 x hx,h.2⟩

/-- **Vietoris criterion for compactness in the Pixley–Roy topology.**

Over a Hausdorff space a family of finite sets is Pixley–Roy compact exactly when its image
in the compact Vietoris hyperspace is compact and, within that image, the sets containing
each specified point form a relatively open subfamily. The Vietoris hyperspace includes the
empty set, as does the Pixley–Roy space here.

Source: Comparison derived here from the Pixley–Roy basic neighborhoods in A. Bella and S. Spadaro,
[*On some questions on selectively highly divergent spaces*](https://arxiv.org/pdf/2309.11954v3),
arXiv:2309.11954v3 (2023), p. 5, before Theorem 2.6. -/
theorem compact_iff [T2Space X] (K : Set (Finset X)) : IsCompact K ↔
    let A := (fun F : Finset X ↦ pack(F)) '' K
    IsCompact A ∧ ∀ x : X, IsOpen {C : A | x ∈ C.val} := by
  let A := (fun F : Finset X ↦ pack(F)) '' K
  let e : K ≃ A := Equiv.Set.image _ _ (fun _ _ h ↦ Finset.coe_injective
    (congrArg (fun C : Compacts X ↦ (C : Set X)) h))
  have c : Continuous e := (pack_cont.comp continuous_subtype_val).subtype_mk _
  have inv (a : A) : pack((e.symm a).val) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  constructor
  · intro hk; have : CompactSpace K := isCompact_iff_compactSpace.mp hk
    let E := c.homeoOfEquivCompactToT2 (f := e)
    refine ⟨hk.image pack_cont,fun x ↦ ?_⟩
    have hp := ((occ_open x).preimage continuous_subtype_val).preimage E.symm.continuous
    convert hp using 1; ext a; change x ∈ a.val ↔ x ∈ pack((e.symm a).val); rw [inv]
  · rintro ⟨ha,ho⟩; have : CompactSpace A := isCompact_iff_compactSpace.mp ha
    have ce : Continuous (fun a : A ↦ (e.symm a).val) := into _ (by
      simpa only [inv] using (continuous_subtype_val : Continuous (Subtype.val : A → Compacts X)))
      (fun x ↦ by
        convert ho x using 1; ext a; change x ∈ (pack((e.symm a).val)) ↔ x ∈ a.val; rw [inv])
    exact isCompact_iff_compactSpace.mpr (e.symm.surjective.compactSpace (ce.subtype_mk _))

private lemma upper_closed [T1Space X] (F : Finset X) : IsClosed {G : Finset X | F ⊆ G} := by
  apply isOpen_compl_iff.mp; intro G hG
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp hG
  exact ⟨{x}ᶜ,isOpen_compl_singleton,fun y hy eq ↦ hn (eq ▸ hy),fun _ h sub ↦ h.2 (sub hx) rfl⟩

private lemma wf [T1Space X] {K : Set (Finset X)} (hk : IsCompact K) :
    WellFounded (fun A B : K ↦ B.val ⊂ A.val) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr; constructor; rintro ⟨s,hs⟩
  have m : StrictMono (fun n ↦ (s n).val) := strictMono_nat_of_lt_succ hs
  have hits : ∃ G ∈ K, ∀ n, (s n).val ⊆ G := by
    by_contra! no
    obtain ⟨n,hn⟩ := hk.elim_directed_family_closed (fun n ↦ {G : Finset X | (s n).val ⊆ G})
      (fun n ↦ upper_closed _) (disjoint_left.mpr (fun G hG hh ↦ by
        obtain ⟨n,hn⟩ := no G hG; exact hn (mem_iInter.mp hh n))) (fun i j ↦
          ⟨max i j,fun _ h ↦ (m.monotone (le_max_left ..)).trans h,
            fun _ h ↦ (m.monotone (le_max_right ..)).trans h⟩)
    exact disjoint_left.mp hn (s n).prop (Finset.Subset.refl _)
  obtain ⟨G,_,h⟩ := hits
  have sm : StrictMono (fun n ↦ (s n).val.card) := fun _ _ lt ↦ Finset.card_lt_card (m lt)
  have lo : G.card+1 ≤ (s (G.card+1)).val.card := sm.id_le _
  have hi := Finset.card_le_card (h (G.card+1)); omega

/-- **Compact Pixley–Roy families over a T₁ space are scattered.**

In any nonempty subfamily of a compact Pixley–Roy family over a $T_1$ space there is a
member $F$ maximal for inclusion. The open neighborhood consisting of all extensions of
$F$ isolates it in that subfamily. The subfamily need not itself be compact or closed.

Source: Derived here from the Pixley–Roy neighborhoods in A. Bella and S. Spadaro, [*On some
questions on selectively highly divergent spaces*](https://arxiv.org/pdf/2309.11954v3),
arXiv:2309.11954v3 (2023), p. 5, before Theorem 2.6. -/
theorem scattered [T1Space X] {K : Set (Finset X)} (hk : IsCompact K) {S : Set (Finset X)}
    (sub : S ⊆ K) (hs : S.Nonempty) : ∃ F ∈ S, {G ∈ S | F ⊆ G} = {F} ∧
      IsOpen {G : Finset X | F ⊆ G} := by
  obtain ⟨A,hA,hm⟩ := (wf hk).has_min {z : K | z.val ∈ S} (by
    obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,sub hx⟩,hx⟩)
  refine ⟨A.val,hA,?_,fun _ h ↦ ⟨univ,isOpen_univ,subset_univ _,fun _ e ↦ h.trans e.1⟩⟩
  ext G; constructor
  · rintro ⟨hG,le⟩; exact (le.eq_of_not_lt (fun lt ↦ hm (⟨G,sub hG⟩ : K) hG lt)).symm
  · rintro rfl; exact ⟨hA,le_rfl⟩

/-- **Compact Pixley–Roy families over metrizable spaces are countable.**

If the base is metrizable, every compact family of finite subsets in its Pixley–Roy
topology is countable. No separability of the base is assumed.

Source: Countability consequence derived here from scatteredness and the Cantor–Bendixson
theorem. For the hyperspace convention see A. Bella and S. Spadaro, [*On some questions on
selectively highly divergent spaces*](https://arxiv.org/pdf/2309.11954v3), arXiv:2309.11954v3
(2023), p. 5. -/
theorem countable [MetrizableSpace X] {K : Set (Finset X)} (hk : IsCompact K) : K.Countable := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let A := (fun F : Finset X ↦ pack(F)) '' K
  let e : K ≃ A := Equiv.Set.image _ _ (fun _ _ h ↦ Finset.coe_injective
    (congrArg (fun C : Compacts X ↦ (C : Set X)) h))
  have c : Continuous e := (pack_cont.comp continuous_subtype_val).subtype_mk _
  let E := c.homeoOfEquivCompactToT2 (f := e)
  have : MetrizableSpace K := E.isEmbedding.metrizableSpace
  have : SecondCountableTopology K := by
    let := TopologicalSpace.metrizableSpaceMetric K; infer_instance
  by_contra h
  have hunc : ¬ (univ : Set K).Countable := fun hc ↦ h (countable_univ_iff.mp hc).to_set
  obtain ⟨P,hP,non,_⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable isClosed_univ hunc
  obtain ⟨F,⟨a,ha,rfl⟩,eq,op⟩ := scattered hk (S := Subtype.val '' P)
    (fun _ ⟨z,_,he⟩ ↦ he ▸ z.prop) (non.image _)
  obtain ⟨b,⟨hb,hm⟩,ne⟩ := (accPt_iff_nhds.mp (hP.2 a ha)) _
    ((op.preimage continuous_subtype_val).mem_nhds (x := a) (Finset.Subset.refl _))
  apply ne; apply Subtype.ext
  have mem : b.val ∈ {G ∈ Subtype.val '' P | a.val ⊆ G} := ⟨mem_image_of_mem _ hm,hb⟩
  rwa [eq] at mem

end PixleyRoy
