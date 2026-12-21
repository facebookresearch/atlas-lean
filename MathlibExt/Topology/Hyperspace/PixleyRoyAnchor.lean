/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.PixleyRoy
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Data.Finset.Option
import Mathlib.Tactic

/-! # The slice through infinity and hereditary compact families -/

public noncomputable section

open Set Function Filter TopologicalSpace Topology OnePoint
open scoped OnePoint

namespace PixleyRoy

attribute [local instance] topology
variable {D : Type*}
local notation "A" => {F : Finset (OnePoint D) // (∞ : OnePoint D) ∈ F}
local notation "C" => {u : D → Bool // Set.Finite (Set.preimage u (singleton true : Set Bool))}
local notation "add∞(" s ")" => (Finset.insertNone s : Finset (OnePoint D))

private def readBits (F : A) : C := ⟨((Finset.eraseNone F.val : Finset D) : Set D).boolIndicator,by
  rw [preimage_boolIndicator_true]; exact Finset.finite_toSet _⟩

private def writeBits (u : C) : A := ⟨add∞(u.prop.toFinset),Finset.none_mem_insertNone⟩

private lemma read_true (F : A) (d : D) : (readBits F).val d = true ↔ (d : OnePoint D) ∈ F.val :=
  ((↑(Finset.eraseNone F.val) : Set D).mem_iff_boolIndicator d).symm.trans Finset.mem_eraseNone

private lemma write_mem (u : C) (d : D) : (d : OnePoint D) ∈ (writeBits u).val ↔ u.val d = true :=
  Finset.some_mem_insertNone.trans u.prop.mem_toFinset

variable [TopologicalSpace D] [DiscreteTopology D]

private lemma write_cont : Continuous (writeBits (D := D)) := by
  classical
  apply Continuous.subtype_mk; apply continuous_iff_continuousAt.mpr; intro u
  apply tendsto_def.mpr; intro S hS
  obtain ⟨U,op,inc,sub⟩ := (neighborhood (X := OnePoint D) (writeBits u).val S).mp hS
  let bad := ((↑) ⁻¹' U : Set D)ᶜ
  have badfin : bad.Finite :=
    ((OnePoint.isOpen_iff_of_mem (inc (writeBits u).prop)).mp op).2.finite_of_discrete
  let J := u.prop.toFinset ∪ badfin.toFinset
  have eqset : IsOpen {v : C | ∀ d ∈ J, v.val d = u.val d} := by
    simp_rw [Set.ofPred_forall]; apply J.finite_toSet.isOpen_biInter; intro d _
    change IsOpen ((fun w : C ↦ w.val d) ⁻¹' {u.val d})
    exact (isOpen_discrete _).preimage ((continuous_apply d).comp continuous_subtype_val)
  apply mem_of_superset (eqset.mem_nhds (x := u) (fun _ _ ↦ rfl)); intro v hv; apply sub
  constructor
  · intro z hz; induction z using OnePoint.rec with
    | infty => exact (writeBits v).prop
    | coe d =>
      have h := (write_mem u d).mp hz
      apply (write_mem v d).mpr
      exact (hv d (Finset.mem_union_left _ (u.prop.mem_toFinset.mpr h))).trans h
  · intro z hz; induction z using OnePoint.rec with
    | infty => exact inc (writeBits u).prop
    | coe d =>
      by_contra hn
      have hd : d ∈ bad := hn
      have hu : u.val d = true  :=
        (hv d (Finset.mem_union_right _ (badfin.mem_toFinset.mpr hd))).symm.trans
        ((write_mem v d).mp hz)
      exact hn (inc ((write_mem u d).mpr hu))

private lemma read_cont : Continuous (readBits (D := D)) := by
  apply Continuous.subtype_mk; apply continuous_pi; intro d; apply (continuous_bool_rng true).mpr
  have eq : (fun F : A ↦ (readBits F).val d) ⁻¹' {true} = {F | (d : OnePoint D) ∈ F.val} :=
    Set.ext fun F ↦ read_true F d
  change IsClopen ((fun F : A ↦ (readBits F).val d) ⁻¹' {true}); rw [eq]
  change IsClopen (Subtype.val ⁻¹' {F : Finset (OnePoint D) | (d : OnePoint D) ∈ F})
  apply IsClopen.preimage _ continuous_subtype_val; constructor
  · apply isOpen_compl_iff.mp; intro F hn
    exact ⟨{(d : OnePoint D)}ᶜ,isOpen_compl_singleton,fun _ h e ↦ hn (e ▸ h),
      fun _ h hm ↦ h.2 hm rfl⟩
  · intro F hx; exact ⟨univ,isOpen_univ,subset_univ _,fun _ h ↦ h.1 hx⟩

/-- **Finite sets containing infinity are the finite-support Boolean cube.**

In the Pixley–Roy space of the one-point compactification of a discrete set $D$, the slice
of finite sets containing infinity is homeomorphic to the subspace of $2^D$ consisting of
functions with finite support. The coordinate at $d$ is true exactly when $d$ occurs in
the finite set. The point at infinity is retained, even at empty support.

Source: Slice comparison derived here. A. Bella and S. Spadaro, [*On some questions on selectively
highly divergent spaces*](https://arxiv.org/pdf/2309.11954v3), arXiv:2309.11954v3 (2023), p. 5,
describe the Pixley–Roy neighborhoods. C. Brech and C. Piña, [*Banach-Stone-like results for
combinatorial Banach spaces*](https://arxiv.org/pdf/2007.11071v1), arXiv:2007.11071v1 (2020), §1,
Definition 1, p. 3, give the characteristic-function topology on finite families. -/
theorem anchor_model : ∃ e : A ≃ₜ C, ∀ F d, (e F).val d = true ↔ (d : OnePoint D) ∈ F.val := by
  refine ⟨{ toFun := readBits, invFun := writeBits, left_inv := ?_, right_inv := ?_,
            continuous_toFun := read_cont, continuous_invFun := write_cont },read_true⟩
  · intro F; apply Subtype.ext; ext z; induction z using OnePoint.rec with
    | infty => exact iff_of_true (writeBits _).prop F.prop
    | coe d => exact (write_mem _ _).trans (read_true F d)
  · intro u; apply Subtype.ext; funext d; apply Bool.eq_iff_iff.mpr
    exact (read_true _ _).trans (write_mem u d)

omit [TopologicalSpace D] [DiscreteTopology D] in
private lemma cube_closure (H : Set (Finset D)) (her : ∀ {s t}, s ⊆ t → t ∈ H → s ∈ H)
    (u : D → Bool) : u ∈ closure ((fun s : Finset D ↦ (s : Set D).boolIndicator) '' H) ↔
      ∀ s : Finset D, (s : Set D) ⊆ u ⁻¹' {true} → s ∈ H := by
  classical
  constructor
  · intro h s sub; let V := ⋂ d ∈ (s : Set D), {v : D → Bool | v d = true}
    have op : IsOpen V := s.finite_toSet.isOpen_biInter fun d _ ↦
      (isOpen_discrete ({true} : Set Bool)).preimage
        (show Continuous (fun v : D → Bool ↦ v d) from continuous_apply d)
    obtain ⟨_,hv,⟨t,ht,rfl⟩⟩ := mem_closure_iff.mp h V op (mem_iInter₂.mpr (fun d hd ↦ sub hd))
    exact her (fun d hd ↦ ((t : Set D).mem_iff_boolIndicator d).mpr (mem_iInter₂.mp hv d hd)) ht
  · intro all; apply mem_closure_iff.mpr; intro U hu hU
    obtain ⟨J,v,hv,sub⟩ := isOpen_pi_iff.mp hu u hU
    let s := J.filter fun d ↦ u d = true
    have hs : s ∈ H := all s (fun _ hd ↦ (Finset.mem_filter.mp hd).2)
    refine ⟨_,sub ?_,⟨s,hs,rfl⟩⟩; intro d hd
    have eq : (s : Set D).boolIndicator d = u d := by
      apply Bool.eq_iff_iff.mpr; rw [← mem_iff_boolIndicator]; simp [s,show d ∈ J from hd]
    change (s : Set D).boolIndicator d ∈ v d; rw [eq]; exact (hv d hd).2

/-- **Compactness of hereditary families in the slice through infinity.**

Let $H$ be a downward-closed family of finite subsets of a discrete set $D$. Its anchored
copy, consisting of $\{\infty\}\cup F$ for $F\in H$, is Pixley–Roy compact exactly when
every infinite subset of $D$ contains a finite subset outside $H$. The family need not
contain every singleton, or even be nonempty.

Source: Anchored criterion derived here. C. Brech and C. Piña, [*Banach-Stone-like results for
combinatorial Banach spaces*](https://arxiv.org/pdf/2007.11071v1), arXiv:2007.11071v1 (2020), §1,
Definition 1, p. 3, use compact hereditary families in the characteristic-function cube, with an
additional singleton convention not needed here. -/
theorem hereditary_compact (H : Set (Finset D)) (her : ∀ {s t}, s ⊆ t → t ∈ H → s ∈ H) :
    @IsCompact (Finset (OnePoint D)) (topology (OnePoint D)) ((fun s : Finset D ↦ add∞(s)) '' H) ↔
      ∀ B : Set D, B.Infinite → ∃ s : Finset D, ↑s ⊆ B ∧ s ∉ H := by
  classical
  let V := (fun s : Finset D ↦ (s : Set D).boolIndicator) '' H
  let W := (fun s : Finset D ↦ (⟨add∞(s),Finset.none_mem_insertNone⟩ : A)) '' H
  have read : IsInducing (Subtype.val ∘ (readBits : A → C)) := by
    obtain ⟨e,he⟩ := anchor_model (D := D)
    have eq : (⇑e) = readBits := by
      funext F; apply Subtype.ext; funext d; apply Bool.eq_iff_iff.mpr
      exact (he F d).trans (read_true F d).symm
    rw [← eq]; exact (show IsInducing (Subtype.val : C → D → Bool) from ⟨rfl⟩).comp
      e.isEmbedding.isInducing
  have eq : (Subtype.val ∘ (readBits : A → C)) '' W = V := by
    rw [image_image]; apply image_congr; intro s _
    change ((Finset.eraseNone (Finset.insertNone s) : Finset D) : Set D).boolIndicator = _
    rw [Finset.eraseNone_insertNone]
  have cmp : @IsCompact (Finset (OnePoint D)) (topology (OnePoint D))
      ((fun s : Finset D ↦ add∞(s)) '' H) ↔ IsCompact V := by
    have im : Subtype.val '' W = (fun s : Finset D ↦ add∞(s)) '' H := image_image ..
    have iv : IsInducing (Subtype.val : A → Finset (OnePoint D)) := ⟨rfl⟩
    exact (im ▸ (iv.isCompact_iff (s := W))).symm.trans
      ((read.isCompact_iff (s := W)).trans (by rw [eq]))
  rw [cmp,show IsCompact V ↔ closure V ⊆ V from
    ⟨fun hc ↦ hc.isClosed.closure_subset,fun hs ↦ (isClosed_of_closure_subset hs).isCompact⟩]
  constructor
  · intro closed B inf; by_contra! all
    have hm := closed ((cube_closure H her B.boolIndicator).mpr (by
      rwa [preimage_boolIndicator_true]))
    obtain ⟨s,_,eqs⟩ := hm
    have he := congrArg (fun v : D → Bool ↦ v ⁻¹' {true}) eqs
    simp only [preimage_boolIndicator_true] at he; exact inf (he ▸ s.finite_toSet)
  · intro forbid u hu; have all := (cube_closure H her u).mp hu
    have fin : (u ⁻¹' {true}).Finite := by
      by_contra h; obtain ⟨s,sub,nh⟩ := forbid _ h; exact nh (all _ sub)
    refine ⟨fin.toFinset,all _ (by simp),?_⟩; funext d; apply Bool.eq_iff_iff.mpr
    rw [← mem_iff_boolIndicator]; simp

end PixleyRoy
