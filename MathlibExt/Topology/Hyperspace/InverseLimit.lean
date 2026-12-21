/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.InverseLimit
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Tactic

/-! # Reconstructing compact subsets of a directed inverse limit -/

public noncomputable section

open Set Function TopologicalSpace Topology

namespace VietorisLimit

variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
variable (f : ∀ ⦃i j : ι⦄, i ≤ j → C(X j, X i))
local notation "L" => InverseLimit.carrier (fun _ _ h x ↦ f h x)
local notation "Sh" =>
  InverseLimit.carrier (fun _ _ h ↦ Compacts.map (f h) (ContinuousMap.continuous (f h)))
local notation "π(" i ")" => (fun x : L ↦ Subtype.val x i)

private lemma cproj (i : ι) : Continuous π(i) := (continuous_apply i).comp continuous_subtype_val

/-- **Coordinate images of a compact subset of an inverse limit.**

Send a compact subset of the space of compatible threads to its family of coordinate images.
The images are compact, and every transition map takes the later image onto the earlier one.
The empty compact set gives the family of empty images.

Source: The compact Vietoris comparison of D. Hofmann, R. Neves and P. Nora, [*Limits in categories
of Vietoris coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017), §3.3,
Corollary 3.37 and Theorem 3.39, pp. 16–17. -/
@[expose]
def shadows (K : Compacts L) : Sh := by
  refine ⟨fun i ↦ K.map π(i) ((continuous_apply i).comp continuous_subtype_val),?_⟩
  intro i j h; apply Compacts.ext; change f h '' (π(j) '' (K : Set L)) = _
  rw [image_image]; exact congrArg (fun g : L → X i ↦ g '' (K : Set L)) (funext fun x ↦ x.prop h)

variable [Nonempty ι] [IsDirectedOrder ι]

private lemma cylinder {U : Set L} (hu : IsOpen U) {x : L} (hx : x ∈ U) :
    ∃ (i : ι) (V : Set (X i)), IsOpen V ∧ π(i) x ∈ V ∧ π(i) ⁻¹' V ⊆ U := by
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨J,v,hv,hW⟩ := isOpen_pi_iff.mp hw x.val hx
  obtain ⟨k,hk⟩ := J.exists_le
  let V := ⋂ i : J, (f (hk i i.prop)) ⁻¹' v i
  refine ⟨k,V,
    isOpen_iInter_of_finite (fun i : J ↦ (hv i i.prop).1.preimage
      (f (hk i i.prop)).continuous),?_,?_⟩
  · apply mem_iInter.mpr; intro i
    change f (hk i i.prop) (x.val k) ∈ v i
    rw [show f (hk i i.prop) (x.val k) = x.val i from x.prop _]; exact (hv i i.prop).2
  · intro y hy; apply hW; intro i hi
    have e := mem_iInter.mp hy (⟨i,hi⟩ : J)
    change f (hk i hi) (y.val k) ∈ v i at e
    rwa [show f (hk i hi) (y.val k) = y.val i from y.prop _] at e

/-- **A single open cylinder around a compact set of threads.**

In a directed inverse limit of spaces, every open neighborhood of a compact set contains a
single-stage cylinder that still contains that set. Its base is open in the corresponding
factor. No compactness of the ambient factors or surjectivity of transition maps is needed.

Source: Compact-set refinement derived here in the compatible-tuple description of D. Hofmann, R.
Neves and P. Nora, [*Limits in categories of Vietoris
coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017), Theorem 3.29 and Remark
3.30, p. 15, on projections of compact Hausdorff limits. -/
theorem compact_cylinder (K : Compacts L) {U : Set L} (hu : IsOpen U) (sub : (K : Set L) ⊆ U) :
    ∃ (i : ι) (V : Set (X i)), IsOpen V ∧ (K : Set L) ⊆ π(i) ⁻¹' V ∧ π(i) ⁻¹' V ⊆ U := by
  let V (i : ι) := ⋃₀ {W : Set (X i) | IsOpen W ∧ π(i) ⁻¹' W ⊆ U}
  have op (i) : IsOpen (V i) := isOpen_sUnion fun _ h ↦ h.1
  have incl (i) : π(i) ⁻¹' V i ⊆ U := by rintro x ⟨W,hW,hx⟩; exact hW.2 hx
  have mono {i j : ι} (h : i ≤ j) : π(i) ⁻¹' V i ⊆ π(j) ⁻¹' V j := by
    rintro x ⟨W,hw,hx⟩; refine ⟨f h ⁻¹' W,⟨hw.1.preimage (f h).continuous,?_⟩,?_⟩
    · intro y hy; apply hw.2; change f h (y.val j) ∈ W at hy
      rwa [show f h (y.val j) = y.val i from y.prop h] at hy
    · change f h (x.val j) ∈ W; rwa [show f h (x.val j) = x.val i from x.prop h]
  obtain ⟨i,hi⟩ := K.isCompact.elim_directed_cover (fun i ↦ π(i) ⁻¹' V i)
    (fun i ↦ (op i).preimage (cproj f i)) (fun x hx ↦ by
      obtain ⟨i,W,hw,hm,hs⟩ := cylinder f hu (sub hx)
      exact mem_iUnion.mpr ⟨i,W,⟨hw,hs⟩,hm⟩) (fun i j ↦ by
        obtain ⟨k,hi,hj⟩ := exists_ge_ge i j; exact ⟨k,mono hi,mono hj⟩)
  exact ⟨i,V i,op i,hi,incl i⟩

/-- **Coordinate test for the closure of a set of threads.**

A thread belongs to the closure of an arbitrary set of threads if and only if its value at
each stage belongs to the closure of the corresponding image. The index is nonempty and
directed. No separation axiom or compactness assumption is required.

Source: Closure criterion derived here in the directed limit setting of D. Hofmann, R. Neves and P.
Nora, [*Limits in categories of Vietoris coalgebras*](https://arxiv.org/pdf/1612.03318v2),
arXiv:1612.03318v2 (2017), Theorem 3.29 and Remark 3.30, p. 15, which concern images of compact
Hausdorff limits. -/
theorem closure_test (S : Set L) (x : L) : x ∈ closure S ↔ ∀ i, π(i) x ∈ closure (π(i) '' S) := by
  refine ⟨fun hx i ↦ mem_closure_image (cproj f i).continuousAt hx,?_⟩
  intro hp; apply mem_closure_iff.mpr; intro U hu hx
  obtain ⟨i,V,hV,hxV,hVU⟩ := cylinder f hu hx
  obtain ⟨_,hv,⟨y,hy,rfl⟩⟩ := mem_closure_iff.mp (hp i) V hV hxV
  exact ⟨y,hVU hv,hy⟩

variable [∀ i, T2Space (X i)]

private lemma recover (K : Compacts L) {x : L} : x ∈ K ↔ ∀ i, π(i) x ∈ (shadows f K).val i := by
  change x ∈ (K : Set L) ↔ ∀ i, π(i) x ∈ π(i) '' (K : Set L)
  have hh := closure_test f (K : Set L) x
  simpa only [K.isCompact.isClosed.closure_eq,
    (K.isCompact.image (cproj f _)).isClosed.closure_eq] using hh

/-- **Containment of compact sets is detected on every coordinate image.**

A compact subset of a directed inverse limit of Hausdorff spaces is contained in another
compact subset precisely when inclusion holds on all their coordinate images.

Source: Order readout derived here from the compact Vietoris comparison of Zenor, as reported by D.
Hofmann, R. Neves and P. Nora, [*Limits in categories of Vietoris
coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017), Theorem 3.39, p. 17. -/
theorem shadow_order (K H : Compacts L) : K ≤ H ↔ ∀ i, (shadows f K).val i ≤ (shadows f H).val i :=
  ⟨fun h _ ↦ image_mono h,fun h _ hx ↦ (recover f H).mpr fun i ↦ h i ((recover f K).mp hx i)⟩

private def assemble (A : Sh) : Compacts L :=
  ⟨{x | ∀ i, π(i) x ∈ A.val i},by
    have hc : IsClosed L := InverseLimit.isClosed_carrier (fun _ _ h ↦ (f h).continuous)
    have h := hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_univ_pi (fun i ↦ (A.val i).isCompact))
    convert h using 1; ext x; simp [mem_pi]⟩

variable [sys : InverseSystem (fun i j (h : i ≤ j) x ↦ f h x)]

private lemma lift_point (A : Sh) (o : ι) {a : X o} (ha : a ∈ A.val o) :
    ∃ x ∈ assemble f A, π(o) x = a := by
  classical
  let P := ∀ i, A.val i
  have mapA {i j : ι} (h : i ≤ j) : f h '' (A.val j : Set (X j)) = A.val i :=
    congrArg SetLike.coe (A.prop h)
  have onto {i j : ι} (h : i ≤ j) (u : A.val i) : ∃ v : A.val j, f h v.val = u.val := by
    have hm : u.val ∈ f h '' (A.val j : Set (X j)) := by rw [mapA]; exact u.prop
    obtain ⟨v,hv,he⟩ := hm; exact ⟨⟨v,hv⟩,he⟩
  let mapP {i j : ι} (h : i ≤ j) (v : A.val j) : A.val i :=
    ⟨f h v.val,show f h v.val ∈ (A.val i : Set (X i)) by
      rw [← mapA h]; exact mem_image_of_mem _ v.prop⟩
  have non (j : ι) : Nonempty (A.val j) := by
    obtain ⟨k,ho,hj⟩ := exists_ge_ge o j; obtain ⟨v,_⟩ := onto ho ⟨a,ha⟩; exact ⟨mapP hj v⟩
  let E (j : ι) : Set P := {p | (p o).val = a} ∩
    ⋂ (i : ι) (h : i ≤ j), {p | f h (p j).val = (p i).val}
  have closed (j) : IsClosed (E j) :=
    (isClosed_eq (continuous_subtype_val.comp (continuous_apply o)) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun h ↦ isClosed_eq
        ((f h).continuous.comp (continuous_subtype_val.comp (continuous_apply j)))
        (continuous_subtype_val.comp (continuous_apply i)))
  have eqn {i j k : ι} (h : i ≤ j) (g : j ≤ k) (v : X k) : f h (f g v) = f (h.trans g) v :=
    sys.map_map h g v
  have anti {j k : ι} (h : j ≤ k) : E k ⊆ E j := by
    rintro p ⟨hp,hp'⟩; refine ⟨hp,mem_iInter₂.mpr fun i hi ↦ ?_⟩
    have trans' : f h (p k).val = (p j).val := mem_iInter₂.mp hp' j h
    change f hi (p j).val = (p i).val; rw [← trans',eqn]; exact mem_iInter₂.mp hp' i _
  have inh (j : ι) : (E j).Nonempty := by
    obtain ⟨k,ho,hj⟩ := exists_ge_ge o j; obtain ⟨u,hu⟩ := onto ho ⟨a,ha⟩
    let p (i : ι) : A.val i := if h : i ≤ k then mapP h u else (non i).some
    have get {i : ι} (h : i ≤ k) : (p i).val = f h u.val := by simp [p,h,mapP]
    refine ⟨p,anti hj ⟨(get ho).trans hu,mem_iInter₂.mpr fun i hi ↦ ?_⟩⟩
    change f hi (p k).val = (p i).val; rw [get le_rfl,get hi,eqn]
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E
    (fun i j ↦ by obtain ⟨k,hi,hj⟩ := exists_ge_ge i j; exact ⟨k,anti hi,anti hj⟩)
    inh (fun j ↦ (closed j).isCompact) closed
  have holds := mem_iInter.mp hp
  exact ⟨⟨fun i ↦ (p i).val,fun i j h ↦ mem_iInter₂.mp (holds j).2 i h⟩,
    fun i ↦ (p i).prop,(holds o).1⟩

private lemma exact_shadow (A : Sh) (i : ι) : π(i) '' (assemble f A : Set L) = A.val i := by
  ext u; constructor
  · rintro ⟨x,hx,rfl⟩; exact hx i
  · exact fun h ↦ lift_point f A i h

attribute [local instance] TopologicalSpace.vietoris

private lemma assemble_cont : Continuous (assemble f) := by
  apply Compacts.isEmbedding_coe.continuous_iff.mpr
  apply vietoris.continuous_iff.mpr
  have proj (i : ι) : Continuous (fun A : Sh ↦ A.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  constructor
  · intro U hu; apply isOpen_iff_forall_mem_open.mpr; intro A hA
    obtain ⟨i,V,hV,hK,hU⟩ := compact_cylinder f (assemble f A) hu hA
    refine ⟨{B : Sh | (B.val i : Set (X i)) ⊆ V},?_,
      (Compacts.isOpen_subsets_of_isOpen hV).preimage (proj i),?_⟩
    · intro B hB x hx; exact hU (hB (hx i))
    · change (A.val i : Set (X i)) ⊆ V; rw [← exact_shadow f A i]; exact image_subset_iff.mpr hK
  · intro F hF; apply isOpen_compl_iff.mp; apply isOpen_iff_forall_mem_open.mpr
    intro A hA; obtain ⟨x,hx,hout⟩ := not_subset.mp hA
    obtain ⟨i,V,hV,hm,hsub⟩ := cylinder f hF.isOpen_compl hout
    refine ⟨{B : Sh | ((B.val i : Set (X i)) ∩ V).Nonempty},?_,
      (Compacts.isOpen_inter_nonempty_of_isOpen hV).preimage (proj i),⟨_,hx i,hm⟩⟩
    rintro B ⟨a,ha,hv⟩ hB; obtain ⟨y,hy,eq⟩ := lift_point f B i ha
    exact hsub (show π(i) y ∈ V from eq ▸ hv) (hB hy)

/-- **Compact Vietoris hyperspaces preserve directed inverse limits of Hausdorff spaces.**

For a nonempty directed inverse system of Hausdorff spaces with continuous transition maps,
the compact subsets of its limit, including the empty set, form a space homeomorphic to
the inverse limit of the compact Vietoris hyperspaces. The homeomorphism takes a compact
set to its coordinate images; its inverse consists of precisely those compatible threads
whose coordinates lie in the prescribed compact sets. The factors need not be compact and
the ambient transition maps need not be onto.

Source: Classical theorem of Zenor as reported in D. Hofmann, R. Neves and P. Nora, [*Limits in
categories of Vietoris coalgebras*](https://arxiv.org/pdf/1612.03318v2), arXiv:1612.03318v2 (2017),
Theorem 3.39, p. 17; Corollary 3.37, p. 16 gives the compact Hausdorff case, and Theorem 3.29 and
Remark 3.30, p. 15 identify the coordinate images of compact Hausdorff limits. -/
theorem reconstruction : ∃ e : Compacts L ≃ₜ Sh, (∀ K, e K = shadows f K) ∧
    ∀ (A : Sh) (x : L), x ∈ e.symm A ↔ ∀ i, π(i) x ∈ A.val i := by
  let E : Compacts L ≃ Sh :=
    { toFun := shadows f, invFun := assemble f
      left_inv := fun K ↦ Compacts.ext (Set.ext fun _ ↦ (recover f K).symm)
      right_inv := fun A ↦ Subtype.ext (funext fun i ↦ Compacts.ext (exact_shadow f A i)) }
  have hc : Continuous (shadows f) := (continuous_pi fun i ↦ (cproj f i).compacts_map).subtype_mk _
  exact ⟨⟨E,hc,assemble_cont f⟩,fun _ ↦ rfl,fun _ _ ↦ Iff.rfl⟩

end VietorisLimit
