/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-! # The middle space obtained by collapsing components of fibers -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace FiberComponent

variable {X Y Z : Type*} [TopologicalSpace X] (f : X → Y)

/-- **Equivalence relation of lying in one connected component of a fiber.**

Two points are identified if their connected components inside their respective fibers are
the same subset of the source. The middle space is the quotient by this equivalence relation,
with its quotient topology. The components are connected components, not path components.

Source: Classical monotone–light construction of Eilenberg and Whyburn, described for compact
metric spaces in M. Brooks, [*Varilets: Additive Decomposition, Topological Total Variation,
and Filtering of Scalar Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1, pp. 3–4. -/
@[expose]
def relation : Setoid X := Setoid.ker (fun x ↦ connectedComponentIn (f ⁻¹' {f x}) x)

local notation "M(" f ")" => Quotient (relation f)
local notation "q(" f ")" => Quotient.mk (relation f)

/-- **Equality of representatives in the fiber-component quotient.**

The class of $z$ equals that of $x$ exactly when $z$ belongs to the connected component
of $x$ within the fiber over $f(x)$, viewed as a subset of the source.

Source: The relation described by M. Brooks, [*Varilets: Additive Decomposition, Topological
Total Variation, and Filtering of Scalar Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1,
pp. 3–4, stated here for arbitrary functions. -/
theorem same_class {x z : X} : q(f) z = q(f) x ↔ z ∈ connectedComponentIn (f ⁻¹' {f x}) x := by
  rw [Quotient.eq]; change _ = _ ↔ _
  constructor
  · intro he; dsimp only at he; rw [← he]; exact mem_connectedComponentIn rfl
  · intro hz; have e : f z = f x := connectedComponentIn_subset _ _ hz
    change connectedComponentIn (f ⁻¹' {f z}) z = _; rw [e]; exact (connectedComponentIn_eq hz).symm

/-- **Value map on the quotient by fiber components.**

The value map sends the class of $x$ to $f(x)$. Its definition uses no topology on the target.

Source: The light factor in the compact-metric monotone–light construction is described in
M. Brooks, [*Varilets: Additive Decomposition, Topological Total Variation, and Filtering of
Scalar Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1, pp. 3–4. -/
@[expose]
def value : M(f) → Y := Quotient.lift f fun a b h ↦
  by
    change connectedComponentIn _ a = connectedComponentIn _ b at h
    have hmem : a ∈ connectedComponentIn (f ⁻¹' {f a}) a := mem_connectedComponentIn rfl
    rw [h] at hmem; exact connectedComponentIn_subset _ _ hmem

private lemma continuous_value [TopologicalSpace Y] (hf : Continuous f) : Continuous (value f) :=
  (isQuotientMap_quotient_mk' (s := relation f)).continuous_iff.mpr hf

private lemma qfiber (x : X) : q(f) ⁻¹' {q(f) x} = connectedComponentIn (f ⁻¹' {f x}) x := by
  ext z; exact same_class f

private lemma conn (m : M(f)) : IsConnected (q(f) ⁻¹' {m}) := by
  induction m using Quotient.inductionOn with
  | _ x => rw [qfiber]; exact isConnected_connectedComponentIn_iff.mpr rfl

private lemma compare {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (x : X) (hx : x ∈ U) (h : f ⁻¹' {f x} ⊆ U ∪ V) {z : X} (hz : q(f) z = q(f) x) : z ∈ U := by
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv hd
    ((connectedComponentIn_subset _ _).trans h) ⟨x,mem_connectedComponentIn rfl,hx⟩
    ((same_class f).mp hz)

private lemma sep [TopologicalSpace Y] [T2Space X] [T2Space Y] (hf : IsProperMap f) :
    T2Space M(f) := by
  classical
  constructor; rintro ⟨x⟩ ⟨z⟩ ne
  change q(f) x ≠ q(f) z at ne
  by_cases eq : f x = f z
  · let F := f ⁻¹' {f x}; let a : F := ⟨x,rfl⟩; let b : F := ⟨z,eq.symm⟩
    have kc : CompactSpace F :=
      isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)
    have hn : b ∉ connectedComponent a := by
      intro h; apply ne; symm; apply (same_class f).mpr
      rw [connectedComponentIn_eq_image (x := x) rfl]
      exact ⟨b,h,rfl⟩
    rw [connectedComponent_eq_iInter_isClopen] at hn
    simp only [mem_iInter,Subtype.forall,not_forall] at hn
    obtain ⟨C,⟨hC,ha⟩,hb⟩ := hn
    have A := hC.isClosed.isCompact.image continuous_subtype_val
    have B := hC.compl.isClosed.isCompact.image continuous_subtype_val
    have dj : Disjoint (Subtype.val '' C) (Subtype.val '' Cᶜ) :=
      disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
    obtain ⟨U,V,hu,hv,hU,hV,hd⟩ := SeparatedNhds.of_isCompact_isCompact A B dj
    let W := kernImage f (U ∪ V)
    have hw : IsOpen W := isClosedMap_iff_kernImage.mp hf.isClosedMap (hu.union hv)
    have cover : f x ∈ W := by
      intro w hw; let u : F := ⟨w,hw⟩
      by_cases hh : u ∈ C
      · exact Or.inl (hU ⟨u,hh,rfl⟩)
      · exact Or.inr (hV ⟨u,hh,rfl⟩)
    let H (O : Set X) := (f ⁻¹' W) ∩ O
    have sat (O P : Set X) (ho : IsOpen O) (hp : IsOpen P) (d : Disjoint O P)
        (e : O ∪ P = U ∪ V) : q(f) ⁻¹' (q(f) '' H O) = H O := by
      apply Subset.antisymm _ (subset_preimage_image ..); rintro v ⟨w,hw,he⟩
      have fe := congrArg (value f) he; change f w = f v at fe
      refine ⟨(show f v ∈ W from fe ▸ hw.1),compare f ho hp d w hw.2 ?_ he.symm⟩
      rw [e]; exact hw.1
    have so := sat U V hu hv hd rfl; have sp := sat V U hv hu hd.symm (union_comm ..)
    have opens (O : Set X) (ho : IsOpen O) (e : q(f) ⁻¹' (q(f) '' H O) = H O) :
        IsOpen (q(f) '' H O) := by
      apply (isQuotientMap_quotient_mk' (s := relation f)).isOpen_preimage.mp
      change IsOpen (q(f) ⁻¹' (q(f) '' H O)); rw [e]; exact (hw.preimage hf.continuous).inter ho
    refine ⟨_,_,opens U hu so,opens V hv sp,⟨x,⟨cover,hU ⟨a,ha,rfl⟩⟩,rfl⟩,
      ⟨z,⟨(show f z ∈ W from eq ▸ cover),hV ⟨b,hb,rfl⟩⟩,rfl⟩,?_⟩
    apply disjoint_left.mpr; rintro _ ⟨v,hv',rfl⟩ hm
    have hh : v ∈ q(f) ⁻¹' (q(f) '' H V) := hm; rw [sp] at hh
    exact disjoint_left.mp hd hv'.2 hh.2
  · obtain ⟨U,V,hu,hv,hx,hz,h⟩ := t2_separation eq
    have hc := continuous_value f hf.continuous
    exact ⟨_,_,hu.preimage hc,hv.preimage hc,
      hx,hz,h.preimage _⟩

private lemma in_fiber (y : Y) (a b : f ⁻¹' {y}) :
    q(f) a.val = q(f) b.val ↔ (a : ConnectedComponents (f ⁻¹' {y})) = b := by
  rw [same_class,show f b.val = y from b.prop,connectedComponentIn_eq_image b.prop,
    ConnectedComponents.coe_eq_coe']; exact Subtype.val_injective.mem_set_image

/-- **The fiber of the light factor is the component space of the original fiber.**

If the original fiber over $y$ is closed in $X$, the fiber of the value map over $y$ is naturally
homeomorphic to the connected-component quotient of the original fiber over $y$.
The homeomorphism sends the component of $x$ to the class of $x$. No topology on the base,
separation hypothesis on the source, or properness is required. Empty fibers are allowed.

Source: Closed-fiber identification derived here from the component construction described
in M. Brooks, [*Varilets: Additive Decomposition, Topological Total Variation, and Filtering
of Scalar Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1, pp. 3–4, for compact metric
spaces. -/
theorem fiber_model (y : Y) (hF : IsClosed (f ⁻¹' {y})) :
    ∃ e : ConnectedComponents (f ⁻¹' {y}) ≃ₜ (value f ⁻¹' {y}),
      ∀ a : f ⁻¹' {y}, (e (ConnectedComponents.mk a)).val = q(f) a.val := by
  let F := f ⁻¹' {y}; let G := value f ⁻¹' {y}
  let g (a : F) : G := ⟨q(f) a.val,a.prop⟩
  have qmap : IsQuotientMap q(f) := isQuotientMap_quotient_mk'
  have cg : Continuous g := (qmap.continuous.comp continuous_subtype_val).subtype_mk _
  have qg : IsQuotientMap g := by
    refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun S ↦ ⟨fun hs ↦ hs.preimage cg,fun hs ↦ ?_⟩⟩
    · rintro ⟨⟨x⟩,hx⟩; exact ⟨⟨x,hx⟩,rfl⟩
    · have eq : q(f) ⁻¹' (Subtype.val '' S) = Subtype.val '' (g ⁻¹' S) := by
        ext x; constructor
        · rintro ⟨z,hz,ez⟩
          have hx : f x = y := (congrArg (value f) ez).symm.trans z.prop
          have he : g ⟨x,hx⟩ = z := Subtype.ext ez.symm
          exact ⟨⟨x,hx⟩,show g ⟨x,hx⟩ ∈ S from he ▸ hz,rfl⟩
        · rintro ⟨a,ha,rfl⟩; exact ⟨g a,ha,rfl⟩
      have cval := qmap.isClosed_preimage.mp (eq ▸ hF.isClosedEmbedding_subtypeVal.isClosedMap _ hs)
      simpa only [preimage_image_eq _ Subtype.val_injective] using
        cval.preimage (continuous_subtype_val (p := fun x ↦ x ∈ G))
  let h : ConnectedComponents F → G := Quotient.lift g fun a b eq ↦ Subtype.ext
    ((in_fiber f y a b).mpr (ConnectedComponents.coe_eq_coe.mpr eq))
  have hc : Continuous h := ConnectedComponents.isQuotientMap_coe.continuous_iff.mpr cg
  have inj : Injective h := by
    intro a b; obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨v,rfl⟩ := ConnectedComponents.surjective_coe b
    exact fun he ↦ (in_fiber f y u v).mp (congrArg Subtype.val he)
  have hh : IsQuotientMap h := .of_comp ConnectedComponents.continuous_coe hc qg
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hh,inj⟩).homeomorph h,fun _ ↦ rfl⟩

/-- **Proper monotone–light factorization through a Hausdorff middle space.**

For a proper map between Hausdorff spaces the fiber-component quotient is Hausdorff.
The projection onto it is a proper quotient map with connected fibers, and its value map
is proper with totally disconnected fibers. Their composite is the given map. No global
compactness, local connectedness, or surjectivity onto the given base is required.

Source: The compact-metric factorization is classical (Eilenberg–Whyburn), as stated in
M. Brooks, [*Varilets: Additive Decomposition, Topological Total Variation, and Filtering of
Scalar Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1, pp. 3–4. The proper Hausdorff
formulation here is derived, not attributed to that passage. -/
theorem factorization [TopologicalSpace Y] [T2Space X] [T2Space Y] (hf : IsProperMap f) :
    T2Space M(f) ∧ IsQuotientMap q(f) ∧ IsProperMap q(f) ∧ IsProperMap (value f) ∧
    (∀ m : M(f), IsConnected (q(f) ⁻¹' {m})) ∧
    (∀ y : Y, TotallyDisconnectedSpace (value f ⁻¹' {y})) ∧ value f ∘ q(f) = f := by
  have tq : IsQuotientMap q(f) := isQuotientMap_quotient_mk'
  have hv := continuous_value f hf.continuous; have : T2Space M(f) := sep f hf
  refine ⟨inferInstance,tq,isProperMap_of_comp_of_t2 tq.continuous hv hf,
    isProperMap_of_comp_of_surj tq.continuous hv hf tq.surjective,conn f,fun y ↦ ?_,rfl⟩
  obtain ⟨e,_⟩ := fiber_model f y (isClosed_singleton.preimage hf.continuous)
  exact e.totallyDisconnectedSpace

/-- **Universal factorization through light maps.**

For any map $f:X\to Y$, suppose $u:X\to Z$ is continuous over $Y$ and the fibers of
$Z\to Y$ are totally disconnected. There is a unique continuous map from the fiber-component
quotient to $Z$ giving $u$ on representatives; it too is over $Y$. Neither properness of $f$
nor continuity of the map out of $Z$ is needed for this descent.

Source: Relative descent derived here from the component construction in M. Brooks,
[*Varilets: Additive Decomposition, Topological Total Variation, and Filtering of Scalar
Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1, pp. 3–4. -/
theorem universal [TopologicalSpace Z] (u : C(X, Z)) (g : Z → Y)
    (light : ∀ y, TotallyDisconnectedSpace (g ⁻¹' {y})) (comm : g ∘ u = f) :
    ∃! h : C(M(f), Z), h ∘ q(f) = u ∧ g ∘ h = value f := by
  have respects (a b : X) (he : (relation f).r a b) : u a = u b := by
    have hm := (same_class f).mp (Quotient.sound he)
    let y := f b; let F := f ⁻¹' {y}; let G := g ⁻¹' {y}
    let a' : F := ⟨a,connectedComponentIn_subset _ _ hm⟩; let b' : F := ⟨b,rfl⟩
    let k (x : F) : G := ⟨u x.val,(congrFun comm x.val).trans x.prop⟩
    have eq := (in_fiber f y a' b').mp (Quotient.sound he)
    have hc : Continuous k := (u.continuous.comp continuous_subtype_val).subtype_mk _
    have : TotallyDisconnectedSpace G := light y
    exact congrArg Subtype.val (hc.image_eq_of_connectedComponent_eq a' b'
      (ConnectedComponents.coe_eq_coe.mp eq))
  let h := Quotient.lift (⇑u) respects
  have hc : Continuous h :=
    (isQuotientMap_quotient_mk' (s := relation f)).continuous_iff.mpr u.continuous
  refine ⟨⟨h,hc⟩,⟨rfl,funext fun m ↦ Quotient.inductionOn m (fun x ↦ congrFun comm x)⟩,?_⟩
  intro k hk; apply ContinuousMap.ext; intro m; induction m using Quotient.inductionOn with
  | _ x => exact congrFun hk.1 x

/-- **Uniqueness of the middle space over the base.**

Suppose $f=g\circ u$, where $u$ is a quotient map with connected fibers and $g$ has totally
disconnected fibers. There is a unique homeomorphism from the fiber-component quotient of $f$
to the target of $u$ that agrees with $u$ on representatives and intertwines the value maps.

Source: The classical compact-metric uniqueness belongs to the Eilenberg–Whyburn theorem
as stated in M. Brooks, [*Varilets: Additive Decomposition, Topological Total Variation, and
Filtering of Scalar Fields*](https://arxiv.org/pdf/1503.04867v3) (2016), §1.1, pp. 3–4. The stated
quotient-map comparison, without compactness, is derived here. -/
theorem comparison [TopologicalSpace Z] (u : X → Z) (g : Z → Y) (hu : IsQuotientMap u)
    (mon : ∀ z, IsConnected (u ⁻¹' {z})) (light : ∀ y, TotallyDisconnectedSpace (g ⁻¹' {y}))
    (comm : g ∘ u = f) : ∃! e : M(f) ≃ₜ Z, e ∘ q(f) = u ∧ g ∘ e = value f := by
  classical
  obtain ⟨h,⟨rep,valh⟩,_⟩ := universal f ⟨u,hu.continuous⟩ g light comm
  have rep' (x : X) : h (q(f) x) = u x := congrFun rep x
  have inj : Injective h := by
    rintro ⟨a⟩ ⟨b⟩ he; apply (same_class f).mpr
    have ab : u a = u b := (rep' a).symm.trans (he.trans (rep' b))
    apply (mon (u b)).isPreconnected.subset_connectedComponentIn (x := b) rfl _ ab
    intro x hx; change f x = f b
    rw [← comm]; exact congrArg g (show u x = u b from hx)
  have hq : IsQuotientMap h := .of_comp continuous_quotient_mk' h.continuous (rep.symm ▸ hu)
  refine ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq,inj⟩).homeomorph h,⟨rep,valh⟩,?_⟩
  rintro E ⟨hh,_⟩; ext ⟨x⟩; exact (congrFun hh x).trans (rep' x).symm

end FiberComponent
