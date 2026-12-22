/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.MappingTorusCollar
public import MathlibExt.CategoryTheory.Groupoid.BasedFunctor
import MathlibExt.Topology.Homotopy.VanKampen
import Mathlib.Tactic

/-! # Descent of group-valued path transport across the cylinder seam -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits Topology FundamentalGroupoid FundamentalGroup Function
open MathlibExt.Topology.Homotopy.VanKampenWanted
open scoped unitInterval
namespace MappingTorusPresentation
namespace Transport
universe u v
variable {G : Type v} [Group G]
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
local notation "Π₁" => FundamentalGroupoid

@[expose]
public def value (F : Π₁ X ⥤ SingleObj G) {a b : X} (p : Path a b) : G :=
  F.map (Path.Homotopic.Quotient.mk p : mk a ⟶ mk b)
public def pull (F : Π₁ Y ⥤ SingleObj G) (f : C(X, Y)) := FundamentalGroupoid.map f ⋙ F
public theorem value_pull (F : Π₁ Y ⥤ SingleObj G) (f : C(X, Y)) {a b : X} (p : Path a b) :
    value (pull F f) p = value F (p.map f.continuous) := by unfold pull value; rfl
public theorem value_ext (F : Π₁ X ⥤ SingleObj G) {a b c d : X} {p : Path a b} {q : Path c d}
    (h : ∀ t, p t = q t) : value F p = value F q := by
  obtain rfl : a = c := p.source.symm.trans ((h 0).trans q.source)
  obtain rfl : b = d := p.target.symm.trans ((h 1).trans q.target)
  exact congrArg (value F) (Path.ext (funext h))
public theorem ext_value {F D : Π₁ X ⥤ SingleObj G}
    (h : ∀ {a b : X} (p : Path a b), value F p = value D p) : F = D := by
  refine Functor.hext (fun _ ↦ rfl) ?_; rintro ⟨a⟩ ⟨b⟩ p
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact heq_of_eq (h γ)
public theorem value_refl (F : Π₁ X ⥤ SingleObj G) (a : X) : value F (Path.refl a) = 1 :=
  F.map_id (mk a)
public def gauge (F : Π₁ X ⥤ SingleObj G) (w : X → G) : Π₁ X ⥤ SingleObj G where
  obj _ := ()
  map {a b} p := w b.as * (F.map p : G) * (w a.as)⁻¹
  map_id a := by rw [F.map_id, SingleObj.id_as_one, mul_one, mul_inv_cancel]; rfl
  map_comp {a b c} p q := by rw [F.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul]; group
public theorem gauge_apply (F : Π₁ X ⥤ SingleObj G) (w : X → G) {a b : X} (p : Path a b) :
    value (gauge F w) p = w b * value F p * (w a)⁻¹ := by unfold gauge value; rfl
public theorem homotopy_read (F : Π₁ Y ⥤ SingleObj G) {f g : C(X, Y)} (H : f.Homotopy g)
    {a b} (p : Path a b) : value F (p.map g.continuous) =
    value F (H.evalAt b) * value F (p.map f.continuous) * (value F (H.evalAt a))⁻¹ := by
  let η := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  let h := η.naturality (Path.Homotopic.Quotient.mk p : mk a ⟶ mk b)
  have eh := congrArg F.map h
  rw [F.map_comp, F.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul] at eh
  exact (eq_mul_inv_iff_mul_eq.mpr eh.symm)

private lemma local_ext {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    {F D : Π₁ X ⥤ SingleObj G} (a : pull F (inclusionSub U) = pull D (inclusionSub U))
    (b : pull F (inclusionSub V) = pull D (inclusionSub V)) : F = D := by
  have vk := seifert_vanKampen_fundamentalGroupoid_universalProperty ou ov cov
    (pull D (inclusionSub U)) (pull D (inclusionSub V)) (by
      unfold pull; rw [← Functor.assoc, ← Functor.assoc, ← FundamentalGroupoid.map_comp, ←
        FundamentalGroupoid.map_comp]; rfl)
  exact vk.2.unique ⟨a, b⟩ ⟨rfl, rfl⟩
private lemma pull_on_path {F D : Π₁ Y ⥤ SingleObj G} {f g : C(X, Y)}
    (h : pull F f = pull D g) {a b} (p : Path a b) : value F (p.map f.continuous) = value D
      (p.map g.continuous) :=
  (value_pull F f p).symm.trans ((congrArg (fun A ↦ value A p) h).trans (value_pull D g p))

open Collar
variable (f : C(X, X))
local notation "U" => seamSet f
local notation "V" => middleSet f
local notation "Q" => cylinder f
private def sectionOne : C(X, I × X) := (ContinuousMap.const X (1 : I)).prodMk (.id _)
private def seamProj := (cylinder f).restrictPreimage U
private def midProj := (cylinder f).restrictPreimage V
private lemma seamQ : IsQuotientMap (seamProj f) :=
  (cylinder_quotient f).restrictPreimage_isOpen (opens f).1
private lemma ms (p : ↥(Q ⁻¹' V)) : (middleHomeo f).symm (midProj f p) = p :=
  (congrArg (middleHomeo f).symm (Subtype.ext (middleHomeo_apply f p)).symm).trans
    ((middleHomeo f).symm_apply_apply p)
private def midLift : C(V, I × X) :=
  (ContinuousMap.subtypeVal (Q ⁻¹' V)).comp ⟨(middleHomeo f).symm, (middleHomeo f).symm.continuous⟩
private lemma mid_section (z : V) : Q (midLift f z) = z.val :=
  (middleHomeo_apply f ((middleHomeo f).symm z)).symm.trans (congrArg Subtype.val
    ((middleHomeo f).apply_symm_apply z))
private def weights (D : Π₁ (I × X) ⥤ SingleObj G) (z : U) : G :=
  value D (spoke f (((seamQ f).surjective z).choose))
private lemma weights_eq (D : Π₁ (I × X) ⥤ SingleObj G) (p : ↥(Q ⁻¹' U)) :
    weights f D (seamProj f p) = value D (spoke f p) := by
  let a := ((seamQ f).surjective (seamProj f p)).choose
  have e : seamProj f a = seamProj f p := ((seamQ f).surjective _).choose_spec
  by_cases same : a = p
  · exact congrArg (fun z ↦ value D (spoke f z)) same
  · obtain ⟨l, r⟩ := spoke_stationary f (congrArg Subtype.val e) same
    have h (x : ↥(Q ⁻¹' U)) (fixed : ∀ t, spoke f x t = x.val) : value D (spoke f x) = 1 :=
      (value_ext D (q := Path.refl x.val) fixed).trans (value_refl D _)
    exact (h a l).trans (h p r).symm
private def onU (D : Π₁ (I × X) ⥤ SingleObj G) :=
  gauge (pull D ((sectionOne (X := X)).comp (readSeam f))) (weights f D)
private def onV (D : Π₁ (I × X) ⥤ SingleObj G) := pull D (midLift f)
private lemma mid_read (D : Π₁ (I × X) ⥤ SingleObj G) {a b : ↥(Q ⁻¹' V)} (p : Path a b) :
    value (onV f D) (p.map (midProj f).continuous) = value D (p.map continuous_subtype_val) := by
  rw [onV, value_pull]; apply value_ext; intro t; exact congrArg Subtype.val (ms f (p t))
private lemma seam_read (D : Π₁ (I × X) ⥤ SingleObj G) (eq : pull D bottom.hom = pull D (top f).hom)
    {a b : ↥(Q ⁻¹' U)} (p : Path a b) :
    value (onU f D) (p.map (seamProj f).continuous) = value D (p.map continuous_subtype_val) := by
  rw [onU, gauge_apply, weights_eq, weights_eq, value_pull]
  have ends' : value D ((p.map (seamProj f).continuous).map ((sectionOne (X :=
    X)).comp (readSeam f)).continuous) =
      value D (p.map (nearEnd f).continuous) := by
    let base := p.map (continuous_snd.comp continuous_subtype_val)
    have cl := (low_clopen f).preimage p.continuous
    rcases isClopen_iff.mp cl with none | all
    · have h (t : I) : p t ∉ low f :=
      fun m ↦ (none ▸ (show t ∈ p ⁻¹' low f from m) : t ∈ (∅ : Set I)).elim
      apply value_ext; intro t; change (1, readSeam f ⟨Q (p t).val, (p t).2⟩) = nearEnd f (p t)
      rw [readSeam_at, nearEnd_apply, ite_eq_right (h t), ite_eq_right (h t)]
    · have h (t : I) : p t ∈ low f := (Set.ext_iff.mp all t).mpr trivial
      refine (value_ext D (q := base.map (top f).hom.continuous) (fun t ↦ ?_)).trans ?_
      · change (1, readSeam f ⟨Q (p t).val, (p t).2⟩) = top f (p t).val.2
        rw [top_at, readSeam_at, ite_eq_left (h t)]
      · refine (pull_on_path eq base).symm.trans (value_ext D (fun t ↦ ?_))
        change bottom (p t).val.2 = nearEnd f (p t)
        rw [bottom_at, nearEnd_apply, ite_eq_left (h t)]
  rw [ends']; have h := (homotopy_read D (spokeHomotopy f) p).symm
  have H (w : ↥(Q ⁻¹' U)) : value D (spoke f w) = value D ((spokeHomotopy f).evalAt w) :=
    value_ext D (fun t ↦ (spokeHomotopy_at f w t).symm)
  rw [H, H]; exact h
private lemma compat (D : Π₁ (I × X) ⥤ SingleObj G) (eq : pull D bottom.hom = pull D (top f).hom) :
    pull (onU f D) (inclusionInterLeft U V) = pull (onV f D) (inclusionInterRight U V) := by
  apply ext_value; intro a b p; rw [value_pull, value_pull, onV, value_pull]
  let j := (midLift f).comp (inclusionInterRight U V)
  have ok (z : ↥(U ∩ V)) : Q (j z) ∈ U := (mid_section f ((inclusionInterRight U V) z)) ▸ z.2.1
  let l : C(↥(U ∩ V), ↥(Q ⁻¹' U)) := ⟨fun z ↦ ⟨j z, ok z⟩, j.continuous.subtype_mk _⟩
  let q := p.map l.continuous
  refine (value_ext (onU f D) (q := q.map (seamProj f).continuous) (fun t ↦ ?_)).trans
    ((seam_read f D eq q).trans (value_ext D fun _ ↦ rfl))
  exact Subtype.ext (mid_section f ((inclusionInterRight U V) (p t))).symm
private lemma uniq_desc {A B : Π₁ (coequalizer bottom (top f) : TopCat.{u}) ⥤ SingleObj G}
    (eq : pull A Q = pull B Q) : A = B := by
  apply local_ext (opens f).1 (opens f).2.1 (opens f).2.2
  · apply ext_value; intro a b p; rw [value_pull, value_pull]
    refine (homotopy_read A (seamMotion f) p).trans (Eq.trans ?_ (homotopy_read B
      (seamMotion f) p).symm)
    have tr (x : U) : value A ((seamMotion f).evalAt x) = value B ((seamMotion f).evalAt x) := by
      obtain ⟨r, rfl⟩ := (seamQ f).surjective x
      have e (F : Π₁ _ ⥤ SingleObj G) := value_ext F (p := (seamMotion f).evalAt (seamProj f r))
        (q := (spoke f r).map (cylinder f).continuous) (fun t ↦ seamMotion_at f r t)
      exact (e A).trans ((pull_on_path eq _).trans (e B).symm)
    rw [tr, tr]; congr 2
    let p' := (p.map (readSeam f).continuous).map (sectionOne (X := X)).continuous
    have e (F : Π₁ _ ⥤ SingleObj G) :=
      value_ext F (p := p.map ((fiber f).comp (readSeam f)).continuous)
      (q := p'.map (cylinder f).continuous) (fun t ↦ fiber_apply f _)
    exact (e A).trans ((pull_on_path eq _).trans (e B).symm)
  · apply ext_value; intro a b p; rw [value_pull, value_pull]
    let r := p.map (midLift f).continuous
    have e (F : Π₁ _ ⥤ SingleObj G) :=
      value_ext F (p :=
      p.map (inclusionSub V).continuous) (q :=
      r.map (cylinder f).continuous) (fun t ↦ (mid_section f (p t)).symm)
    exact (e A).trans ((pull_on_path eq _).trans (e B).symm)

public theorem pull_injective : Injective (fun F : Π₁ (coequalizer bottom
    (top f) : TopCat.{u}) ⥤ SingleObj G ↦ pull F Q) := fun _ _ ↦ uniq_desc f

/-- **Group-valued path transport descends uniquely across the mapping-torus seam.**
A functor from the cylinder's fundamental groupoid to a one-object group extends
uniquely across the quotient when its restrictions along $x\mapsto(0,x)$ and
$x\mapsto(1,f(x))$ agree. The extension pulls back to the given functor exactly.

Source: Derived for the presentations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. -/
public theorem descend (D : Π₁ (I × X) ⥤ SingleObj G) (eq : pull D bottom.hom = pull D
    (top f).hom) :
    ∃! A : Π₁ (coequalizer bottom (top f) : TopCat.{u}) ⥤ SingleObj G, pull A Q = D := by
  obtain ⟨A, ⟨hu, hv⟩, _⟩ := (seifert_vanKampen_fundamentalGroupoid_universalProperty
    (opens f).1 (opens f).2.1 (opens f).2.2 (onU f D) (onV f D) (compat f D eq)).2
  have full : pull A Q = D := by
    apply local_ext ((opens f).1.preimage (cylinder f).continuous) ((opens f).2.1.preimage
      (cylinder f).continuous)
      (show Q ⁻¹' U ∪ Q ⁻¹' V = univ by rw [← Set.preimage_union, (opens f).2.2, preimage_univ])
    · apply ext_value; intro a b p; rw [value_pull, value_pull, value_pull]
      have e := congrArg (fun F ↦ value F (p.map (seamProj f).continuous)) hu
      exact (value_ext A (q := (p.map (seamProj f).continuous).map (inclusionSub U).continuous)
        (fun _ ↦ rfl)).trans
        (e.trans (seam_read f D eq p))
    · apply ext_value; intro a b p; rw [value_pull, value_pull, value_pull]
      have e := congrArg (fun F ↦ value F (p.map (midProj f).continuous)) hv
      exact (value_ext A (q := (p.map (midProj f).continuous).map (inclusionSub V).continuous)
        (fun _ ↦ rfl)).trans
        (e.trans (mid_read f D p))
  exact ⟨A, full, fun B h ↦ uniq_desc f (h.trans full.symm)⟩

end Transport
end MappingTorusPresentation
end
