/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.MappingTorusTransport
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-! # Representations of the fundamental group of a mapping torus -/
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits FundamentalGroupoid FundamentalGroup
open scoped unitInterval
namespace MappingTorusPresentation
open Transport
universe u v
variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
local notation "Π₁" => FundamentalGroupoid

private lemma pointwise [PathConnectedSpace X] (b : X) (F H : Π₁ X ⥤ SingleObj G) (s : G)
    (h : ∀ p : Path b b, value H p * s = s * value F p) :
    ∃ w : X → G, w b = s ∧ ∀ {a c : X} (p : Path a c), value H p = w c * value F p * (w a)⁻¹ := by
  let r (a : X) :=
    Groupoid.basedFunctorConnector (mk b) (mk a) ⟨Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath b a)⟩
  let w (a : X) : G := H.map (r a) * s * (F.map (r a))⁻¹
  have rb : r b = 𝟙 _ := Groupoid.basedFunctorConnector_self ..
  refine ⟨w, by dsimp only [w]; rw [rb, F.map_id, H.map_id]; change 1 * s * 1⁻¹ = s; simp, ?_⟩
  intro a c p
  let m := (Path.Homotopic.Quotient.mk p : mk a ⟶ mk c)
  have e (g : mk b ⟶ mk b) : (H.map g : G) * s = s * F.map g := by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g; exact h p
  have z := e (r a ≫ m ≫ inv (r c))
  simp only [H.map_comp, F.map_comp, H.map_inv, F.map_inv, SingleObj.comp_as_mul,
    SingleObj.inv_as_inv] at z
  change (H.map m : G) = _; unfold w
  calc (H.map m : G) = H.map (r c) * (((H.map (r c) : G)⁻¹ * H.map m * H.map (r a)) * s) * (s⁻¹ *
    (H.map (r a) : G)⁻¹) := by group
       _ = _ := by rw [z]; change _ = (_ * _ * _) * (F.map m : G) * (_ * _ * _)⁻¹; group

private def endRead (F : Π₁ X ⥤ SingleObj G) (b : X) : FundamentalGroup X b →* G :=
  (SingleObj.toEnd G).symm.toMonoidHom.comp (F.mapEnd (mk b))
private lemma endRead_mk (F : Π₁ X ⥤ SingleObj G) {b : X} (p : Path b b) :
    endRead F b (FundamentalGroup.fromPath (.mk p)) = value F p := rfl
private lemma based_value {b : X} (h : FundamentalGroup X b →* G) (p : Path b b) :
    value (Groupoid.basedFunctor (mk b) h) p = h (FundamentalGroup.fromPath (.mk p)) :=
  Groupoid.basedFunctor_map_end _ _ _
private def slice (s : I) : C(X, I × X) := (ContinuousMap.const X s).prodMk (.id _)
private def downPath (b : X) : Path ((1 : I), b) (0, b) where
  toFun t := (unitInterval.symm t, b)
  source' := Prod.ext unitInterval.symm_zero rfl
  target' := Prod.ext unitInterval.symm_one rfl
  continuous_toFun := unitInterval.continuous_symm.prodMk continuous_const
private lemma track_value (f : C(X, X)) {b : X} (hb : f b = b) (A : Π₁ (coequalizer bottom
    (top f) : TopCat.{u}) ⥤ SingleObj G) :
    endRead A (fiber f b) (stable f b hb) = value (pull A (cylinder f)) (downPath b) := by
  rw [stable_eq, endRead_mk, value_pull]; apply value_ext; intro t; exact slide_at ..
private lemma slice_value (f : C(X, X)) (A : Π₁ (coequalizer bottom
    (top f) : TopCat.{u}) ⥤ SingleObj G)
    {a b : X} (p : Path a b) : value A (p.map (fiber f).continuous) =
    value (pull A (cylinder f)) (p.map (slice 1).continuous) := by
  rw [value_pull]; exact value_ext A (fun _ ↦ fiber_apply ..)
private lemma map_mk' {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) {b : X} (p : Path b b) :
    map f b (FundamentalGroup.fromPath (.mk p)) = FundamentalGroup.fromPath (.mk
      (p.map f.continuous)) := rfl
private lemma pointed_value (f : C(X, X)) {b : X} (hb : f b = b) (a : FundamentalGroup X b →* G)
    (p : Path b b) :
    value (Groupoid.basedFunctor (mk b) a) (p.map f.continuous) = a (mapOfEq f hb
      (FundamentalGroup.fromPath (.mk p))) := by
  let r := (p.map f.continuous).cast hb.symm hb.symm
  have e : FundamentalGroup.fromPath (.mk r) = mapOfEq f hb (FundamentalGroup.fromPath
    (.mk p)) := by rw [mapOfEq_apply]; rfl
  exact (value_ext _ (p := p.map f.continuous) (q := r) (fun _ ↦ rfl)).trans
    ((based_value a r).trans (congrArg a e))
private lemma exists_hom [PathConnectedSpace X] (f : C(X, X)) (b : X) (hb : f b = b)
    (φ : FundamentalGroup X b →* G) (t : G) (rel : ∀ g, t * φ g * t⁻¹ = φ (mapOfEq f hb g)) :
    ∃ E : FundamentalGroup _ (fiber f b) →* G,
      E.comp (map (fiber f) b) = φ ∧ E (stable f b hb) = t := by
  let K := Groupoid.basedFunctor (mk b) φ
  obtain ⟨w, wb, hw⟩ := pointwise b K (pull K f) t (by
    intro p; rw [value_pull, pointed_value f hb φ p, based_value, ← rel]; group)
  let W (p : I × X) : G := if p.1 = 0 then w p.2 else 1
  have w0 (x : X) : W (0, x) = w x := ite_eq_left rfl
  have w1 (x : X) : W (1, x) = 1 := ite_eq_right one_ne_zero
  have wBot (x : X) : W (bottom x) = w x := (congrArg W (bottom_at x)).trans (w0 x)
  have wTop (x : X) : W (top f x) = 1 := (congrArg W (top_at f x)).trans (w1 _)
  let D := gauge (pull K (ContinuousMap.snd : C(I × X, X))) W
  have eq : pull D bottom.hom = pull D (top f).hom := by
    apply ext_value; intro a c p
    simp only [value_pull, D, gauge_apply]
    change W (bottom c) * _ * (W (bottom a))⁻¹ = W (top f c) * _ * (W (top f a))⁻¹
    rw [wBot, wBot, wTop, wTop, one_mul, inv_one, mul_one]
    have h := hw p; rw [value_pull] at h
    have bot : value K ((p.map bottom.hom.continuous).map continuous_snd) = value K p :=
      value_ext K (fun u ↦ congrArg Prod.snd (bottom_at (p u)))
    have up : value K ((p.map (top f).hom.continuous).map continuous_snd) = value K
      (p.map f.continuous) := value_ext K (fun u ↦ congrArg Prod.snd (top_at f (p u)))
    exact (congrArg (fun z ↦ w c * z * (w a)⁻¹) bot).trans (h.symm.trans up.symm)
  obtain ⟨A, ha, _⟩ := descend f D eq
  refine ⟨endRead A (fiber f b), ?_, ?_⟩
  · ext1 g; obtain ⟨p, e⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    obtain rfl : g = FundamentalGroup.fromPath (.mk p) := End.ext e.symm
    change endRead A _ (map _ _ _) = _; rw [map_mk', endRead_mk, slice_value, ha]
    dsimp only [D]; rw [gauge_apply, value_pull]; change W (1, b) * _ * (W (1, b))⁻¹ = _
    rw [w1, one_mul, inv_one, mul_one]
    exact (value_ext K (p := (p.map (slice 1).continuous).map continuous_snd) (q := p)
      fun _ ↦ rfl).trans (based_value φ p)
  · rw [track_value, ha]; dsimp only [D]; rw [gauge_apply, value_pull]
    have z : value K ((downPath b).map continuous_snd) = 1 :=
      (value_ext K (q := Path.refl b) (fun _ ↦ rfl)).trans (value_refl K b)
    change W (0, b) * _ * (W (1, b))⁻¹ = t
    exact ((congrArg₂ (fun a v ↦ a * v * (W (1, b))⁻¹) (w0 b) z).trans (by rw
      [w1, inv_one, mul_one, mul_one, wb]))

private def crush : ((slice (X :=
  X) 1).comp ContinuousMap.snd).Homotopy (ContinuousMap.id (I × X)) where
  toFun p := (Icc.convexComb 1 p.2.1 p.1, p.2.2)
  continuous_toFun := by unfold Icc.convexComb; fun_prop
  map_zero_left p := by rw [Icc.convexComb_zero]; rfl
  map_one_left p := by rw [Icc.convexComb_one]; rfl
private lemma at_one (D : Π₁ (I × X) ⥤ SingleObj G) (b : X) (p : Path ((1 : I), b) (1, b)) :
    value D p = value D ((p.map continuous_snd).map (slice 1).continuous) := by
  have e := homotopy_read D (crush (X := X)) p
  have z : value D (crush.evalAt ((1 : I), b)) = 1 := by
    refine (value_ext D (q := Path.refl (1, b)) (fun t ↦ ?_)).trans (value_refl ..)
    exact Prod.ext (Icc.convexComb_eq (1 : I) t) rfl
  rw [z, one_mul, inv_one, mul_one] at e
  exact (value_ext D (p := p) (q := p.map continuous_id) fun _ ↦ rfl).trans e
private lemma hom_ext [PathConnectedSpace X] (f : C(X, X)) (b : X) (hb : f b = b)
    (E H : FundamentalGroup _ (fiber f b) →* G) (hi : E.comp (map (fiber f) b) = H.comp (map
      (fiber f) b))
    (ht : E (stable f b hb) = H (stable f b hb)) : E = H := by
  let A := Groupoid.basedFunctor (mk (fiber f b)) E
  let B := Groupoid.basedFunctor (mk (fiber f b)) H
  let D := pull A (cylinder f); let K := pull B (cylinder f)
  have seam (p : Path b b) : value A (p.map (fiber f).continuous) = value B (p.map
    (fiber f).continuous) :=
    (based_value E _).trans ((DFunLike.congr_fun hi (FundamentalGroup.fromPath (.mk p))).trans
      (based_value H _).symm)
  have loops (p : Path ((1 : I), b) (1, b)) : value D p = value K p := by
    let q := p.map continuous_snd
    exact (at_one D b p).trans <| (slice_value f A q).symm.trans <| (seam q).trans <|
      (slice_value f B q).trans (at_one K b p).symm
  have : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected
    ⟨0, le_rfl, zero_le_one⟩)
  obtain ⟨w, wb, hw⟩ :=
    pointwise ((1 : I), b) D K (1 : G) (by intro p; rw [one_mul, mul_one, loops])
  have marks : value D (downPath b) = value K (downPath b) := by
    have a : endRead A (fiber f b) = E := Groupoid.basedFunctor_mapEnd ..
    have z : endRead B (fiber f b) = H := Groupoid.basedFunctor_mapEnd ..
    exact (track_value f hb A).symm.trans ((DFunLike.congr_fun a _).trans (ht.trans
      ((DFunLike.congr_fun z _).symm.trans (track_value f hb B))))
  have botRoot : w (0, b) = 1 := by
    have h := hw (downPath b); rw [wb, inv_one, mul_one, ← marks] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  have weld (x : X) : w (0, x) = w (1, f x) := by
    let p := PathConnectedSpace.somePath b x
    have eq (L : Π₁ (coequalizer bottom (top f) : TopCat.{u}) ⥤ SingleObj G) :
        value (pull L (cylinder f)) (p.map bottom.hom.continuous) = value (pull L (cylinder f))
          (p.map (top f).hom.continuous) := by
      rw [value_pull, value_pull]
      exact value_ext L (fun s ↦ (congrArg (cylinder f) (bottom_at (p s))).trans ((ends f
        (p s)).trans (congrArg (cylinder f) (top_at f (p s))).symm))
    have c := hw (p.map bottom.hom.continuous); have d := hw (p.map (top f).hom.continuous)
    have cb (z) : w (bottom.hom z) = w (0, z) := congrArg w (bottom_at z)
    have ct (z) : w ((top f).hom z) = w (1, f z) := congrArg w (top_at f z)
    rw [cb, cb, botRoot, inv_one, mul_one] at c; rw [ct, ct, hb, wb, inv_one, mul_one] at d
    exact mul_right_cancel ((congrArg (w (0, x) * ·) (eq A).symm).trans (c.symm.trans
      ((eq B).trans d)))
  have constant {p q : I × X} (e : cylinder f p = cylinder f q) : w p = w q := by
    let N (v : I × X) := if v.1 = 0 then (1, f v.2) else v
    have n (v) : w v = w (N v) := by
      rcases v with ⟨t, x⟩; dsimp only [N]; split_ifs with e
      · change t = 0 at e; subst t; exact weld _
      · rfl
    exact (n p).trans ((congrArg w ((cylinder_eq ..).mp e)).trans (n q).symm)
  let W (z) := w (((cylinder_quotient f).surjective z).choose)
  have read (p : I × X) : W (cylinder f p) = w p :=
    constant (((cylinder_quotient f).surjective _).choose_spec)
  have root : W (fiber f b) = 1 := (congrArg W (fiber_apply f b)).trans ((read (1, b)).trans wb)
  have agree : gauge A W = B := by
    apply pull_injective f; apply ext_value; intro a c p
    exact (value_pull _ _ p).trans ((gauge_apply A W (p.map (cylinder f).continuous)).trans (by
      rw [read, read]
      exact (congrArg (fun z ↦ w c * z * (w a)⁻¹) (value_pull A (cylinder f) p).symm).trans
        (hw p).symm))
  ext1 g; obtain ⟨p, e⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain rfl : g = FundamentalGroup.fromPath (.mk p) := End.ext e.symm
  have h := congrArg (fun F ↦ value F p) agree
  rw [gauge_apply, root, one_mul, inv_one, mul_one] at h
  exact (based_value E p).symm.trans (h.trans (based_value H p))

/-- **Representations of a mapping-torus group are determined by the fiber and a conjugator.**
Let a continuous based self-map act on a path-connected space. To extend a homomorphism
from the fundamental group of the fiber to any group, choose the image of the decreasing-time
loop. An extension with those values exists uniquely if conjugation by that image realizes
the self-map's action on the fiber representation. No injectivity is required.

Source: Derived for the presentations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. -/
public theorem representations [PathConnectedSpace X] (f : C(X, X)) (b : X) (hb : f b = b)
    (φ : FundamentalGroup X b →* G) (t : G) :
    (∃! E : FundamentalGroup _ (fiber f b) →* G, E.comp (map (fiber f) b) = φ ∧ E
      (stable f b hb) = t) ↔
      ∀ g, t * φ g * t⁻¹ = φ (mapOfEq f hb g) := by
  constructor
  · rintro ⟨E, ⟨hi, ht⟩, _⟩ g; have h := congrArg E (conjugates f b hb g)
    rw [map_mul, map_mul, map_inv, ht] at h
    exact (congrArg (fun z ↦ t * z * t⁻¹) (DFunLike.congr_fun hi g).symm).trans (h.trans
      (DFunLike.congr_fun hi _))
  · intro rel; obtain ⟨E, hi, ht⟩ := exists_hom f b hb φ t rel
    exact ⟨E, ⟨hi, ht⟩, fun H h ↦ hom_ext f b hb H E (h.1.trans hi.symm) (h.2.trans ht.symm)⟩

end MappingTorusPresentation
end
