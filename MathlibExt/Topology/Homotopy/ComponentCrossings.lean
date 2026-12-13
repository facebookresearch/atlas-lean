/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.Topology.Homotopy.VanKampen
import Mathlib.CategoryTheory.SingleObj

/-! # Crossings between two simply connected open sets -/
noncomputable section
open Set Function CategoryTheory
open FundamentalGroupoid (mk)
open MathlibExt.Topology.Homotopy.VanKampenWanted
namespace SuspensionBasis

private abbrev inc {T : Type*} [TopologicalSpace T] {S : Set T} {a b : S} (p : (mk a ⟶ mk b)) :
  (mk a.val ⟶ mk b.val) :=
  (FundamentalGroupoid.map (inclusionSub S)).map p
private lemma thin {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] {x y : Z}
    (p q : (mk x ⟶ mk y)) : p = q := Subsingleton.elim (α := Path.Homotopic.Quotient x y) p q
private lemma undo {Z : Type*} [TopologicalSpace Z] {x : Z} (p : FundamentalGroup Z x) :
    p⁻¹.asHom = inv p.asHom := Groupoid.inv_eq_inv _
private def based {T : Type*} [TopologicalSpace T] {b : T} (r : ∀ z, (mk b ⟶ mk z)) :
    FundamentalGroupoid T ⥤ SingleObj (FundamentalGroup T b) where
  obj _ := ()
  map {a c} f := .of (r a.as ≫ f ≫ inv (r c.as))
  map_id x := by apply End.ext; change r x.as ≫ 𝟙 _ ≫ inv (r x.as) = 𝟙 _; simp
  map_comp {a c d} f g := by
    apply End.ext; change _ = (r a.as ≫ f ≫ inv (r c.as)) ≫ r c.as ≫ g ≫ inv (r d.as); simp
private lemma single_ext {T G : Type*} [Category T] [Group G] {F H : T ⥤ SingleObj G}
    (h : ∀ {a b} (p : a ⟶ b), (F.map p : G) = H.map p) : F = H :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ p ↦ heq_of_eq (h p))
private lemma value {T G : Type*} [Category T] [Group G] {F H : T ⥤ SingleObj G} (e : F = H)
    {a b} (p : a ⟶ b) : (F.map p : G) = H.map p := by subst H; rfl

variable {T ι : Type*} [TopologicalSpace T] {U V : Set T}
private abbrev leftPt (w : ↥(U ∩ V)) : U := ⟨w.val, w.2.1⟩
private abbrev rightPt (w : ↥(U ∩ V)) : V := ⟨w.val, w.2.2⟩

/-- **Two simply connected open sets give a free group on the other overlap components.**
Let the open sets cover the space. Label the path components of their intersection and
choose a reference label. Going from a point of the first set to a point of the second
through another component, then returning through the reference component, gives its
free generator. The paths in each set can be chosen arbitrarily.

Source: Derived for the unreduced suspension problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 18(a), p. 54. -/
public theorem crossing_basis (U V : Set T) (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V] (s : U) (n : V)
    (label : ↥(U ∩ V) → ι) (rep : ι → ↥(U ∩ V)) (section_label : ∀ i, label (rep i) = i)
    (components : ∀ a b, label a = label b ↔ Joined a b) (i₀ : ι) :
    ∃ E : FreeGroup {i : ι // i ≠ i₀} ≃* FundamentalGroup T s.val,
      ∀ w : ↥(U ∩ V), ∀ hw : label w ≠ i₀,
      ∀ l : Path s (⟨w.val, w.2.1⟩ : U), ∀ r : Path (⟨w.val, w.2.2⟩ : V) n,
      ∀ l₀ : Path s (⟨(rep i₀).val, (rep i₀).2.1⟩ : U),
      ∀ r₀ : Path (⟨(rep i₀).val, (rep i₀).2.2⟩ : V) n,
      E (.of ⟨label w, hw⟩) = FundamentalGroup.fromPath (.mk
        (((l.map continuous_subtype_val).trans (r.map continuous_subtype_val)).trans
          (((l₀.map continuous_subtype_val).trans (r₀.map continuous_subtype_val)).symm))) := by
  classical
  let G := FreeGroup {i : ι // i ≠ i₀}
  let L (u : U) : (mk s.val ⟶ mk u.val) := inc (.mk (PathConnectedSpace.somePath s u))
  let R (v : V) : (mk v.val ⟶ mk n.val) := inc (.mk (PathConnectedSpace.somePath v n))
  have lnat {u v : U} (p : (mk u ⟶ mk v)) : L u ≫ inc p = L v := by
    let H := FundamentalGroupoid.map (inclusionSub U)
    exact (H.map_comp _ _).symm.trans (congrArg H.map (thin _ _))
  have rnat {u v : V} (p : (mk u ⟶ mk v)) : inc p ≫ R v = R u := by
    let H := FundamentalGroupoid.map (inclusionSub V)
    exact (H.map_comp _ _).symm.trans (congrArg H.map (thin _ _))
  let cross (w : ↥(U ∩ V)) := L (leftPt w) ≫ R (rightPt w)
  let c₀ := cross (rep i₀)
  let loop (w : ↥(U ∩ V)) : FundamentalGroup T s.val := .of (cross w ≫ inv c₀)
  have constant {a b : ↥(U ∩ V)} (h : label a = label b) : cross a = cross b := by
    obtain ⟨p⟩ := (components a b).mp h
    let l : (mk (leftPt a) ⟶ mk (leftPt b)) := .mk (p.map (inclusionInterLeft U V).continuous)
    let r : (mk (rightPt a) ⟶ mk (rightPt b)) := .mk (p.map (inclusionInterRight U V).continuous)
    have eq : inc l = inc r := rfl
    exact (congrArg (fun z ↦ L (leftPt a) ≫ z) (rnat r).symm).trans <|
      (Category.assoc ..).symm.trans (congrArg (fun z ↦ z ≫ R (rightPt b)) (eq ▸ lnat l))
  -- Decode each letter as a crossing followed by the reverse reference crossing.
  let φ : G →* FundamentalGroup T s.val := FreeGroup.lift (fun j ↦ loop (rep j.val))
  let name (i : ι) : G := if h : i = i₀ then 1 else FreeGroup.of ⟨i, h⟩
  let word (v : V) : G := if h : v.val ∈ U then (name (label ⟨v.val, h, v.2⟩))⁻¹ else 1
  have word_at (w : ↥(U ∩ V)) : word (rightPt w) = (name (label w))⁻¹ := by simp [word, w.2.1]
  have φname (w : ↥(U ∩ V)) : φ (name (label w)) = loop w := by
    by_cases h : label w = i₀
    · rw [show name (label w) = 1 by simp [name, h], map_one]; apply End.ext
      change 𝟙 _ = cross w ≫ inv c₀
      rw [constant (a := w) (b := rep i₀) (h.trans (section_label i₀).symm)]
      exact (IsIso.hom_inv_id _).symm
    · rw [show name (label w) = FreeGroup.of ⟨_, h⟩ from dite_eq_right h,
          show φ (.of ⟨label w, h⟩) = loop (rep (label w)) from FreeGroup.lift_apply_of]
      exact congrArg (fun z ↦ End.of (z ≫ inv c₀)) (constant (section_label _))
  -- The lower chart contributes no letters. On the upper chart, record the change
  -- in overlap-component label; on an overlap path the label never changes.
  let A := SingleObj.differenceFunctor (fun _ : FundamentalGroupoid U ↦ (1:G))
  let B := SingleObj.differenceFunctor (fun x : FundamentalGroupoid V ↦ word x.as)
  have compat : FundamentalGroupoid.map (inclusionInterLeft U V) ⋙ A =
      FundamentalGroupoid.map (inclusionInterRight U V) ⋙ B := by
    apply single_ext; rintro ⟨a⟩ ⟨b⟩ p
    change 1 * (1:G)⁻¹ = word (rightPt b) * (word (rightPt a))⁻¹
    rw [word_at, word_at, (components a b).mpr ⟨p.out⟩]; simp
  obtain ⟨D, hD, _⟩ :=
    (seifert_vanKampen_fundamentalGroupoid_universalProperty ou ov cov A B compat).2
  let ψ : FundamentalGroup T s.val →* G :=
    (SingleObj.toEnd G).symm.toMonoidHom.comp (D.mapEnd (.mk s.val))
  have lo {u v : U} (p : (mk u ⟶ mk v)) : (D.map (inc p) : G) = (1:G) := by
    exact (value hD.1 p).trans (mul_inv_cancel (1:G))
  have hi {u v : V} (p : (mk u ⟶ mk v)) : (D.map (inc p) : G) = word v * (word u)⁻¹ := value hD.2 p
  have Dx (w : ↥(U ∩ V)) : (D.map (cross w) : G) = word n * name (label w) := by
    change D.map (L (leftPt w) ≫ R (rightPt w)) = _; rw [D.map_comp]
    rw [SingleObj.comp_as_mul]
    rw [show (D.map (R (rightPt w)) : G) = _ from hi _,
      show (D.map (L (leftPt w)) : G) = (1:G) from lo _, word_at]
    simp only [inf_le_left, coe_inclusion, inv_inv]; exact mul_one (word n * name (label w))
  have left : ψ.comp φ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro j
    change ψ (φ (FreeGroup.of j)) = FreeGroup.of j
    rw [show φ (FreeGroup.of j) = loop (rep j.val) from FreeGroup.lift_apply_of]
    change D.map (cross _ ≫ inv c₀) = _
    rw [D.map_comp, D.map_inv, SingleObj.inv_as_inv]
    change ((D.map c₀ : G)⁻¹ : G) * D.map (cross _) = _
    dsimp only [c₀]; rw [Dx, Dx, section_label, section_label]; simp [name, j.2]
  -- To check the inverse on arbitrary loops, compare the glued functor to the
  -- functor obtained by routing each path to and from the chosen basepoint.
  let F (z : T) : (mk s.val ⟶ mk z) := if h : z ∈ U then L ⟨z, h⟩ else
    c₀ ≫ inv (R ⟨z, ((Set.ext_iff.mp cov z).mpr trivial).resolve_left h⟩)
  have FU (u : U) : F u.val = L u := by simp [F, u.2]
  have corr (v : V) : (φ (word v)).asHom = c₀ ≫ inv (R v) ≫ inv (F v.val) := by
    by_cases h : v.val ∈ U
    · let w : ↥(U ∩ V) := ⟨v.val, h, v.2⟩
      rw [show word v = _ from word_at w, map_inv, φname]
      rw [undo]; change inv (cross w ≫ inv c₀) = _
      rw [show F v.val = L (leftPt w) from FU (leftPt w)]
      dsimp only [cross]; simp; rfl
    · rw [show word v = 1 by simp [word, h], map_one]
      change 𝟙 _ = c₀ ≫ inv (R v) ≫ inv (F v.val)
      rw [show F v.val = c₀ ≫ inv (R v) by simp [F, h]]; simp
  let P := based F
  let Q := D ⋙ φ.toFunctor
  let iU := FundamentalGroupoid.map (inclusionSub U)
  let iV := FundamentalGroupoid.map (inclusionSub V)
  have one : iU ⋙ Q = iU ⋙ P := by
    apply single_ext; rintro ⟨a⟩ ⟨b⟩ f
    change φ (D.map (inc f)) = End.of (F a.val ≫ inc f ≫ inv (F b.val))
    rw [lo, map_one, FU, FU, ← Category.assoc, lnat]; apply End.ext; simp
  have two : iV ⋙ Q = iV ⋙ P := by
    apply single_ext; rintro ⟨a⟩ ⟨b⟩ f
    change φ (D.map (inc f)) = End.of (F a.val ≫ inc f ≫ inv (F b.val))
    rw [hi, map_mul, map_inv]; apply End.ext
    change (φ (word a))⁻¹.asHom ≫ (φ (word b)).asHom = _
    rw [undo]
    rw [corr, corr, ← rnat f]
    simp only [IsIso.inv_comp, IsIso.inv_inv, Category.assoc, IsIso.inv_hom_id_assoc,
      IsIso.hom_inv_id_assoc]
  have vk := seifert_vanKampen_fundamentalGroupoid_universalProperty ou ov cov (iU ⋙ P) (iV ⋙ P)
    (by rw [← Functor.assoc, ← Functor.assoc,
      ← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]; rfl)
  have agree : Q = P := vk.2.unique ⟨one, two⟩ ⟨rfl, rfl⟩
  have root : F s.val = 𝟙 _ := (FU s).trans <|
    (congrArg (fun p : mk s ⟶ mk s ↦ inc p) (thin _ (𝟙 _))).trans
      ((FundamentalGroupoid.map _).map_id _)
  have right : φ.comp ψ = MonoidHom.id _ := by
    ext1 g; have h := value agree g.asHom
    change φ (ψ g) = End.of (F s.val ≫ g.asHom ≫ inv (F s.val)) at h
    apply End.ext; change (φ (ψ g)).asHom = g.asHom
    rw [h, root]; simp
  refine ⟨MonoidHom.toMulEquiv φ ψ left right, ?_⟩
  intro w hw l r l₀ r₀
  change φ (FreeGroup.of _) = _
  rw [show φ (FreeGroup.of ⟨label w, hw⟩) = loop (rep (label w)) from FreeGroup.lift_apply_of]
  apply End.ext
  have mark (w : ↥(U ∩ V)) (l : Path s (leftPt w)) (r : Path (rightPt w) n) :
      cross w = .mk ((l.map continuous_subtype_val).trans (r.map continuous_subtype_val)) := by
    have hl := congrArg (fun f : (mk s ⟶ mk (leftPt w)) ↦ inc f) (thin
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s (leftPt w))) (.mk l))
    have hr := congrArg (fun f : (mk (rightPt w) ⟶ mk n) ↦ inc f) (thin
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (rightPt w) n)) (.mk r))
    exact congrArg₂ (fun x y ↦ x ≫ y) hl hr
  let p := (l.map continuous_subtype_val).trans (r.map continuous_subtype_val)
  let q := (l₀.map continuous_subtype_val).trans (r₀.map continuous_subtype_val)
  have first : cross (rep (label w)) = Path.Homotopic.Quotient.mk p :=
    (constant (section_label _)).trans (mark w l r)
  have second : c₀ = Path.Homotopic.Quotient.mk q := mark _ l₀ r₀
  refine (congrArg₂ (fun (a b : (mk s.val ⟶ mk n.val)) ↦ a ≫ inv b) first second).trans ?_
  let g : (mk s.val ⟶ mk n.val) := .mk q
  exact congrArg (fun z : (mk n.val ⟶ mk s.val) ↦ (Path.Homotopic.Quotient.mk p :
    (mk s.val ⟶ mk n.val)) ≫ z)
    (Groupoid.inv_eq_inv g).symm

end SuspensionBasis
end
