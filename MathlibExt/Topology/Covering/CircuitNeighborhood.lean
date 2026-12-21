/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic

/-! # Common neighborhoods for towers of covering maps -/
public noncomputable section
open Set Function Topology Bundle
namespace CoveringCircuit
variable {E M B A : Type*} [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace B]
  [TopologicalSpace A]

private lemma slices {q : M → B} (hq : IsCoveringMap q) (b : B) :
    ∃ U : Set B,
      b ∈ U ∧
        IsOpen U ∧
          ∃ S : (q ⁻¹' { b }) → Set M,
            (∀ i, IsOpen (S i)) ∧
              (∀ i, InjOn q (S i)) ∧
                (∀ i, SurjOn q (S i) U) ∧
                  Pairwise (Disjoint on S) ∧ q ⁻¹' U ⊆ ⋃ i, S i := by
  classical
  obtain ⟨hd, U, hb, hU, hpre, H, hH⟩ := hq b; let _ := hd
  let S (i : q ⁻¹' { b }) := Subtype.val '' ((fun e : q ⁻¹' U ↦ (H e).2) ⁻¹' { i })
  refine
    ⟨U, hb, hU, S, fun i ↦
      hpre.isOpenMap_subtype_val _
        ((isOpen_discrete _).preimage (continuous_snd.comp H.continuous)),
      ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ eq
    exact
      congrArg Subtype.val
        (H.injective
          (Prod.ext (Subtype.ext ((hH e).trans (eq.trans (hH f).symm)))
            (he.trans hf.symm)))
  · intro i y hy; let e := H.symm (⟨y, hy⟩, i); refine ⟨e.val, ⟨e, ?_, rfl⟩, ?_⟩
    · change (H e).2 = i; rw [H.apply_symm_apply]
    · rw [← hH e, H.apply_symm_apply]
  · intro i j ne; apply Set.disjoint_left.mpr; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    exact
      ne
        (hu.symm.trans
          ((congrArg (fun t : q ⁻¹' U ↦ (H t).2) (Subtype.ext e.symm)).trans hv))
  · intro x hx; exact mem_iUnion.mpr ⟨(H ⟨x, hx⟩).2, ⟨⟨x, hx⟩, rfl, rfl⟩⟩

lemma finite_lower {p : E → M} {q : M → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (sp : Surjective p) (sq : Surjective q) (fin : ∀ b, Finite (q ⁻¹' { b })) :
    IsCoveringMap (q ∘ p) := by
  classical
  intro b; obtain ⟨U, hb, hU, S, so, si, ss, sd, sc⟩ := slices hq b
  let F := q ⁻¹' { b }; let _ : Finite F := fin b
  choose c hc ce using fun i : F ↦ ss i hb
  choose V hv vo T topen tinj tsur tdis tcov using fun i : F ↦ slices hp (c i)
  let W := U ∩ ⋂ i : F, q '' (S i ∩ V i)
  have wopen : IsOpen W :=
    hU.inter (isOpen_iInter_of_finite (fun i ↦ hq.isOpenMap _ ((so i).inter (vo i))))
  have wb : b ∈ W := ⟨hb, mem_iInter.mpr (fun i ↦ ⟨c i, ⟨hc i, hv i⟩, ce i⟩)⟩
  let J := Σ i : F, p ⁻¹' {c i}; let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  have nf : Nonempty F := by obtain ⟨x, h⟩ := sq b; exact ⟨⟨x, h⟩⟩
  have nj : Nonempty J := by
    let i := nf.some; obtain ⟨x, h⟩ := sp (c i)
    exact ⟨⟨i, ⟨x, h⟩⟩⟩
  let _ : Nonempty (B → E) := ⟨fun _ ↦ nj.some.2.val⟩
  let D (j : J) := T j.1 j.2 ∩ p ⁻¹' S j.1
  have dopen (j : J) : IsOpen (D j) := (topen ..).inter ((so _).preimage hp.continuous)
  have sur (j : J) : SurjOn (q ∘ p) (D j) W := by
    intro y hy
    obtain ⟨u, ⟨hu, hv'⟩, rfl⟩ := mem_iInter.mp hy.2 j.1
    obtain ⟨x, hx, rfl⟩ := tsur j.1 j.2 hv'; exact ⟨x, ⟨hx, hu⟩, rfl⟩
  have inj (j : J) : InjOn (q ∘ p) (D j) := fun _ hx _ hy e ↦
    tinj _ _ hx.1 hy.1 (si _ hx.2 hy.2 e)
  have dis : Pairwise (Disjoint on D) := by
    rintro ⟨i, j⟩ ⟨l, k⟩ ne; apply disjoint_left.mpr; intro x hx hy; by_cases e : i = l
    · subst l; exact (tdis i (fun eq ↦ ne (by cases eq; rfl))).le_bot ⟨hx.1, hy.1⟩
    · exact (sd e).le_bot ⟨hx.2, hy.2⟩
  have exh : (q ∘ p) ⁻¹' W ⊆ ⋃ j, D j := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (sc hx.1)
    obtain ⟨u, ⟨hu, hv'⟩, e⟩ := mem_iInter.mp hx.2 i; have eq : u = p x := si i hu hi e
    obtain ⟨j, hj⟩ := mem_iUnion.mp (tcov i (eq ▸ hv'))
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hj, hi⟩
  have iffO (j : J) {N : Set B} (h : N ⊆ W) : IsOpen N ↔ IsOpen ((q ∘ p) ⁻¹' N ∩ D j) := by
    refine ⟨fun o ↦ (o.preimage (hq.continuous.comp hp.continuous)).inter (dopen j), ?_⟩
    intro o
    have e : (q ∘ p) '' ((q ∘ p) ⁻¹' N ∩ D j) = N := by
      ext y; constructor
      · rintro ⟨x, ⟨hn, _⟩, rfl⟩; exact hn
      · intro hy; obtain ⟨x, hx, eq⟩ := sur j (h hy)
        exact ⟨x, ⟨show (q ∘ p) x ∈ N by rw [eq]; exact hy, hx⟩, eq⟩
    rw [← e]; exact (hq.isOpenMap.comp hp.isOpenMap) _ o
  exact
    (IsEvenlyCovered.of_trivialization (t :=
        wopen.trivializationDiscrete D W iffO inj sur dis exh)
        wb).to_isEvenlyCovered_preimage

omit [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace B] in
lemma finite_total {p : E → M} {q : M → B} (hp : ∀ y, Finite (p ⁻¹' { y }))
    (hq : ∀ b, Finite (q ⁻¹' { b })) (b : B) : Finite ((q ∘ p) ⁻¹' { b }) := by
  let f (e : (q ∘ p) ⁻¹' { b }) : Σ i : q ⁻¹' { b }, p ⁻¹' { i.val } :=
    ⟨⟨p e.val, e.property⟩, ⟨e.val, rfl⟩⟩
  exact
    Finite.of_injective f
      (fun x y h ↦
        Subtype.ext (congrArg (fun z : Σ i : q ⁻¹' { b }, p ⁻¹' { i.val } ↦ z.2.val) h))

lemma unique_path {p : E → M} {q : M → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (γ : C(unitInterval, B)) (e : E) (h : γ 0 = q (p e)) :
    ∃! L : C(unitInterval, E), (q ∘ p) ∘ L = γ ∧ L 0 = e := by
  let a := hq.liftPath γ (p e) h; let c := hq.liftPath_zero γ (p e) h
  let L := hp.liftPath a e c; have l : p ∘ L = a := hp.liftPath_lifts ..
  refine ⟨L, ⟨?_, hp.liftPath_zero ..⟩, ?_⟩
  · rw [comp_assoc, l]; exact hq.liftPath_lifts ..
  · rintro v ⟨eq, at0⟩; apply (hp.eq_liftPath_iff' c).mpr
    let u : C(unitInterval, M) := ⟨p ∘ v, hp.continuous.comp v.continuous⟩
    exact
      ⟨congrArg DFunLike.coe
          ((hq.eq_liftPath_iff' h).mpr
            (show q ∘ u = γ ∧ u 0 = p e from ⟨eq, congrArg p at0⟩)),
        at0⟩

private lemma chart_closes {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {p : E → B} {U : Set B} (H : p ⁻¹' U ≃ₜ U × D) (proj : ∀ e, (H e).1.val = p e.val)
    (l : C(unitInterval, E)) (inside : ∀ t, p (l t) ∈ U) (cl : p (l 1) = p (l 0)) :
    l 1 = l 0 := by
  let c : C(unitInterval, p ⁻¹' U) :=
    ⟨fun t ↦ ⟨l t, inside t⟩, l.continuous.subtype_mk _⟩
  have cc : Continuous (fun t ↦ (H (c t)).2) :=
    continuous_snd.comp (H.continuous.comp c.continuous)
  have eq :=
    ((IsLocallyConstant.iff_continuous _).mpr cc).apply_eq_of_preconnectedSpace 1 0
  exact
    congrArg Subtype.val
      (H.injective
        (Prod.ext (Subtype.ext ((proj (c 1)).trans (cl.trans (proj (c 0)).symm))) eq))

lemma closed_neighborhood {p : E → B} (hp : IsCoveringMap p) (b : B) :
    ∃ U : Set B,
      b ∈ U ∧
        IsOpen U ∧
          ∀ l : C(unitInterval, E), (∀ t, p (l t) ∈ U) → p (l 1) = p (l 0) → l 1 = l 0 := by
  obtain ⟨hd, U, hb, hU, _, H, hH⟩ := hp b; let _ := hd
  exact
    ⟨U, hb, hU, chart_closes H hH⟩


-- Coordinates and actual fibres of a base change.
/-- **The projection of a base change.** For continuous $f : A \to B$ and $p : E \to B$, the first
projection from the pullback `Function.Pullback f p` to $A$. -/
@[expose]
def forget (f : C(A, B)) (p : E → B) : C(Function.Pullback f p, A) :=
  ⟨Function.Pullback.fst, continuous_fst.comp continuous_subtype_val⟩

/-- **Fibres of a base change.** The fibre of `forget f p` over $a$ is in bijection with the fibre
of $p$ over $f(a)$, by the second coordinate. -/
def over_fibre (f : C(A, B)) (p : E → B) (a : A) : (forget f p) ⁻¹' { a } ≃ p ⁻¹' {f a} where
  toFun
    x :=
    ⟨x.val.val.2,
      x.val.property.symm.trans (congrArg f (show x.val.val.1 = a from x.property))⟩
  invFun x := ⟨⟨(a, x.val), x.property.symm⟩, rfl⟩
  left_inv
    x := by
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (show a = x.val.val.1 from x.property.symm) rfl
  right_inv _ := rfl

lemma over_cover (f : C(A, B)) {p : E → B} (hp : IsCoveringMap p) :
    IsCoveringMap (forget f p) := by
  let graph : Set (A × B) := {x | f x.1 = x.2}
  let projection := Prod.map (id : A → A) p
  let G : graph ≃ₜ A :=
    { toFun := fun x ↦ x.val.1
      invFun := fun a ↦ ⟨(a, f a), rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk f.continuous).subtype_mk _ }
  have cover : IsCoveringMap projection := (Homeomorph.refl A).isCoveringMap.prodMap hp
  exact (cover.restrictPreimage graph).homeomorph_comp G

end CoveringCircuit
