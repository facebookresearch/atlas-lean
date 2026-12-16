/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Congruences.Varieties
public import Cslib.Computability.Languages.RegularLanguage

/-!
# Eilenberg's variety theorem

Varieties of regular languages correspond to pseudovarieties of finite monoids.
The proof describes syntactic fibers by finite Boolean combinations of two-sided
quotients and uses inverse word morphisms to transfer recognition between alphabets.

Source: Eilenberg, "Automata, Languages, and Machines" Vol. B (1976), Chapter IV, Theorem 3.1.
Source: Pin, "Mathematical Foundations of Automata Theory", Chapter VII, Theorem VII.2.1.
-/

@[expose] public section

namespace Cslib.Language.EilenbergCorrespondenceWanted

open scoped Computability

private theorem variety_inter
    {V : ∀ {α : Type} [Finite α], Language α → Prop} (hV : IsVariety V)
    {α : Type} [Finite α] {L K : Language α} (hL : V L) (hK : V K) : V (L ⊓ K) := by
  have h := hV.2.2.1 (hV.2.2.2.1 (hV.2.2.1 hL) (hV.2.2.1 hK))
  have he : (Lᶜ + Kᶜ)ᶜ = L ⊓ K := by
    ext w
    change ¬ (w ∉ L ∨ w ∉ K) ↔ w ∈ L ∧ w ∈ K
    simp only [not_or, not_not]
  rwa [he] at h

private theorem variety_all
    {V : ∀ {α : Type} [Finite α], Language α → Prop} (hV : IsVariety V)
    {α β : Type} [Finite α] (s : Finset β) (K : β → Language α)
    (hK : ∀ i ∈ s, V (K i)) : V {w | ∀ i ∈ s, w ∈ K i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert hV.2.2.1 (hV.1 (α := α)) using 1
    apply iff_of_eq
    congr 1
    ext w
    change (∀ i ∈ (∅ : Finset β), w ∈ K i) ↔ ¬ False
    simp
  | @insert i s hi ih =>
    have h := variety_inter hV (hK i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hK j (Finset.mem_insert_of_mem hj)))
    convert h using 1
    apply iff_of_eq
    congr 1
    ext w
    change (∀ j ∈ insert i s, w ∈ K j) ↔ (w ∈ K i ∧ ∀ j ∈ s, w ∈ K j)
    simp

private theorem variety_any
    {V : ∀ {α : Type} [Finite α], Language α → Prop} (hV : IsVariety V)
    {α β : Type} [Finite α] (s : Finset β) (K : β → Language α)
    (hK : ∀ i ∈ s, V (K i)) : V {w | ∃ i ∈ s, w ∈ K i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert hV.1 (α := α) using 1
    apply iff_of_eq
    congr 1
    ext w
    change (∃ i ∈ (∅ : Finset β), w ∈ K i) ↔ False
    simp
  | @insert i s hi ih =>
    have h := hV.2.2.2.1 (hK i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hK j (Finset.mem_insert_of_mem hj)))
    convert h using 1
    apply iff_of_eq
    congr 1
    ext w
    change (∃ j ∈ insert i s, w ∈ K j) ↔ (w ∈ K i ∨ ∃ j ∈ s, w ∈ K j)
    simp

private theorem syntactic_fiber
    {V : ∀ {α : Type} [Finite α], Language α → Prop} (hV : IsVariety V)
    {α : Type} [Finite α] {L : Language α} [Finite (SyntacticMonoid L)]
    (hL : V L) (m : SyntacticMonoid L) :
    V {w | syntacticMorphism L (FreeMonoid.ofList w) = m} := by
  classical
  let _ := Fintype.ofFinite (SyntacticMonoid L)
  obtain ⟨x, hx⟩ := syntacticMorphism_surjective L m
  have tests : ∀ q : SyntacticMonoid L, ∃ K : Language α,
      V K ∧ (∀ z, syntacticMorphism L z = m → FreeMonoid.toList z ∈ K) ∧
      (∀ z, syntacticMorphism L z = q → FreeMonoid.toList z ∈ K → q = m) := by
    intro q
    by_cases hq : q = m
    · refine ⟨(0 : Language α)ᶜ, hV.2.2.1 hV.1, ?_, ?_⟩
      · intro z hz
        change ¬ False
        exact not_false
      · intro z hz hmem
        exact hq
    · obtain ⟨y, hy⟩ := syntacticMorphism_surjective L q
      have hrel : ¬ syntacticRel L x y := by
        intro hr
        exact hq (hy.symm.trans ((syntacticMorphism_eq_iff L x y).mpr hr).symm |>.trans hx)
      obtain ⟨u, hu⟩ := not_forall.mp hrel
      obtain ⟨v, huv⟩ := not_forall.mp hu
      let D := rightQuotient (L.leftQuotient (FreeMonoid.toList u)) (FreeMonoid.toList v)
      have hD : V D := hV.2.2.2.2.2.1 (hV.2.2.2.2.1 hL)
      have memD : ∀ z : FreeMonoid α,
          FreeMonoid.toList z ∈ D ↔ FreeMonoid.toList (u * z * v) ∈ L := by
        intro z
        change u.toList ++ (z.toList ++ v.toList) ∈ L ↔ _
        simp only [FreeMonoid.toList_mul, List.append_assoc]
      have hm : ∀ z, syntacticMorphism L z = m →
          (FreeMonoid.toList z ∈ D ↔ FreeMonoid.toList x ∈ D) := by
        intro z hz
        rw [memD, memD]
        exact ((syntacticMorphism_eq_iff L z x).mp (hz.trans hx.symm)) u v
      have hq' : ∀ z, syntacticMorphism L z = q →
          (FreeMonoid.toList z ∈ D ↔ FreeMonoid.toList y ∈ D) := by
        intro z hz
        rw [memD, memD]
        exact ((syntacticMorphism_eq_iff L z y).mp (hz.trans hy.symm)) u v
      have hdifferent : ¬ (FreeMonoid.toList x ∈ D ↔ FreeMonoid.toList y ∈ D) := by
        simpa only [memD] using huv
      by_cases hxd : FreeMonoid.toList x ∈ D
      · have hyd : FreeMonoid.toList y ∉ D := fun hyd ↦ hdifferent ⟨fun _ ↦ hyd, fun _ ↦ hxd⟩
        refine ⟨D, hD, fun z hz ↦ (hm z hz).mpr hxd, ?_⟩
        intro z hz hmem
        exact False.elim (hyd ((hq' z hz).mp hmem))
      · have hyd : FreeMonoid.toList y ∈ D := by
          by_contra hn
          exact hdifferent ⟨fun h ↦ False.elim (hxd h), fun h ↦ False.elim (hn h)⟩
        refine ⟨Dᶜ, hV.2.2.1 hD, ?_, ?_⟩
        · intro z hz hmem
          exact hxd ((hm z hz).mp hmem)
        · intro z hz hmem
          exact False.elim (hmem ((hq' z hz).mpr hyd))
  choose K hK hm hq using tests
  have h := variety_all hV Finset.univ K (fun q _ ↦ hK q)
  convert h using 1
  apply iff_of_eq
  congr 1
  ext w
  constructor
  · intro hw q hqu
    exact hm q (FreeMonoid.ofList w) hw
  · intro hw
    exact hq (syntacticMorphism L (FreeMonoid.ofList w)) (FreeMonoid.ofList w) rfl
      (hw _ (Finset.mem_univ _))

private def recognizedLanguages
    (V : ∀ {α : Type} [Finite α], Language α → Prop)
    (M : Type) [Monoid M] : Prop :=
  ∀ {α : Type} [Finite α] (f : FreeMonoid α →* M) (A : Set M),
    V {w | f (FreeMonoid.ofList w) ∈ A}

private theorem recognized_syntactic
    {V : ∀ {α : Type} [Finite α], Language α → Prop} (hV : IsVariety V)
    {α : Type} [Finite α] {L : Language α} [Finite (SyntacticMonoid L)]
    (hL : V L) : recognizedLanguages V (SyntacticMonoid L) := by
  classical
  let _ := Fintype.ofFinite (SyntacticMonoid L)
  intro β _ f A
  let s := Finset.univ.filter (fun m ↦ m ∈ A)
  have h := variety_any hV s
    (fun m ↦ {w | syntacticMorphism L (FreeMonoid.ofList w) = m})
    (fun m _ ↦ syntactic_fiber hV hL m)
  have hA : V {w | syntacticMorphism L (FreeMonoid.ofList w) ∈ A} := by
    convert h using 1
    apply iff_of_eq
    congr 1
    ext w
    change syntacticMorphism L (FreeMonoid.ofList w) ∈ A ↔
      ∃ i ∈ s, syntacticMorphism L (FreeMonoid.ofList w) = i
    simp [s]
  let φ : FreeMonoid β →* FreeMonoid α :=
    FreeMonoid.lift (fun b ↦
      Classical.choose (syntacticMorphism_surjective L (f (FreeMonoid.of b))))
  have hφ : (syntacticMorphism L).comp φ = f := by
    ext b
    exact Classical.choose_spec (syntacticMorphism_surjective L (f (FreeMonoid.of b)))
  have hp := hV.2.2.2.2.2.2 hA (φ := φ)
  convert hp using 1
  apply iff_of_eq
  congr 1
  ext w
  change f (FreeMonoid.ofList w) ∈ A ↔ syntacticMorphism L (φ (FreeMonoid.ofList w)) ∈ A
  rw [← MonoidHom.comp_apply, hφ]

private theorem recognized_pseudovariety
    {V : ∀ {α : Type} [Finite α], Language α → Prop} (hV : IsVariety V) :
    IsPseudovariety (fun M [Monoid M] [Finite M] ↦ recognizedLanguages V M) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ f A
    by_cases ha : (1 : PUnit) ∈ A
    · have he : ({w | f (FreeMonoid.ofList w) ∈ A} : Language α) = (0 : Language α)ᶜ := by
        ext w
        change f (FreeMonoid.ofList w) ∈ A ↔ ¬ False
        rw [Subsingleton.elim (f (FreeMonoid.ofList w)) 1]
        simp only [ha, not_false_eq_true]
      rw [he]
      exact hV.2.2.1 hV.1
    · have he : ({w | f (FreeMonoid.ofList w) ∈ A} : Language α) = (0 : Language α) := by
        ext w
        change f (FreeMonoid.ofList w) ∈ A ↔ False
        rw [Subsingleton.elim (f (FreeMonoid.ofList w)) 1]
        simp only [ha]
      rw [he]
      exact hV.1
  · intro M _ _ hM S α _ f A
    have h := hM (S.subtype.comp f) (Subtype.val '' A)
    convert h using 1
    apply iff_of_eq
    congr 1
    ext w
    change f (FreeMonoid.ofList w) ∈ A ↔ ↑(f (FreeMonoid.ofList w)) ∈ Subtype.val '' A
    constructor
    · intro hw
      exact ⟨f (FreeMonoid.ofList w), hw, rfl⟩
    · rintro ⟨x, hx, he⟩
      exact (Subtype.ext he) ▸ hx
  · intro M N _ _ _ _ g hg hM α _ f A
    let φ : FreeMonoid α →* M :=
      FreeMonoid.lift (fun a ↦ Classical.choose (hg (f (FreeMonoid.of a))))
    have hφ : g.comp φ = f := by
      ext a
      exact Classical.choose_spec (hg (f (FreeMonoid.of a)))
    have h := hM φ (g ⁻¹' A)
    convert h using 1
    apply iff_of_eq
    congr 1
    ext w
    change f (FreeMonoid.ofList w) ∈ A ↔ g (φ (FreeMonoid.ofList w)) ∈ A
    rw [← MonoidHom.comp_apply, hφ]
  · intro M N _ _ _ _ hM hN α _ f A
    let _ := Fintype.ofFinite (M × N)
    let s := Finset.univ.filter (fun p ↦ p ∈ A)
    let K : M × N → Language α := fun p ↦
      {w | (f (FreeMonoid.ofList w)).1 = p.1} ⊓
        {w | (f (FreeMonoid.ofList w)).2 = p.2}
    have hK : ∀ p, V (K p) := by
      intro p
      exact variety_inter hV (hM ((MonoidHom.fst M N).comp f) {p.1})
        (hN ((MonoidHom.snd M N).comp f) {p.2})
    have h := variety_any hV s K (fun p _ ↦ hK p)
    convert h using 1
    apply iff_of_eq
    congr 1
    ext w
    change f (FreeMonoid.ofList w) ∈ A ↔
      ∃ p ∈ s, (f (FreeMonoid.ofList w)).1 = p.1 ∧ (f (FreeMonoid.ofList w)).2 = p.2
    constructor
    · intro hw
      exact ⟨f (FreeMonoid.ofList w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl, rfl⟩
    · rintro ⟨p, hp, h₁, h₂⟩
      rw [Prod.ext h₁ h₂]
      exact (Finset.mem_filter.mp hp).2

private theorem variety_of_recognizer
    {V : ∀ {α : Type} [Finite α], Language α → Prop}
    {P : ∀ (M : Type), [Monoid M] → [Finite M] → Prop} (hP : IsPseudovariety P)
    (hiff : ∀ {α : Type} [Finite α] {L : Language α} [Finite (SyntacticMonoid L)],
      V L ↔ P (SyntacticMonoid L))
    {α M : Type} [Finite α] [Monoid M] [Finite M] {L : Language α}
    (f : FreeMonoid α →* M) (A : Set M) (hrec : Recognizes L f A) (hM : P M) : V L := by
  let _ := finite_syntacticMonoid_of_recognizer f A hrec
  exact hiff.mpr (hP.2.2.1 (MonoidHom.mrange f) (SyntacticMonoid L)
    (recognizerImageToSyntactic f A hrec) (recognizerImageToSyntactic_surjective f A hrec)
    (hP.2.1 M hM (MonoidHom.mrange f)))

/-- **Eilenberg's variety theorem.** Source: Eilenberg, "Automata, Languages, and Machines"
Vol. B (1976), Chapter IV, Theorem 3.1. -/
public theorem eilenberg_correspondence
    {V : ∀ {α : Type} [Finite α], Language α → Prop} :
    IsVariety V ↔ ∃ P : ∀ (M : Type), [Monoid M] → [Finite M] → Prop,
      IsPseudovariety P ∧
        (∀ {α : Type} [Finite α] {L : Language α}, V L → L.IsRegular) ∧
        ∀ {α : Type} [Finite α] {L : Language α} [Finite (SyntacticMonoid L)],
          V L ↔ P (SyntacticMonoid L)
    := by
  classical
  constructor
  · intro hV
    refine ⟨fun M [Monoid M] [Finite M] ↦ recognizedLanguages V M,
      recognized_pseudovariety hV, hV.2.1, ?_⟩
    intro α _ L _
    constructor
    · exact recognized_syntactic hV
    · intro h
      have h' := h (syntacticMorphism L) (syntacticAccept L)
      have he : L =
          ({w | syntacticMorphism L (FreeMonoid.ofList w) ∈ syntacticAccept L} : Language α) := by
        ext w
        exact recognizes_syntacticMorphism L (FreeMonoid.ofList w)
      rwa [← he] at h'
  · rintro ⟨P, hP, hreg, hiff⟩
    refine ⟨?_, hreg, ?_, ?_, ?_, ?_, ?_⟩
    · intro α _
      exact variety_of_recognizer hP hiff (1 : FreeMonoid α →* PUnit) ∅
        (fun w ↦ Iff.rfl) hP.1
    · intro α _ L hL
      let _ := finite_syntacticMonoid_of_isRegular (hreg hL)
      exact variety_of_recognizer hP hiff (syntacticMorphism L) (syntacticAccept L)ᶜ
        (fun w ↦ not_congr (recognizes_syntacticMorphism L w)) (hiff.mp hL)
    · intro α _ L K hL hK
      let _ := finite_syntacticMonoid_of_isRegular (hreg hL)
      let _ := finite_syntacticMonoid_of_isRegular (hreg hK)
      exact variety_of_recognizer hP hiff ((syntacticMorphism L).prod (syntacticMorphism K))
        {p | p.1 ∈ syntacticAccept L ∨ p.2 ∈ syntacticAccept K}
        ((recognizes_syntacticMorphism L).union (recognizes_syntacticMorphism K))
        (hP.2.2.2 _ _ (hiff.mp hL) (hiff.mp hK))
    · intro α _ L w hL
      let _ := finite_syntacticMonoid_of_isRegular (hreg hL)
      exact variety_of_recognizer hP hiff (syntacticMorphism L)
        (leftQuotientAccept (syntacticMorphism L) (syntacticAccept L) w)
        ((recognizes_syntacticMorphism L).leftQuotient w) (hiff.mp hL)
    · intro α _ L w hL
      let _ := finite_syntacticMonoid_of_isRegular (hreg hL)
      exact variety_of_recognizer hP hiff (syntacticMorphism L)
        (rightQuotientAccept (syntacticMorphism L) (syntacticAccept L) w)
        ((recognizes_syntacticMorphism L).rightQuotient w) (hiff.mp hL)
    · intro α β _ _ L φ hL
      let _ := finite_syntacticMonoid_of_isRegular (hreg hL)
      exact variety_of_recognizer hP hiff (wordMorphismRecognizer φ L) (syntacticAccept L)
        (recognizes_wordMorphismRecognizer φ L) (hiff.mp hL)

end Cslib.Language.EilenbergCorrespondenceWanted
