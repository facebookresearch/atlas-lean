/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Iterated coequalizer presentations

Compatible families of relations can be imposed successively or simultaneously.
The comparison and its inverse preserve every generator. This is an ordinary
colimit statement; no enrichment, tensor product, or weighted coend is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Limits.IteratedCoequalizer

universe uV vV uA uB

variable {V : Type uV} [Category.{vV} V]
variable {A : Type uA} {B : Type uB}

/-- Iterating compatible coequalizer presentations gives the simultaneous
quotient by both families of relations. -/
@[no_expose]
public noncomputable def fubiniIso
    (T : A × B → V)
    (BT : A × (B × B) → V)
    (b₀ : ∀ p, BT p ⟶ T (p.1, p.2.1))
    (b₁ : ∀ p, BT p ⟶ T (p.1, p.2.2))
    (R : (A × A) × B → V)
    (BR : (A × A) × (B × B) → V)
    (r₀ : ∀ p, BR p ⟶ R (p.1, p.2.1))
    (r₁ : ∀ p, BR p ⟶ R (p.1, p.2.2))
    (a₀ : ∀ p, R p ⟶ T (p.1.1, p.2))
    (a₁ : ∀ p, R p ⟶ T (p.1.2, p.2)) :
    let tT : A → B → V := fun a b ↦ T (a, b)
    let sT : A → B × B → V := fun a bb ↦ BT (a, bb)
    let lT (a : A) [HasCoproduct (sT a)] [HasCoproduct (tT a)] :
        (∐ sT a) ⟶ ∐ tT a :=
      Sigma.desc fun bb ↦ b₀ (a, bb) ≫ Sigma.ι (tT a) bb.1
    let rT (a : A) [HasCoproduct (sT a)] [HasCoproduct (tT a)] :
        (∐ sT a) ⟶ ∐ tT a :=
      Sigma.desc fun bb ↦ b₁ (a, bb) ≫ Sigma.ι (tT a) bb.2
    let tR : A × A → B → V := fun aa b ↦ R (aa, b)
    let sR : A × A → B × B → V := fun aa bb ↦ BR (aa, bb)
    let lR (aa : A × A) [HasCoproduct (sR aa)]
        [HasCoproduct (tR aa)] : (∐ sR aa) ⟶ ∐ tR aa :=
      Sigma.desc fun bb ↦ r₀ (aa, bb) ≫ Sigma.ι (tR aa) bb.1
    let rR (aa : A × A) [HasCoproduct (sR aa)]
        [HasCoproduct (tR aa)] : (∐ sR aa) ⟶ ∐ tR aa :=
      Sigma.desc fun bb ↦ r₁ (aa, bb) ≫ Sigma.ι (tR aa) bb.2
    ∀ [∀ a, HasCoproduct (sT a)] [∀ a, HasCoproduct (tT a)]
      [∀ a, HasCoequalizer (lT a) (rT a)]
      [∀ aa, HasCoproduct (sR aa)] [∀ aa, HasCoproduct (tR aa)]
      [∀ aa, HasCoequalizer (lR aa) (rR aa)],
      let KT : A → V := fun a ↦ coequalizer (lT a) (rT a)
      let jT : ∀ a b, T (a, b) ⟶ KT a := fun a b ↦
        Sigma.ι (tT a) b ≫ coequalizer.π (lT a) (rT a)
      let KR : A × A → V := fun aa ↦ coequalizer (lR aa) (rR aa)
      ∀ (h₀ : ∀ aa bb,
          (r₀ (aa, bb) ≫ a₀ (aa, bb.1)) ≫ jT aa.1 bb.1 =
            (r₁ (aa, bb) ≫ a₀ (aa, bb.2)) ≫ jT aa.1 bb.2)
        (h₁ : ∀ aa bb,
          (r₀ (aa, bb) ≫ a₁ (aa, bb.1)) ≫ jT aa.2 bb.1 =
            (r₁ (aa, bb) ≫ a₁ (aa, bb.2)) ≫ jT aa.2 bb.2),
        let ā₀ : ∀ aa, KR aa ⟶ KT aa.1 := fun aa ↦
          coequalizer.desc
            (Sigma.desc fun b ↦ a₀ (aa, b) ≫ jT aa.1 b) (by
              apply Sigma.hom_ext
              intro bb
              simpa [lR, rR, Category.assoc] using h₀ aa bb)
        let ā₁ : ∀ aa, KR aa ⟶ KT aa.2 := fun aa ↦
          coequalizer.desc
            (Sigma.desc fun b ↦ a₁ (aa, b) ≫ jT aa.2 b) (by
              apply Sigma.hom_ext
              intro bb
              simpa [lR, rR, Category.assoc] using h₁ aa bb)
        let outerL [HasCoproduct KR] [HasCoproduct KT] :
            (∐ KR) ⟶ ∐ KT :=
          Sigma.desc fun aa ↦ ā₀ aa ≫ Sigma.ι KT aa.1
        let outerR [HasCoproduct KR] [HasCoproduct KT] :
            (∐ KR) ⟶ ∐ KT :=
          Sigma.desc fun aa ↦ ā₁ aa ≫ Sigma.ι KT aa.2
        let rel := Sum ((A × A) × B) (A × (B × B))
        let simSource : rel → V := Sum.elim R BT
        let simTarget : A × B → V := T
        let simL [HasCoproduct simSource] [HasCoproduct simTarget] :
            (∐ simSource) ⟶ ∐ simTarget :=
          Sigma.desc (Sum.rec (motive := fun r : rel => simSource r ⟶ ∐ simTarget)
            (fun p => a₀ p ≫ Sigma.ι simTarget (p.1.1, p.2))
            (fun p => b₀ p ≫ Sigma.ι simTarget (p.1, p.2.1)))
        let simR [HasCoproduct simSource] [HasCoproduct simTarget] :
            (∐ simSource) ⟶ ∐ simTarget :=
          Sigma.desc (Sum.rec (motive := fun r : rel => simSource r ⟶ ∐ simTarget)
            (fun p => a₁ p ≫ Sigma.ι simTarget (p.1.2, p.2))
            (fun p => b₁ p ≫ Sigma.ι simTarget (p.1, p.2.2)))
        ∀ [HasCoproduct KR] [HasCoproduct KT]
          [HasCoequalizer outerL outerR]
          [HasCoproduct simSource] [HasCoproduct simTarget]
          [HasCoequalizer simL simR],
          coequalizer outerL outerR ≅ coequalizer simL simR := by
  dsimp only
  intro _ _ _ _ _ _ h₀ h₁ _ _ _ _ _ _
  let tT : A → B → V := fun a b ↦ T (a, b)
  let sT : A → B × B → V := fun a bb ↦ BT (a, bb)
  let lT (a : A) [HasCoproduct (sT a)] [HasCoproduct (tT a)] :
      (∐ sT a) ⟶ ∐ tT a :=
    Sigma.desc fun bb ↦ b₀ (a, bb) ≫ Sigma.ι (tT a) bb.1
  let rT (a : A) [HasCoproduct (sT a)] [HasCoproduct (tT a)] :
      (∐ sT a) ⟶ ∐ tT a :=
    Sigma.desc fun bb ↦ b₁ (a, bb) ≫ Sigma.ι (tT a) bb.2
  let tR : A × A → B → V := fun aa b ↦ R (aa, b)
  let sR : A × A → B × B → V := fun aa bb ↦ BR (aa, bb)
  let lR (aa : A × A) [HasCoproduct (sR aa)]
      [HasCoproduct (tR aa)] : (∐ sR aa) ⟶ ∐ tR aa :=
    Sigma.desc fun bb ↦ r₀ (aa, bb) ≫ Sigma.ι (tR aa) bb.1
  let rR (aa : A × A) [HasCoproduct (sR aa)]
      [HasCoproduct (tR aa)] : (∐ sR aa) ⟶ ∐ tR aa :=
    Sigma.desc fun bb ↦ r₁ (aa, bb) ≫ Sigma.ι (tR aa) bb.2
  let KT : A → V := fun a ↦ coequalizer (lT a) (rT a)
  let jT (a : A) (b : B) : T (a, b) ⟶ KT a :=
    Sigma.ι (tT a) b ≫ coequalizer.π (lT a) (rT a)
  have conditionT (a : A) (b b' : B) :
      b₀ (a, (b, b')) ≫ jT a b = b₁ (a, (b, b')) ≫ jT a b' := by
    let bb : B × B := (b, b')
    have h := congrArg
      (fun k ↦ Sigma.ι (sT a) bb ≫ k)
      (coequalizer.condition (lT a) (rT a))
    simpa [bb, lT, rT, jT, Category.assoc] using h
  let KR : A × A → V := fun aa ↦ coequalizer (lR aa) (rR aa)
  let jR (aa : A × A) (b : B) : R (aa, b) ⟶ KR aa :=
    Sigma.ι (tR aa) b ≫ coequalizer.π (lR aa) (rR aa)
  let descT (a : A) {X : V} (k : ∀ b, T (a, b) ⟶ X)
      (h : ∀ bb, b₀ (a, bb) ≫ k bb.1 = b₁ (a, bb) ≫ k bb.2) :
      KT a ⟶ X :=
    coequalizer.desc (Sigma.desc k) (by
      apply Sigma.hom_ext
      intro bb
      simpa [lT, rT, Category.assoc] using h bb)
  have jT_desc (a : A) {X : V} (k : ∀ b, T (a, b) ⟶ X)
      (h : ∀ bb, b₀ (a, bb) ≫ k bb.1 = b₁ (a, bb) ≫ k bb.2)
      (b : B) : jT a b ≫ descT a k h = k b := by
    dsimp only [jT, descT]
    rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
  have homExtT (a : A) {X : V} {f g : KT a ⟶ X}
      (h : ∀ b, jT a b ≫ f = jT a b ≫ g) : f = g := by
    apply coequalizer.hom_ext
    apply Sigma.hom_ext
    intro b
    have hb := h b
    dsimp only [jT] at hb
    simpa only [Category.assoc] using hb
  let descR (aa : A × A) {X : V} (k : ∀ b, R (aa, b) ⟶ X)
      (h : ∀ bb, r₀ (aa, bb) ≫ k bb.1 = r₁ (aa, bb) ≫ k bb.2) :
      KR aa ⟶ X :=
    coequalizer.desc (Sigma.desc k) (by
      apply Sigma.hom_ext
      intro bb
      simpa [lR, rR, Category.assoc] using h bb)
  have jR_desc (aa : A × A) {X : V} (k : ∀ b, R (aa, b) ⟶ X)
      (h : ∀ bb, r₀ (aa, bb) ≫ k bb.1 = r₁ (aa, bb) ≫ k bb.2)
      (b : B) : jR aa b ≫ descR aa k h = k b := by
    dsimp only [jR, descR]
    rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
  have homExtR (aa : A × A) {X : V} {f g : KR aa ⟶ X}
      (h : ∀ b, jR aa b ≫ f = jR aa b ≫ g) : f = g := by
    apply coequalizer.hom_ext
    apply Sigma.hom_ext
    intro b
    have hb := h b
    dsimp only [jR] at hb
    simpa only [Category.assoc] using hb
  have h₀' (aa : A × A) (bb : B × B) :
      r₀ (aa, bb) ≫ (a₀ (aa, bb.1) ≫ jT aa.1 bb.1) =
        r₁ (aa, bb) ≫ (a₀ (aa, bb.2) ≫ jT aa.1 bb.2) := by
    simpa [tT, lT, rT, jT, Category.assoc] using h₀ aa bb
  have h₁' (aa : A × A) (bb : B × B) :
      r₀ (aa, bb) ≫ (a₁ (aa, bb.1) ≫ jT aa.2 bb.1) =
        r₁ (aa, bb) ≫ (a₁ (aa, bb.2) ≫ jT aa.2 bb.2) := by
    simpa [tT, lT, rT, jT, Category.assoc] using h₁ aa bb
  let ā₀ (aa : A × A) : KR aa ⟶ KT aa.1 :=
    descR aa (fun b ↦ a₀ (aa, b) ≫ jT aa.1 b) (h₀' aa)
  let ā₁ (aa : A × A) : KR aa ⟶ KT aa.2 :=
    descR aa (fun b ↦ a₁ (aa, b) ≫ jT aa.2 b) (h₁' aa)
  have jR_ā₀ (aa : A × A) (b : B) :
      jR aa b ≫ ā₀ aa = a₀ (aa, b) ≫ jT aa.1 b := by
    dsimp only [ā₀]
    exact jR_desc aa (fun b ↦ a₀ (aa, b) ≫ jT aa.1 b) (h₀' aa) b
  have jR_ā₁ (aa : A × A) (b : B) :
      jR aa b ≫ ā₁ aa = a₁ (aa, b) ≫ jT aa.2 b := by
    dsimp only [ā₁]
    exact jR_desc aa (fun b ↦ a₁ (aa, b) ≫ jT aa.2 b) (h₁' aa) b
  let outerL [HasCoproduct KR] [HasCoproduct KT] :
      (∐ KR) ⟶ ∐ KT :=
    Sigma.desc fun aa ↦ ā₀ aa ≫ Sigma.ι KT aa.1
  let outerR [HasCoproduct KR] [HasCoproduct KT] :
      (∐ KR) ⟶ ∐ KT :=
    Sigma.desc fun aa ↦ ā₁ aa ≫ Sigma.ι KT aa.2
  let nested : V := coequalizer outerL outerR
  let jO (a : A) : KT a ⟶ nested :=
    Sigma.ι KT a ≫ coequalizer.π outerL outerR
  have conditionO (a a' : A) :
      ā₀ (a, a') ≫ jO a = ā₁ (a, a') ≫ jO a' := by
    have h := congrArg
      (fun k ↦ Sigma.ι KR (a, a') ≫ k)
      (coequalizer.condition outerL outerR)
    simp only [outerL, outerR] at h
    conv_lhs at h =>
      rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc]
    conv_rhs at h =>
      rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc]
    simpa only [jO] using h
  let descO {X : V} (k : ∀ a, KT a ⟶ X)
      (h : ∀ aa, ā₀ aa ≫ k aa.1 = ā₁ aa ≫ k aa.2) :
      nested ⟶ X :=
    coequalizer.desc (Sigma.desc k) (by
      apply Sigma.hom_ext
      intro aa
      simpa [outerL, outerR, Category.assoc] using h aa)
  have jO_desc {X : V} (k : ∀ a, KT a ⟶ X)
      (h : ∀ aa, ā₀ aa ≫ k aa.1 = ā₁ aa ≫ k aa.2)
      (a : A) : jO a ≫ descO k h = k a := by
    dsimp only [jO, descO]
    rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
  have homExtO {X : V} {f g : nested ⟶ X}
      (h : ∀ a, jO a ≫ f = jO a ≫ g) : f = g := by
    apply coequalizer.hom_ext
    apply Sigma.hom_ext
    intro a
    have ha := h a
    dsimp only [jO] at ha
    simpa only [Category.assoc] using ha
  let rel := Sum ((A × A) × B) (A × (B × B))
  let simSource : rel → V := Sum.elim R BT
  let simTarget : A × B → V := T
  let simL [HasCoproduct simSource] [HasCoproduct simTarget] :
      (∐ simSource) ⟶ ∐ simTarget :=
    Sigma.desc (Sum.rec (motive := fun r : rel => simSource r ⟶ ∐ simTarget)
      (fun p => a₀ p ≫ Sigma.ι simTarget (p.1.1, p.2))
      (fun p => b₀ p ≫ Sigma.ι simTarget (p.1, p.2.1)))
  let simR [HasCoproduct simSource] [HasCoproduct simTarget] :
      (∐ simSource) ⟶ ∐ simTarget :=
    Sigma.desc (Sum.rec (motive := fun r : rel => simSource r ⟶ ∐ simTarget)
      (fun p => a₁ p ≫ Sigma.ι simTarget (p.1.2, p.2))
      (fun p => b₁ p ≫ Sigma.ι simTarget (p.1, p.2.2)))
  let simultaneous : V := coequalizer simL simR
  let jS (a : A) (b : B) : T (a, b) ⟶ simultaneous :=
    Sigma.ι simTarget (a, b) ≫ coequalizer.π simL simR
  have conditionSA (a a' : A) (b : B) :
      a₀ ((a, a'), b) ≫ jS a b =
        a₁ ((a, a'), b) ≫ jS a' b := by
    let p : rel := .inl ((a, a'), b)
    have h := congrArg
      (fun k ↦ Sigma.ι simSource p ≫ k)
      (coequalizer.condition simL simR)
    simp only [simL, simR, p, Sigma.ι_comp_desc_assoc] at h
    calc
      _ = (a₀ ((a, a'), b) ≫ Sigma.ι simTarget (a, b)) ≫
          coequalizer.π simL simR := (Category.assoc _ _ _).symm
      _ = (a₁ ((a, a'), b) ≫ Sigma.ι simTarget (a', b)) ≫
          coequalizer.π simL simR := h
      _ = _ := Category.assoc _ _ _
  have conditionSB (a : A) (b b' : B) :
      b₀ (a, (b, b')) ≫ jS a b =
        b₁ (a, (b, b')) ≫ jS a b' := by
    let p : rel := .inr (a, (b, b'))
    have h := congrArg
      (fun k ↦ Sigma.ι simSource p ≫ k)
      (coequalizer.condition simL simR)
    simp only [simL, simR, p, Sigma.ι_comp_desc_assoc] at h
    calc
      _ = (b₀ (a, (b, b')) ≫ Sigma.ι simTarget (a, b)) ≫
          coequalizer.π simL simR := (Category.assoc _ _ _).symm
      _ = (b₁ (a, (b, b')) ≫ Sigma.ι simTarget (a, b')) ≫
          coequalizer.π simL simR := h
      _ = _ := Category.assoc _ _ _
  let descS {X : V} (k : ∀ a b, T (a, b) ⟶ X)
      (hA : ∀ aa b, a₀ (aa, b) ≫ k aa.1 b =
        a₁ (aa, b) ≫ k aa.2 b)
      (hB : ∀ a bb, b₀ (a, bb) ≫ k a bb.1 =
        b₁ (a, bb) ≫ k a bb.2) : simultaneous ⟶ X :=
    coequalizer.desc (Sigma.desc fun p ↦ k p.1 p.2) (by
      apply Sigma.hom_ext
      intro p
      rcases p with p | p
      · dsimp only [simL, simR]
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
        dsimp only
        change (a₀ p ≫ Sigma.ι simTarget (p.1.1, p.2)) ≫
            Sigma.desc (fun q => k q.1 q.2) =
          (a₁ p ≫ Sigma.ι simTarget (p.1.2, p.2)) ≫
            Sigma.desc (fun q => k q.1 q.2)
        simp only [Category.assoc, Sigma.ι_comp_desc]
        exact hA p.1 p.2
      · dsimp only [simL, simR]
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
        dsimp only
        change (b₀ p ≫ Sigma.ι simTarget (p.1, p.2.1)) ≫
            Sigma.desc (fun q => k q.1 q.2) =
          (b₁ p ≫ Sigma.ι simTarget (p.1, p.2.2)) ≫
            Sigma.desc (fun q => k q.1 q.2)
        simp only [Category.assoc, Sigma.ι_comp_desc]
        exact hB p.1 p.2)
  have jS_desc {X : V} (k : ∀ a b, T (a, b) ⟶ X)
      (hA : ∀ aa b, a₀ (aa, b) ≫ k aa.1 b =
        a₁ (aa, b) ≫ k aa.2 b)
      (hB : ∀ a bb, b₀ (a, bb) ≫ k a bb.1 =
        b₁ (a, bb) ≫ k a bb.2)
      (a : A) (b : B) : jS a b ≫ descS k hA hB = k a b := by
    dsimp only [jS, descS]
    rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
  have homExtS {X : V} {f g : simultaneous ⟶ X}
      (h : ∀ a b, jS a b ≫ f = jS a b ≫ g) : f = g := by
    apply coequalizer.hom_ext
    apply Sigma.hom_ext
    intro p
    have hp := h p.1 p.2
    dsimp only [jS] at hp
    simpa only [Category.assoc] using hp
  have simBalanceA (aa : A × A) (b : B) :
      a₀ (aa, b) ≫ (jT aa.1 b ≫ jO aa.1) =
        a₁ (aa, b) ≫ (jT aa.2 b ≫ jO aa.2) := by
    rw [← Category.assoc, ← jR_ā₀, Category.assoc,
      conditionO aa.1 aa.2, ← Category.assoc, jR_ā₁,
      Category.assoc]
  have simBalanceB (a : A) (bb : B × B) :
      b₀ (a, bb) ≫ (jT a bb.1 ≫ jO a) =
        b₁ (a, bb) ≫ (jT a bb.2 ≫ jO a) := by
    rw [← Category.assoc, conditionT]
    rw [Category.assoc]
  let simToNested : simultaneous ⟶ nested :=
    descS (fun a b ↦ jT a b ≫ jO a) simBalanceA simBalanceB
  have jS_simToNested (a : A) (b : B) :
      jS a b ≫ simToNested = jT a b ≫ jO a := by
    dsimp only [simToNested]
    exact jS_desc (fun a b ↦ jT a b ≫ jO a)
      simBalanceA simBalanceB a b
  have innerBalance (a : A) (bb : B × B) :
      b₀ (a, bb) ≫ jS a bb.1 = b₁ (a, bb) ≫ jS a bb.2 :=
    conditionSB a bb.1 bb.2
  let innerToSim (a : A) : KT a ⟶ simultaneous :=
    descT a (fun b ↦ jS a b) (innerBalance a)
  have jT_innerToSim (a : A) (b : B) :
      jT a b ≫ innerToSim a = jS a b := by
    dsimp only [innerToSim]
    exact jT_desc a (fun b ↦ jS a b) (innerBalance a) b
  have outerBalance (aa : A × A) :
      ā₀ aa ≫ innerToSim aa.1 = ā₁ aa ≫ innerToSim aa.2 := by
    apply homExtR aa
    intro b
    calc
      jR aa b ≫ (ā₀ aa ≫ innerToSim aa.1) =
          (jR aa b ≫ ā₀ aa) ≫ innerToSim aa.1 :=
        (Category.assoc _ _ _).symm
      _ = (a₀ (aa, b) ≫ jT aa.1 b) ≫ innerToSim aa.1 := by
        rw [jR_ā₀]
      _ = a₀ (aa, b) ≫ (jT aa.1 b ≫ innerToSim aa.1) :=
        Category.assoc _ _ _
      _ = a₀ (aa, b) ≫ jS aa.1 b := by rw [jT_innerToSim]
      _ = a₁ (aa, b) ≫ jS aa.2 b := conditionSA aa.1 aa.2 b
      _ = a₁ (aa, b) ≫ (jT aa.2 b ≫ innerToSim aa.2) := by
        rw [jT_innerToSim]
      _ = (a₁ (aa, b) ≫ jT aa.2 b) ≫ innerToSim aa.2 :=
        (Category.assoc _ _ _).symm
      _ = (jR aa b ≫ ā₁ aa) ≫ innerToSim aa.2 := by
        rw [jR_ā₁]
      _ = jR aa b ≫ (ā₁ aa ≫ innerToSim aa.2) :=
        Category.assoc _ _ _
  let nestedToSim : nested ⟶ simultaneous :=
    descO innerToSim outerBalance
  have jO_nestedToSim (a : A) :
      jO a ≫ nestedToSim = innerToSim a := by
    dsimp only [nestedToSim]
    exact jO_desc innerToSim outerBalance a
  exact
    { hom := nestedToSim
      inv := simToNested
      hom_inv_id := by
        apply homExtO
        intro a
        rw [Category.comp_id]
        rw [← Category.assoc, jO_nestedToSim]
        apply homExtT a
        intro b
        rw [← Category.assoc, jT_innerToSim, jS_simToNested]
      inv_hom_id := by
        apply homExtS
        intro a b
        rw [Category.comp_id]
        rw [← Category.assoc, jS_simToNested, Category.assoc,
          jO_nestedToSim, jT_innerToSim] }

/-- Both directions of the iterated-presentation isomorphism preserve generators. -/
public theorem fubiniIso_generators
    (T : A × B → V)
    (BT : A × (B × B) → V)
    (b₀ : ∀ p, BT p ⟶ T (p.1, p.2.1))
    (b₁ : ∀ p, BT p ⟶ T (p.1, p.2.2))
    (R : (A × A) × B → V)
    (BR : (A × A) × (B × B) → V)
    (r₀ : ∀ p, BR p ⟶ R (p.1, p.2.1))
    (r₁ : ∀ p, BR p ⟶ R (p.1, p.2.2))
    (a₀ : ∀ p, R p ⟶ T (p.1.1, p.2))
    (a₁ : ∀ p, R p ⟶ T (p.1.2, p.2)) :
    let tT : A → B → V := fun a b ↦ T (a, b)
    let sT : A → B × B → V := fun a bb ↦ BT (a, bb)
    let lT (a : A) [HasCoproduct (sT a)] [HasCoproduct (tT a)] :
        (∐ sT a) ⟶ ∐ tT a :=
      Sigma.desc fun bb ↦ b₀ (a, bb) ≫ Sigma.ι (tT a) bb.1
    let rT (a : A) [HasCoproduct (sT a)] [HasCoproduct (tT a)] :
        (∐ sT a) ⟶ ∐ tT a :=
      Sigma.desc fun bb ↦ b₁ (a, bb) ≫ Sigma.ι (tT a) bb.2
    let tR : A × A → B → V := fun aa b ↦ R (aa, b)
    let sR : A × A → B × B → V := fun aa bb ↦ BR (aa, bb)
    let lR (aa : A × A) [HasCoproduct (sR aa)]
        [HasCoproduct (tR aa)] : (∐ sR aa) ⟶ ∐ tR aa :=
      Sigma.desc fun bb ↦ r₀ (aa, bb) ≫ Sigma.ι (tR aa) bb.1
    let rR (aa : A × A) [HasCoproduct (sR aa)]
        [HasCoproduct (tR aa)] : (∐ sR aa) ⟶ ∐ tR aa :=
      Sigma.desc fun bb ↦ r₁ (aa, bb) ≫ Sigma.ι (tR aa) bb.2
    ∀ [∀ a, HasCoproduct (sT a)] [∀ a, HasCoproduct (tT a)]
      [∀ a, HasCoequalizer (lT a) (rT a)]
      [∀ aa, HasCoproduct (sR aa)] [∀ aa, HasCoproduct (tR aa)]
      [∀ aa, HasCoequalizer (lR aa) (rR aa)],
      let KT : A → V := fun a ↦ coequalizer (lT a) (rT a)
      let jT : ∀ a b, T (a, b) ⟶ KT a := fun a b ↦
        Sigma.ι (tT a) b ≫ coequalizer.π (lT a) (rT a)
      let KR : A × A → V := fun aa ↦ coequalizer (lR aa) (rR aa)
      ∀ (h₀ : ∀ aa bb,
          (r₀ (aa, bb) ≫ a₀ (aa, bb.1)) ≫ jT aa.1 bb.1 =
            (r₁ (aa, bb) ≫ a₀ (aa, bb.2)) ≫ jT aa.1 bb.2)
        (h₁ : ∀ aa bb,
          (r₀ (aa, bb) ≫ a₁ (aa, bb.1)) ≫ jT aa.2 bb.1 =
            (r₁ (aa, bb) ≫ a₁ (aa, bb.2)) ≫ jT aa.2 bb.2),
        let ā₀ : ∀ aa, KR aa ⟶ KT aa.1 := fun aa ↦
          coequalizer.desc
            (Sigma.desc fun b ↦ a₀ (aa, b) ≫ jT aa.1 b) (by
              apply Sigma.hom_ext
              intro bb
              simpa [lR, rR, Category.assoc] using h₀ aa bb)
        let ā₁ : ∀ aa, KR aa ⟶ KT aa.2 := fun aa ↦
          coequalizer.desc
            (Sigma.desc fun b ↦ a₁ (aa, b) ≫ jT aa.2 b) (by
              apply Sigma.hom_ext
              intro bb
              simpa [lR, rR, Category.assoc] using h₁ aa bb)
        let outerL [HasCoproduct KR] [HasCoproduct KT] :
            (∐ KR) ⟶ ∐ KT :=
          Sigma.desc fun aa ↦ ā₀ aa ≫ Sigma.ι KT aa.1
        let outerR [HasCoproduct KR] [HasCoproduct KT] :
            (∐ KR) ⟶ ∐ KT :=
          Sigma.desc fun aa ↦ ā₁ aa ≫ Sigma.ι KT aa.2
        let rel := Sum ((A × A) × B) (A × (B × B))
        let simSource : rel → V := Sum.elim R BT
        let simTarget : A × B → V := T
        let simL [HasCoproduct simSource] [HasCoproduct simTarget] :
            (∐ simSource) ⟶ ∐ simTarget :=
          Sigma.desc (Sum.rec (motive := fun r : rel => simSource r ⟶ ∐ simTarget)
            (fun p => a₀ p ≫ Sigma.ι simTarget (p.1.1, p.2))
            (fun p => b₀ p ≫ Sigma.ι simTarget (p.1, p.2.1)))
        let simR [HasCoproduct simSource] [HasCoproduct simTarget] :
            (∐ simSource) ⟶ ∐ simTarget :=
          Sigma.desc (Sum.rec (motive := fun r : rel => simSource r ⟶ ∐ simTarget)
            (fun p => a₁ p ≫ Sigma.ι simTarget (p.1.2, p.2))
            (fun p => b₁ p ≫ Sigma.ι simTarget (p.1, p.2.2)))
        ∀ [HasCoproduct KR] [HasCoproduct KT]
          [HasCoequalizer outerL outerR]
          [HasCoproduct simSource] [HasCoproduct simTarget]
          [HasCoequalizer simL simR],
          let e := fubiniIso T BT b₀ b₁ R BR r₀ r₁ a₀ a₁ h₀ h₁
          ∀ a b,
            ((jT a b ≫ (Sigma.ι KT a ≫ coequalizer.π outerL outerR)) ≫ e.hom =
                Sigma.ι simTarget (a, b) ≫ coequalizer.π simL simR) ∧
              ((Sigma.ι simTarget (a, b) ≫ coequalizer.π simL simR) ≫ e.inv =
                jT a b ≫ (Sigma.ι KT a ≫ coequalizer.π outerL outerR)) := by
  dsimp only
  intro _ _ _ _ _ _ h₀ h₁ _ _ _ _ _ _ a b
  constructor
  · dsimp only [fubiniIso, id]
    simp only [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]
  · dsimp only [fubiniIso, id]
    simp only [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]


end CategoryTheory.Limits.IteratedCoequalizer
