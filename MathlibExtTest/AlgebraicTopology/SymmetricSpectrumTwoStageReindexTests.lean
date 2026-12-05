/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumLevelEvaluation

/-!
# Consumer: transporting a two-stage history along reindexings of both batches

A two-stage history `X₀ → X₁ = pushout g₁ φ₁ → X₂ = pushout g₂ φ₂` of free boundary attachments is
compared with the history of the reindexed batches `(nⱼ ∘ eⱼ, mⱼ ∘ eⱼ)`, whose attaching maps are
`g₁' = rs₁ ≫ g₁` and `g₂' = rs₂ ≫ g₂ ≫ w₁⁻¹`. Here `rsⱼ` and `rtⱼ` are Mathlib's coproduct
reindexing isomorphisms. The comparison maps are Mathlib's `pushout.map`:
`w₁ : X₁' ⟶ X₁` with components `𝟙, rt₁, rs₁`, and `w₂ : X₂' ⟶ X₂` with components `w₁, rt₂, rs₂`.
Both are isomorphisms. The final root `inl₁ ≫ inl₂` is transported (`root_transport`), and so is
every final cofan leg of both stages: a stage-`2` cell `b` lands at cell `e₂ b` (`leg₂`), a
stage-`1` cell `a` lands at cell `e₁ a` (`leg₁`), and the source leg of stage `2` is transported
too (`srcLeg₂`). At every level, through the level-evaluation module, these equations hold after
evaluation and the reindexed families have level wedges. The inverse comparisons carry the
original root and original labelled cell legs back (`root_inv`, `leg₁_inv`, `leg₂_inv`), and
`inv w₁` is the `pushout.map` of the inverse reindexing isomorphisms (`inv_w₁_eq`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize levelEvaluation_preservesColimits

abbrev gen (n m : ℕ) : boundarySource n m ⟶ boundaryTarget n m :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).map (SSet.boundary m).ι

abbrev src {ι : Type} (n m : ι → ℕ) : ι → SymmetricSpectrum := fun i => boundarySource (n i) (m i)
abbrev tgt {ι : Type} (n m : ι → ℕ) : ι → SymmetricSpectrum := fun i => boundaryTarget (n i) (m i)

abbrev batch {ι : Type} (n m : ι → ℕ) : (∐ src n m) ⟶ ∐ tgt n m :=
  Limits.Sigma.map fun i => gen (n i) (m i)

/-- The compatibility obligation of `pushout.map` for a reindexed batch. -/
theorem batch_reindex {ι ι' : Type} (n m : ι → ℕ) (e : ι' ≃ ι) :
    batch (n ∘ e) (m ∘ e) ≫ (Sigma.reindex e (tgt n m)).hom =
      (Sigma.reindex e (src n m)).hom ≫ batch n m := by
  refine Sigma.hom_ext _ _ fun b => ?_
  rw [Sigma.ι_map_assoc]
  change gen _ _ ≫ Sigma.ι (tgt n m ∘ e) b ≫ (Sigma.reindex e (tgt n m)).hom =
    Sigma.ι (src n m ∘ e) b ≫ (Sigma.reindex e (src n m)).hom ≫ batch n m
  rw [Sigma.ι_reindex_hom, Sigma.ι_reindex_hom_assoc, Sigma.ι_map]

section TwoStage

variable {ι₁ ι₁' ι₂ ι₂' : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ) (e₁ : ι₁' ≃ ι₁)
  (e₂ : ι₂' ≃ ι₂) {X₀ : SymmetricSpectrum} (g₁ : (∐ src n₁ m₁) ⟶ X₀)
  (g₂ : (∐ src n₂ m₂) ⟶ pushout g₁ (batch n₁ m₁))

/-- The first reindexed attaching map and stage. -/
abbrev g₁' : (∐ src (n₁ ∘ e₁) (m₁ ∘ e₁)) ⟶ X₀ := (Sigma.reindex e₁ (src n₁ m₁)).hom ≫ g₁

/-- The first comparison `w₁ : X₁' ⟶ X₁`. -/
abbrev w₁ : pushout (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) ⟶ pushout g₁ (batch n₁ m₁) :=
  pushout.map _ _ _ _ (𝟙 X₀) (Sigma.reindex e₁ (tgt n₁ m₁)).hom
    (Sigma.reindex e₁ (src n₁ m₁)).hom (by simp) (batch_reindex n₁ m₁ e₁)

instance w₁_isIso : IsIso (w₁ n₁ m₁ e₁ g₁) := pushout.map_isIso _ _ _ _ _ _ _ _ _

/-- The second reindexed attaching map, into the reindexed first stage. -/
abbrev g₂' : (∐ src (n₂ ∘ e₂) (m₂ ∘ e₂)) ⟶
    pushout (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) :=
  (Sigma.reindex e₂ (src n₂ m₂)).hom ≫ g₂ ≫ inv (w₁ n₁ m₁ e₁ g₁)

theorem g₂'_w₁ : g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ ≫ w₁ n₁ m₁ e₁ g₁ =
    (Sigma.reindex e₂ (src n₂ m₂)).hom ≫ g₂ := by
  simp only [g₂', Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The second comparison `w₂ : X₂' ⟶ X₂`. -/
abbrev w₂ : pushout (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂)) ⟶
    pushout g₂ (batch n₂ m₂) :=
  pushout.map _ _ _ _ (w₁ n₁ m₁ e₁ g₁) (Sigma.reindex e₂ (tgt n₂ m₂)).hom
    (Sigma.reindex e₂ (src n₂ m₂)).hom (g₂'_w₁ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂)
    (batch_reindex n₂ m₂ e₂)

instance w₂_isIso : IsIso (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) := pushout.map_isIso _ _ _ _ _ _ _ _ _

@[reassoc]
theorem w₁_inl : pushout.inl _ _ ≫ w₁ n₁ m₁ e₁ g₁ = 𝟙 X₀ ≫ pushout.inl g₁ (batch n₁ m₁) :=
  pushout.inl_desc _ _ _

@[reassoc]
theorem w₁_inr : pushout.inr _ _ ≫ w₁ n₁ m₁ e₁ g₁ =
    (Sigma.reindex e₁ (tgt n₁ m₁)).hom ≫ pushout.inr g₁ (batch n₁ m₁) :=
  pushout.inr_desc _ _ _

@[reassoc]
theorem w₂_inl : pushout.inl _ _ ≫ w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ =
    w₁ n₁ m₁ e₁ g₁ ≫ pushout.inl g₂ (batch n₂ m₂) :=
  pushout.inl_desc _ _ _

@[reassoc]
theorem w₂_inr : pushout.inr _ _ ≫ w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ =
    (Sigma.reindex e₂ (tgt n₂ m₂)).hom ≫ pushout.inr g₂ (batch n₂ m₂) :=
  pushout.inr_desc _ _ _

/-- **Final root.** The reindexed root `inl₁' ≫ inl₂'` followed by `w₂` is the original root. -/
theorem root_transport :
    (pushout.inl (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) ≫
        pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂))) ≫
          w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ =
      pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂) := by
  rw [Category.assoc, w₂_inl, w₁_inl_assoc]

/-- **Stage-`2` cofan legs.** Each final cell `b` of the reindexed second batch lands at `e₂ b`. -/
theorem leg₂ (b : ι₂') :
    Sigma.ι (tgt (n₂ ∘ e₂) (m₂ ∘ e₂)) b ≫ pushout.inr _ _ ≫ w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ =
      Sigma.ι (tgt n₂ m₂) (e₂ b) ≫ pushout.inr g₂ (batch n₂ m₂) := by
  rw [w₂_inr, ← Category.assoc]
  exact congrArg (· ≫ _) (Sigma.ι_reindex_hom e₂ (tgt n₂ m₂) b)

/-- **Stage-`1` cofan legs into the final stage.** Each cell `a` of the reindexed first batch
lands at `e₁ a`. -/
theorem leg₁ (a : ι₁') :
    Sigma.ι (tgt (n₁ ∘ e₁) (m₁ ∘ e₁)) a ≫ pushout.inr _ _ ≫
        pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂)) ≫
          w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ =
      Sigma.ι (tgt n₁ m₁) (e₁ a) ≫ pushout.inr g₁ (batch n₁ m₁) ≫
        pushout.inl g₂ (batch n₂ m₂) := by
  rw [w₂_inl, w₁_inr_assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Sigma.ι_reindex_hom e₁ (tgt n₁ m₁) a)

/-- **Stage-`2` source legs.** The reindexed attaching map, followed by `w₁`, sends each source
injection `b` to the original source injection `e₂ b` followed by `g₂`. -/
theorem srcLeg₂ (b : ι₂') :
    Sigma.ι (src (n₂ ∘ e₂) (m₂ ∘ e₂)) b ≫ g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ ≫ w₁ n₁ m₁ e₁ g₁ =
      Sigma.ι (src n₂ m₂) (e₂ b) ≫ g₂ := by
  rw [g₂'_w₁, ← Category.assoc]
  exact congrArg (· ≫ _) (Sigma.ι_reindex_hom e₂ (src n₂ m₂) b)

variable (k : ℕ)

/-- The root, the stage-`1` legs and the stage-`2` legs after evaluation at level `k`. -/
theorem level_root :
    (SymmetricSpectrum.evaluation k).map
        (pushout.inl (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) ≫
          pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂))) ≫
        (SymmetricSpectrum.evaluation k).map (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      (SymmetricSpectrum.evaluation k).map
        (pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) := by
  rw [← Functor.map_comp, root_transport]

theorem level_leg₂ (b : ι₂') :
    (SymmetricSpectrum.evaluation k).map (Sigma.ι (tgt (n₂ ∘ e₂) (m₂ ∘ e₂)) b ≫
        pushout.inr _ _) ≫ (SymmetricSpectrum.evaluation k).map (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (tgt n₂ m₂) (e₂ b) ≫ pushout.inr g₂ (batch n₂ m₂)) := by
  rw [← Functor.map_comp, Category.assoc, leg₂]

theorem level_leg₁ (a : ι₁') :
    (SymmetricSpectrum.evaluation k).map (Sigma.ι (tgt (n₁ ∘ e₁) (m₁ ∘ e₁)) a ≫
        pushout.inr _ _ ≫
          pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂))) ≫
        (SymmetricSpectrum.evaluation k).map (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      (SymmetricSpectrum.evaluation k).map (Sigma.ι (tgt n₁ m₁) (e₁ a) ≫
        pushout.inr g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) := by
  rw [← Functor.map_comp, Category.assoc, Category.assoc, leg₁]

/-- The level image of the final comparison is an isomorphism, and the reindexed families of both
batches have level wedges. -/
example : IsIso ((SymmetricSpectrum.evaluation k).map (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂)) :=
  Functor.map_isIso _ _
example := levelCofan_isColimit (tgt (n₁ ∘ e₁) (m₁ ∘ e₁)) k
example := levelCofan_isColimit (tgt (n₂ ∘ e₂) (m₂ ∘ e₂)) k
example := level_isPushout (IsPushout.of_hasPushout
  (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂))) k

end TwoStage

section RoundTrip

variable {ι₁ ι₁' ι₂ ι₂' : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ) (e₁ : ι₁' ≃ ι₁)
  (e₂ : ι₂' ≃ ι₂) {X₀ : SymmetricSpectrum} (g₁ : (∐ src n₁ m₁) ⟶ X₀)
  (g₂ : (∐ src n₂ m₂) ⟶ pushout g₁ (batch n₁ m₁))

/-- The inverse comparison of the first stage is the `pushout.map` of the inverse reindexing
isomorphisms. -/
theorem inv_w₁_eq : inv (w₁ n₁ m₁ e₁ g₁) =
    pushout.map g₁ (batch n₁ m₁) (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) (𝟙 X₀)
      (Sigma.reindex e₁ (tgt n₁ m₁)).inv (Sigma.reindex e₁ (src n₁ m₁)).inv (by simp)
      (by rw [Iso.comp_inv_eq, Category.assoc, batch_reindex, Iso.inv_hom_id_assoc]) := by
  apply IsIso.inv_eq_of_hom_inv_id
  ext <;> simp

/-- **Root round trip.** The original root, followed by the inverse comparison, is the reindexed
root; and the two composites of `w₂` with its inverse fix both roots. -/
theorem root_inv :
    (pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) ≫
        inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      pushout.inl (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) ≫
        pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂)) := by
  rw [← root_transport, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem root_roundTrip :
    (pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) ≫
        inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) ≫ w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ =
      pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂) := by
  rw [IsIso.inv_hom_id, Category.comp_id]

/-- **Stage-`2` labelled cell round trip.** The original cell `e₂ b` returns to the reindexed
cell `b`. -/
theorem leg₂_inv (b : ι₂') :
    Sigma.ι (tgt n₂ m₂) (e₂ b) ≫ pushout.inr g₂ (batch n₂ m₂) ≫
        inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      Sigma.ι (tgt (n₂ ∘ e₂) (m₂ ∘ e₂)) b ≫ pushout.inr _ _ := by
  rw [← Category.assoc, ← leg₂, Category.assoc, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- **Stage-`1` labelled cell round trip into the final stage.** The original cell `e₁ a` returns
to the reindexed cell `a`. -/
theorem leg₁_inv (a : ι₁') :
    Sigma.ι (tgt n₁ m₁) (e₁ a) ≫ pushout.inr g₁ (batch n₁ m₁) ≫
        pushout.inl g₂ (batch n₂ m₂) ≫ inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      Sigma.ι (tgt (n₁ ∘ e₁) (m₁ ∘ e₁)) a ≫ pushout.inr _ _ ≫
        pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂)) := by
  simp only [← Category.assoc]
  rw [IsIso.comp_inv_eq]
  simp only [Category.assoc]
  exact (leg₁ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ a).symm

/-- Every original label is reached: each original cell is `e₂ b` for a unique reindexed `b`. -/
theorem leg₂_inv_surj (b₀ : ι₂) : ∃ b : ι₂', e₂ b = b₀ ∧
    Sigma.ι (tgt n₂ m₂) (e₂ b) ≫ pushout.inr g₂ (batch n₂ m₂) ≫
        inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) =
      Sigma.ι (tgt (n₂ ∘ e₂) (m₂ ∘ e₂)) b ≫ pushout.inr _ _ :=
  ⟨e₂.symm b₀, e₂.apply_symm_apply b₀, leg₂_inv n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂ _⟩

variable (k : ℕ)

/-- The root and both labelled cell round trips after evaluation at level `k`. -/
theorem level_root_inv :
    (SymmetricSpectrum.evaluation k).map
        (pushout.inl g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) ≫
        (SymmetricSpectrum.evaluation k).map (inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂)) =
      (SymmetricSpectrum.evaluation k).map
        (pushout.inl (g₁' n₁ m₁ e₁ g₁) (batch (n₁ ∘ e₁) (m₁ ∘ e₁)) ≫
          pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂))) := by
  rw [← Functor.map_comp, root_inv]

theorem level_leg₂_inv (b : ι₂') :
    (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (tgt n₂ m₂) (e₂ b) ≫ pushout.inr g₂ (batch n₂ m₂)) ≫
        (SymmetricSpectrum.evaluation k).map (inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂)) =
      (SymmetricSpectrum.evaluation k).map
        (Sigma.ι (tgt (n₂ ∘ e₂) (m₂ ∘ e₂)) b ≫ pushout.inr _ _) := by
  rw [← Functor.map_comp, Category.assoc, leg₂_inv]

theorem level_leg₁_inv (a : ι₁') :
    (SymmetricSpectrum.evaluation k).map (Sigma.ι (tgt n₁ m₁) (e₁ a) ≫
        pushout.inr g₁ (batch n₁ m₁) ≫ pushout.inl g₂ (batch n₂ m₂)) ≫
        (SymmetricSpectrum.evaluation k).map (inv (w₂ n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂)) =
      (SymmetricSpectrum.evaluation k).map (Sigma.ι (tgt (n₁ ∘ e₁) (m₁ ∘ e₁)) a ≫
        pushout.inr _ _ ≫
          pushout.inl (g₂' n₁ m₁ n₂ m₂ e₁ e₂ g₁ g₂) (batch (n₂ ∘ e₂) (m₂ ∘ e₂))) := by
  rw [← Functor.map_comp, Category.assoc, Category.assoc, leg₁_inv]

end RoundTrip

section Fixture

/-- Batch `1`: `true ↦ (1, 2)`, `false ↦ (2, 1)`. Batch `2`: `true ↦ (1, 1)`, `false ↦ (3, 2)`.
Both are reindexed by the swap of `Bool`. -/
def lvl₁ : Bool → ℕ := fun b => if b then 1 else 2
def dim₁ : Bool → ℕ := fun b => if b then 2 else 1
def lvl₂ : Bool → ℕ := fun b => if b then 1 else 3
def dim₂ : Bool → ℕ := fun b => if b then 1 else 2
def swap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

example : (lvl₂ ∘ swap) true = 3 ∧ (dim₂ ∘ swap) true = 2 ∧ (lvl₁ ∘ swap) false = 1 ∧
    (dim₁ ∘ swap) false = 2 := ⟨rfl, rfl, rfl, rfl⟩

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ src lvl₁ dim₁) ⟶ X₀)
  (g₂ : (∐ src lvl₂ dim₂) ⟶ pushout g₁ (batch lvl₁ dim₁))

example := root_transport lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂
example := leg₂ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ true
example := leg₂ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ false
example := leg₁ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ true
example := leg₁ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ false
example := srcLeg₂ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ true
example := level_root lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ 3
example := level_leg₂ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ 3 false
example := level_leg₁ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ 3 true
example : IsIso (w₂ lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂) := inferInstance

example := inv_w₁_eq lvl₁ dim₁ swap g₁
example := root_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂
example := root_roundTrip lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂
example := leg₂_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ true
example := leg₂_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ false
example := leg₁_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ true
example := leg₁_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ false
example := leg₂_inv_surj lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ true
example := level_root_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ 3
example := level_leg₂_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ 3 true
example := level_leg₁_inv lvl₁ dim₁ lvl₂ dim₂ swap swap g₁ g₂ 3 false

end Fixture

#print axioms root_transport
#print axioms leg₁
#print axioms leg₂
#print axioms level_leg₁
#print axioms inv_w₁_eq
#print axioms leg₁_inv
#print axioms leg₂_inv
#print axioms root_inv
