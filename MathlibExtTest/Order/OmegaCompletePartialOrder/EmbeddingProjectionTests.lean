/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.OmegaCompletePartialOrder.EmbeddingProjection
public import MathlibExt.Order.OmegaCompletePartialOrder.ContinuousHom
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompletePartialOrder

/-!
# Tests for embedding-projection pairs

Concrete pairs between the finite chains `Fin 2`, `Fin 3` and `Fin 4`, whose ω-complete orders
come from their complete lattice structure: the pair between the two-point and three-point
chains, with both laws and the values of its maps; the laws of its lifting to ω-Scott-continuous
self-maps on a constant map, and the values of the lifted identity; composition through the
four-point chain; strictness of the maps and of the lifted maps; a pointwise check, at the
identity of the two-point chain, that lifting the composite pair agrees with composing the lifted
pairs; a control, a section with a retraction whose composite is not below the identity, which is
the embedding of no pair; and the signature of every public declaration. The general laws
`arrow_refl` and `arrow_trans` are checked only through their signatures.
-/

namespace OmegaCompletePartialOrder.EmbeddingProjectionPairTests

open OmegaCompletePartialOrder

universe u v w u' v' w'

/-! ### Pairs between finite chains -/

/-- **Monotone maps between nonempty finite chains preserve suprema of ω-chains.** For nonempty
`Fin m` and `Fin n`, every monotone map from `Fin m` to `Fin n` is ω-Scott-continuous, since every
ω-chain in `Fin m` is eventually constant. -/
private theorem ωScottContinuous_of_monotone {m n : ℕ} [NeZero m] [NeZero n]
    {f : Fin m → Fin n} (hf : Monotone f) : ωScottContinuous f := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨hf, fun c => ?_⟩
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun a => ∃ j, c j = a
  have hs : s.Nonempty := ⟨c 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩⟩
  obtain ⟨a, has, hsup⟩ := s.exists_mem_eq_sup hs id
  obtain ⟨i, rfl⟩ := (Finset.mem_filter.1 has).2
  have hci : ∀ j, c j ≤ c i := fun j =>
    (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, rfl⟩)).trans_eq hsup
  have hc : ωSup c = c i := le_antisymm (ωSup_le _ _ hci) (le_ωSup c i)
  rw [hc]
  exact le_antisymm (le_ωSup_of_le i le_rfl) (ωSup_le _ _ fun j => hf (hci j))

/-- The projection of the three-point chain onto the two-point chain: `0 ↦ 0`, `1 ↦ 1`,
`2 ↦ 1`. -/
def proj32 : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 1

/-- The projection of the four-point chain onto the three-point chain: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`,
`3 ↦ 2`. -/
def proj43 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2

/-- The embedding-projection pair from the two-point chain to the three-point chain whose
embedding is `0 ↦ 0`, `1 ↦ 1` and whose projection is `proj32`. -/
noncomputable def e23 : EmbeddingProjectionPair (Fin 2) (Fin 3) where
  emb := ContinuousHom.ofFun Fin.castSucc (ωScottContinuous_of_monotone (by exact fun _ _ => id))
  proj := ContinuousHom.ofFun proj32 (ωScottContinuous_of_monotone (by unfold Monotone; decide))
  proj_emb := by decide
  emb_proj_le := by decide

/-- The embedding-projection pair from the three-point chain to the four-point chain whose
embedding is `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2` and whose projection is `proj43`. -/
noncomputable def e34 : EmbeddingProjectionPair (Fin 3) (Fin 4) where
  emb := ContinuousHom.ofFun Fin.castSucc (ωScottContinuous_of_monotone (by exact fun _ _ => id))
  proj := ContinuousHom.ofFun proj43 (ωScottContinuous_of_monotone (by unfold Monotone; decide))
  proj_emb := by decide
  emb_proj_le := by decide

/-- T1: the values of the embedding of `e23`. -/
example : e23.emb 0 = 0 ∧ e23.emb 1 = 1 := by
  decide

/-- T1: the values of the projection of `e23`. -/
example : e23.proj 0 = 0 ∧ e23.proj 1 = 1 ∧ e23.proj 2 = 1 := by
  decide

/-- T1: the first law of `e23`. -/
example (x : Fin 2) : e23.proj (e23.emb x) = x := by
  exact e23.proj_emb x

/-- T1: the second law of `e23`. -/
example (y : Fin 3) : e23.emb (e23.proj y) ≤ y := by
  exact e23.emb_proj_le y

/-- T2: the lifted embedding sends the constant map with value `1` on `Fin 2` to the constant map
with value `1` on `Fin 3`. -/
example (y : Fin 3) : e23.lift.emb (ContinuousHom.const (1 : Fin 2)) y = 1 := by
  rfl

/-- T2: the lifted projection undoes the lifted embedding on that map. -/
example : e23.lift.proj (e23.lift.emb (ContinuousHom.const (1 : Fin 2))) =
    ContinuousHom.const 1 := by
  exact e23.lift.proj_emb _

/-- T2: the second law of the lifted pair at the constant map with value `2` on `Fin 3`. -/
example : e23.lift.emb (e23.lift.proj (ContinuousHom.const (2 : Fin 3))) ≤
    ContinuousHom.const 2 := by
  exact e23.lift.emb_proj_le _

/-- T2: the lifted embedding sends the identity of `Fin 2` to `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1` on
`Fin 3`. -/
example : e23.lift.emb ContinuousHom.id 0 = 0 ∧ e23.lift.emb ContinuousHom.id 1 = 1 ∧
    e23.lift.emb ContinuousHom.id 2 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- T2: the lifted identity is not the identity of `Fin 3`. -/
example : e23.lift.emb ContinuousHom.id ≠ ContinuousHom.id := by
  intro h
  have h2 : e23.lift.emb ContinuousHom.id 2 = ContinuousHom.id 2 := DFunLike.congr_fun h 2
  exact absurd h2 (by change (1 : Fin 3) ≠ 2; decide)

/-- T3: the values of the composite pair from `Fin 2` to `Fin 4`. -/
example : (e23.trans e34).emb 0 = 0 ∧ (e23.trans e34).emb 1 = 1 ∧
    (e23.trans e34).proj 2 = 1 ∧ (e23.trans e34).proj 3 = 1 := by
  decide

/-- T3: the second law of the composite pair. -/
example (y : Fin 4) : (e23.trans e34).emb ((e23.trans e34).proj y) ≤ y := by
  exact (e23.trans e34).emb_proj_le y

/-- T4: the maps of `e23` are strict. -/
example : e23.emb ⊥ = ⊥ ∧ e23.proj ⊥ = ⊥ := by
  exact ⟨e23.emb_bot, e23.proj_bot⟩

/-- T5: the maps of the lifting of `e23` are strict for the pointwise least continuous maps. -/
example : e23.lift.emb ⊥ = ⊥ ∧ e23.lift.proj ⊥ = ⊥ := by
  exact ⟨e23.lift.emb_bot, e23.lift.proj_bot⟩

/-- T6: at the identity of `Fin 2`, lifting the composite pair and composing the lifted pairs give
the same map `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`, `3 ↦ 1` on `Fin 4`. -/
example : ∀ y : Fin 4, (e23.trans e34).lift.emb ContinuousHom.id y =
    (e23.lift.trans e34.lift).emb ContinuousHom.id y ∧
    (e23.lift.trans e34.lift).emb ContinuousHom.id y = if y = 0 then 0 else 1 := by
  intro y
  match y with
  | 0 | 1 | 2 | 3 => exact ⟨rfl, rfl⟩

/-! ### Control -/

/-- The retraction `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1` of the successor map from `Fin 2` to `Fin 3`. -/
def retractSucc : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- N1 (control): `retractSucc` undoes the successor map. -/
example (i : Fin 2) : retractSucc (Fin.succ i) = i := by
  revert i; decide

/-- N1 (control): the successor map composed after `retractSucc` is not below the identity. -/
example : ¬ ∀ y : Fin 3, Fin.succ (retractSucc y) ≤ y := by
  decide

/-- N1 (control): the successor map is the embedding of no embedding-projection pair. -/
example : ¬ ∃ q : EmbeddingProjectionPair (Fin 2) (Fin 3), ∀ i, q.emb i = Fin.succ i := by
  rintro ⟨q, hq⟩
  have h := q.emb_proj_le 0
  rw [hq] at h
  exact Fin.succ_ne_zero _ (le_antisymm h (Fin.zero_le _))

/-! ### Signatures of the public declarations -/

example : ∀ (D : Type u) (E : Type v) [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E], Type (max u v) :=
  @EmbeddingProjectionPair

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E], EmbeddingProjectionPair D E → (D →𝒄 E) :=
  @EmbeddingProjectionPair.emb

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E], EmbeddingProjectionPair D E → (E →𝒄 D) :=
  @EmbeddingProjectionPair.proj

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (self : EmbeddingProjectionPair D E) (x : D),
    self.proj (self.emb x) = x :=
  @EmbeddingProjectionPair.proj_emb

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (self : EmbeddingProjectionPair D E) (y : E),
    self.emb (self.proj y) ≤ y :=
  @EmbeddingProjectionPair.emb_proj_le

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] {p q : EmbeddingProjectionPair D E},
    p.emb = q.emb → p.proj = q.proj → p = q :=
  @EmbeddingProjectionPair.ext

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (p : EmbeddingProjectionPair D E),
    GaloisConnection p.emb p.proj :=
  @EmbeddingProjectionPair.gc

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (p : EmbeddingProjectionPair D E),
    GaloisCoinsertion p.emb p.proj :=
  @EmbeddingProjectionPair.toGaloisCoinsertion

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (p : EmbeddingProjectionPair D E),
    Function.Injective p.emb :=
  @EmbeddingProjectionPair.emb_injective

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (p : EmbeddingProjectionPair D E),
    Function.Surjective p.proj :=
  @EmbeddingProjectionPair.proj_surjective

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] {p q : EmbeddingProjectionPair D E},
    p.emb = q.emb → p.proj = q.proj :=
  @EmbeddingProjectionPair.proj_eq_of_emb_eq

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] {p q : EmbeddingProjectionPair D E},
    p.proj = q.proj → p.emb = q.emb :=
  @EmbeddingProjectionPair.emb_eq_of_proj_eq

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] [OrderBot D] [OrderBot E] (p : EmbeddingProjectionPair D E),
    p.emb ⊥ = ⊥ :=
  @EmbeddingProjectionPair.emb_bot

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] [OrderBot D] [OrderBot E] (p : EmbeddingProjectionPair D E),
    p.proj ⊥ = ⊥ :=
  @EmbeddingProjectionPair.proj_bot

example : ∀ (D : Type u) [OmegaCompletePartialOrder D], EmbeddingProjectionPair D D :=
  @EmbeddingProjectionPair.refl

example : ∀ {D : Type u} {E : Type v} {F : Type w} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder F],
    EmbeddingProjectionPair D E → EmbeddingProjectionPair E F → EmbeddingProjectionPair D F :=
  @EmbeddingProjectionPair.trans

example : ∀ {D : Type u} {E : Type v} {D' : Type u'} {E' : Type v'}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder D']
    [OmegaCompletePartialOrder E'], (D' →𝒄 E') → (E →𝒄 D) → (D →𝒄 D') →𝒄 (E →𝒄 E') :=
  @ContinuousHom.arrowMap

example : ∀ {D : Type u} {E : Type v} {D' : Type u'} {E' : Type v'}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder D']
    [OmegaCompletePartialOrder E'] (e : D' →𝒄 E') (p : E →𝒄 D) (f : D →𝒄 D'),
    ContinuousHom.arrowMap e p f = e.comp (f.comp p) :=
  @ContinuousHom.arrowMap_apply

example : ∀ {D : Type u} {E : Type v} {D' : Type u'} {E' : Type v'}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder D']
    [OmegaCompletePartialOrder E'], EmbeddingProjectionPair D E →
    EmbeddingProjectionPair D' E' → EmbeddingProjectionPair (D →𝒄 D') (E →𝒄 E') :=
  @EmbeddingProjectionPair.arrow

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E],
    EmbeddingProjectionPair D E → EmbeddingProjectionPair (D →𝒄 D) (E →𝒄 E) :=
  @EmbeddingProjectionPair.lift

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (p : EmbeddingProjectionPair D E) (f : D →𝒄 D),
    p.lift.emb f = p.emb.comp (f.comp p.proj) :=
  @EmbeddingProjectionPair.lift_emb_apply

example : ∀ {D : Type u} {E : Type v} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] (p : EmbeddingProjectionPair D E) (g : E →𝒄 E),
    p.lift.proj g = p.proj.comp (g.comp p.emb) :=
  @EmbeddingProjectionPair.lift_proj_apply

example : ∀ {D : Type u} {D' : Type u'} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder D'],
    (EmbeddingProjectionPair.refl D).arrow (EmbeddingProjectionPair.refl D') =
      EmbeddingProjectionPair.refl (D →𝒄 D') :=
  @EmbeddingProjectionPair.arrow_refl

example : ∀ {D : Type u} {E : Type v} {F : Type w} {D' : Type u'} {E' : Type v'} {F' : Type w'}
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder F]
    [OmegaCompletePartialOrder D'] [OmegaCompletePartialOrder E'] [OmegaCompletePartialOrder F']
    (p₁ : EmbeddingProjectionPair D E) (p₂ : EmbeddingProjectionPair E F)
    (q₁ : EmbeddingProjectionPair D' E') (q₂ : EmbeddingProjectionPair E' F'),
    (p₁.trans p₂).arrow (q₁.trans q₂) = (p₁.arrow q₁).trans (p₂.arrow q₂) :=
  @EmbeddingProjectionPair.arrow_trans

end OmegaCompletePartialOrder.EmbeddingProjectionPairTests
