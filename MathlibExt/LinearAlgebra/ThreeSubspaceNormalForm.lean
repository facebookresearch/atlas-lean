/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection

/-!
# Simultaneous normal form for three subspaces

A rank-one projection preserving all three subspaces splits off a line. When no such projection
exists the subspaces are pairwise complementary, and the projections from the third subspace
to the first two identify it with their diagonal. Counting the dimensions on these summands
gives the obstruction to distributivity for the ordered triple.
-/

open Module LinearMap
namespace ThreeSubspaces
private abbrev Coord (K : Type*) (n p : ℕ) := (Fin n → K) × ((Fin p → K) × (Fin p → K))
variable (K : Type*) [Field K]
private def supp {n : ℕ} (a : Fin n → Bool) : Submodule K (Fin n → K) where
  carrier := {x | ∀ i, a i = false → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun t _ hx i hi => by simp [hx i hi]
private def diag (p : ℕ) : Submodule K ((Fin p → K) × (Fin p → K)) where
  carrier := {x | x.1 = x.2}
  zero_mem' := rfl
  add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
  smul_mem' := fun t _ hx => congrArg (t • ·) hx
private abbrev S₁ {n : ℕ} (p : ℕ) (a : Fin n → Bool) : Submodule K (Coord K n p) :=
  (supp K a).prod ((⊤ : Submodule K (Fin p → K)).prod ⊥)
private abbrev S₂ {n : ℕ} (p : ℕ) (a : Fin n → Bool) : Submodule K (Coord K n p) :=
  (supp K a).prod ((⊥ : Submodule K (Fin p → K)).prod ⊤)
private abbrev S₃ {n : ℕ} (p : ℕ) (a : Fin n → Bool) : Submodule K (Coord K n p) :=
  (supp K a).prod (diag K p)
variable {K} {E : Type*} [AddCommGroup E] [Module K E]
private abbrev NF (U V W : Submodule K E) (p : ℕ) :=
  ∃ (n : ℕ) (a b c : Fin n → Bool) (e : E ≃ₗ[K] Coord K n p),
    U.map e.toLinearMap = S₁ K p a ∧ V.map e.toLinearMap = S₂ K p b ∧
      W.map e.toLinearMap = S₃ K p c
private abbrev Peel (U V W : Submodule K E) :=
  ∃ (v : E) (f : E →ₗ[K] K), f v = 1 ∧ (∀ z ∈ U, f z • v ∈ U) ∧
    (∀ z ∈ V, f z • v ∈ V) ∧ ∀ z ∈ W, f z • v ∈ W
end ThreeSubspaces

namespace ThreeSubspaces

/-- Three subspaces admit a common invariant rank-one projection or are pairwise complementary. -/
private theorem peel_or_pairwise_isCompl {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (U V W : Submodule K E) : Peel U V W ∨ (IsCompl U V ∧ IsCompl U W ∧ IsCompl V W) := by
  classical
  by_cases hp : Peel U V W
  · exact Or.inl hp
  right
  -- Without a peel, v belongs to any subspace containing all the spaces that miss v.
  have close (v : E) (S : Submodule K E) (hu : v ∈ U ∨ U ≤ S) (hv : v ∈ V ∨ V ≤ S)
      (hw : v ∈ W ∨ W ≤ S) : v ∈ S := by
    by_contra h
    obtain ⟨f, hf, hfv⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[K] K) h 1
    have zeroOn (z : E) (hz : z ∈ S) : f z = 0 := by
      exact DFunLike.congr_fun hf (⟨z, hz⟩ : S)
    have preserves (A : Submodule K E) (ha : v ∈ A ∨ A ≤ S) (z : E) (hz : z ∈ A) :
        f z • v ∈ A := by
      rcases ha with hmem | hle
      · exact A.smul_mem _ hmem
      · rw [zeroOn z (hle hz), zero_smul]
        exact A.zero_mem
    exact hp ⟨v, f, hfv, preserves U hu, preserves V hv, preserves W hw⟩
  have pair (A B C : Submodule K E)
      (h : ∀ (x : E) (S : Submodule K E), (x ∈ A ∨ A ≤ S) → (x ∈ B ∨ B ≤ S) →
        (x ∈ C ∨ C ≤ S) → x ∈ S) : IsCompl A B := by
    apply IsCompl.of_le
    · intro x hx
      have hc : x ∈ C := h x C (.inl hx.1) (.inl hx.2) (.inr le_rfl)
      exact h x ⊥ (.inl hx.1) (.inl hx.2) (.inl hc)
    · have hc : C ≤ A ⊔ B := fun x hx =>
        h x (A ⊔ B) (.inr le_sup_left) (.inr le_sup_right) (.inl hx)
      exact fun x _ => h x (A ⊔ B) (.inr le_sup_left) (.inr le_sup_right) (.inr hc)
  exact ⟨pair U V W close, pair U W V (fun x S u w v => close x S u v w),
    pair V W U (fun x S v w u => close x S u v w)⟩

end ThreeSubspaces

namespace ThreeSubspaces

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

/-- The coefficient along `v` and the remainder in the kernel of `f`. -/
private def projectionEquiv (v : E) (f : E →ₗ[K] K) (hv : f v = 1) :
    E ≃ₗ[K] K × LinearMap.ker f where
  toFun z := (f z, ⟨z - f z • v, by simp [LinearMap.mem_ker, hv]⟩)
  invFun x := x.1 • v + (x.2 : E)
  left_inv z := by change f z • v + (z - f z • v) = z; abel
  right_inv := by
    rintro ⟨t, h⟩
    have hh : f (h : E) = 0 := h.property
    apply Prod.ext
    · change f (t • v + (h : E)) = t
      simp [hv, hh]
    · apply Subtype.ext
      change t • v + (h : E) - f (t • v + (h : E)) • v = h
      simp [hv, hh]
  map_add' x y := by
    apply Prod.ext
    · exact f.map_add x y
    · apply Subtype.ext
      change x + y - f (x + y) • v = (x - f x • v) + (y - f y • v)
      rw [map_add, add_smul]
      abel
  map_smul' t x := by
    apply Prod.ext
    · exact f.map_smul t x
    · apply Subtype.ext
      change t • x - f (t • x) • v = t • (x - f x • v)
      simp [smul_sub, smul_smul]

open Classical in
private theorem map_projectionEquiv (v : E) (f : E →ₗ[K] K) (hv : f v = 1)
    (S : Submodule K E) (stable : ∀ z ∈ S, f z • v ∈ S) :
    S.map (projectionEquiv v f hv).toLinearMap =
      ((if decide (v ∈ S) then ⊤ else ⊥) : Submodule K K).prod
        (S.comap (LinearMap.ker f).subtype) := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, S.sub_mem hz (stable z hz)⟩
    change f z ∈ ((if decide (v ∈ S) then ⊤ else ⊥) : Submodule K K)
    by_cases h : v ∈ S
    · simp [h]
    · have hfz : f z = 0 := by
        by_contra hn
        exact h (by simpa [smul_smul, hn] using S.smul_mem (f z)⁻¹ (stable z hz))
      simp [h, hfz]
  · rintro ⟨ht, hh⟩
    refine ⟨(projectionEquiv v f hv).symm x, ?_, (projectionEquiv v f hv).apply_symm_apply x⟩
    change x.1 • v + (x.2 : E) ∈ S
    apply S.add_mem _ hh
    by_cases h : v ∈ S
    · exact S.smul_mem _ h
    · have hx : x.1 = 0 := by simpa [h] using ht
      simp [hx]

/-- Split off a common stable line, leaving a triple in strictly smaller dimension. -/
private theorem Peel.split [FiniteDimensional K E] {U V W : Submodule K E} (h : Peel U V W) :
    ∃ (H : Submodule K E) (e : E ≃ₗ[K] K × H) (a b c : Bool),
      finrank K H < finrank K E ∧
      U.map e.toLinearMap = ((if a then ⊤ else ⊥) : Submodule K K).prod (U.comap H.subtype) ∧
      V.map e.toLinearMap = ((if b then ⊤ else ⊥) : Submodule K K).prod (V.comap H.subtype) ∧
      W.map e.toLinearMap = ((if c then ⊤ else ⊥) : Submodule K K).prod (W.comap H.subtype) := by
  classical
  obtain ⟨v, f, hv, hU, hV, hW⟩ := h
  refine ⟨LinearMap.ker f, projectionEquiv v f hv, decide (v ∈ U), decide (v ∈ V),
    decide (v ∈ W), ?_, map_projectionEquiv v f hv U hU, map_projectionEquiv v f hv V hV,
    map_projectionEquiv v f hv W hW⟩
  have hd := (projectionEquiv v f hv).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at hd
  omega

end ThreeSubspaces

namespace ThreeSubspaces

variable {K E H : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup H] [Module K H]

/-- Move the split scalar to the head of the coordinate tuple, leaving both planes alone. -/
private def prependCoord (K : Type*) [Field K] (n p : ℕ) :
    (K × Coord K n p) ≃ₗ[K] Coord K (n + 1) p where
  toFun x := (Fin.cons x.1 x.2.1, x.2.2)
  invFun y := (y.1 0, Fin.tail y.1, y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    refine Prod.ext ?_ rfl
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  map_smul' r x := by
    refine Prod.ext ?_ rfl
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private lemma mem_prepend_supp {n : ℕ} (i : Bool) (a : Fin n → Bool) (z : Fin (n + 1) → K) :
    z ∈ supp K (Fin.cons i a) ↔
      z 0 ∈ (if i then ⊤ else ⊥ : Submodule K K) ∧ Fin.tail z ∈ supp K a := by
  have h₀ : z 0 ∈ (if i then ⊤ else ⊥ : Submodule K K) ↔ (i = false → z 0 = 0) := by
    cases i <;> simp
  rw [h₀]
  change (∀ j, Fin.cons (α := fun _ => Bool) i a j = false → z j = 0) ↔
    (i = false → z 0 = 0) ∧ ∀ k, a k = false → z k.succ = 0
  constructor
  · intro h
    exact ⟨h 0, fun k => h k.succ⟩
  · rintro ⟨hz, hs⟩ j
    exact Fin.cases hz hs j

/-- The same membership calculation applies to all three choices of plane submodule. -/
private lemma map_prependCoord {n p : ℕ} (e : E ≃ₗ[K] K × H) (f : H ≃ₗ[K] Coord K n p)
    {D : Submodule K E} {F : Submodule K H} {i : Bool} {a : Fin n → Bool}
    {P : Submodule K ((Fin p → K) × (Fin p → K))}
    (he : D.map e.toLinearMap = (if i then ⊤ else ⊥ : Submodule K K).prod F)
    (hf : F.map f.toLinearMap = (supp K a).prod P) :
    D.map ((e.trans ((LinearEquiv.refl K K).prodCongr f)).trans
      (prependCoord K n p)).toLinearMap = (supp K (Fin.cons i a)).prod P := by
  ext ⟨z, t⟩
  rw [Submodule.mem_map_equiv]
  change e.symm (z 0, f.symm (Fin.tail z, t)) ∈ D ↔ z ∈ supp K (Fin.cons i a) ∧ t ∈ P
  rw [← Submodule.mem_map_equiv D (e := e), he, Submodule.mem_prod]
  change z 0 ∈ (if i then ⊤ else ⊥ : Submodule K K) ∧ f.symm (Fin.tail z, t) ∈ F ↔ _
  rw [← Submodule.mem_map_equiv F (e := f), hf, Submodule.mem_prod, mem_prepend_supp, and_assoc]

/-- Glue one already split scalar line to a normal form on its complement. -/
private theorem nf_of_splitLine {p : ℕ} (e : E ≃ₗ[K] K × H)
    {U V W : Submodule K E} {UF VF WF : Submodule K H} (i₁ i₂ i₃ : Bool)
    (hU : U.map e.toLinearMap = (if i₁ then ⊤ else ⊥ : Submodule K K).prod UF)
    (hV : V.map e.toLinearMap = (if i₂ then ⊤ else ⊥ : Submodule K K).prod VF)
    (hW : W.map e.toLinearMap = (if i₃ then ⊤ else ⊥ : Submodule K K).prod WF)
    (hF : NF UF VF WF p) : NF U V W p := by
  obtain ⟨n, a, b, c, f, ha, hb, hc⟩ := hF
  exact ⟨n + 1, Fin.cons i₁ a, Fin.cons i₂ b, Fin.cons i₃ c,
    (e.trans ((LinearEquiv.refl K K).prodCongr f)).trans (prependCoord K n p),
    map_prependCoord e f hU ha, map_prependCoord e f hV hb, map_prependCoord e f hW hc⟩

end ThreeSubspaces

namespace ThreeSubspaces

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Describe the image of a subspace by parametrizing it in coordinates. -/
private lemma coe_map_eq_range_of_coords {F X : Type*} [AddCommGroup F] [Module K F]
    (A : Submodule K E) (e : E ≃ₗ[K] F) (c : A ≃ X) (f : X → F)
    (h : ∀ u : A, e u = f (c u)) : (A.map e.toLinearMap : Set F) = Set.range f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c ⟨x, hx⟩, (h ⟨x, hx⟩).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨u, rfl⟩ := c.surjective t
    exact ⟨u, u.property, h u⟩

/-- Pairwise complementary subspaces give two coordinate axes and their diagonal. -/
private theorem exists_equiv_zero_of_pairwise_isCompl [FiniteDimensional K E]
    {U V W : Submodule K E}
    (hUV : IsCompl U V) (hUW : IsCompl U W) (hVW : IsCompl V W) :
    ∃ e : E ≃ₗ[K] Coord K 0 (finrank K U),
      U.map e.toLinearMap = S₁ K (finrank K U) (Fin.elim0 : Fin 0 → Bool) ∧
      V.map e.toLinearMap = S₂ K (finrank K U) (Fin.elim0 : Fin 0 → Bool) ∧
      W.map e.toLinearMap = S₃ K (finrank K U) (Fin.elim0 : Fin 0 → Bool) := by
  classical
  let p := finrank K U
  let X := Fin p → K
  -- Modding out by the kernel identifies the two complements by projection.
  let a : W ≃ₗ[K] U := (V.quotientEquivOfIsCompl W hVW).symm ≪≫ₗ
    V.quotientEquivOfIsCompl U hUV.symm
  let b : W ≃ₗ[K] V := (U.quotientEquivOfIsCompl W hUW).symm ≪≫ₗ
    U.quotientEquivOfIsCompl V hUV
  have ha (w : W) : a w = U.projectionOnto V hUV w := rfl
  have hb (w : W) : b w = V.projectionOnto U hUV.symm w := rfl
  let cU : U ≃ₗ[K] X := (Module.finBasis K U).equivFun
  let cW := a ≪≫ₗ cU
  let cV := b.symm ≪≫ₗ cW
  let e : E ≃ₗ[K] Coord K 0 p := (U.prodEquivOfIsCompl V hUV).symm ≪≫ₗ
    cU.prodCongr cV ≪≫ₗ LinearEquiv.uniqueProd.symm
  have he (x : E) : e x = (0, cU (U.projectionOnto V hUV x),
      cV (V.projectionOnto U hUV.symm x)) := by
    apply Prod.ext (Subsingleton.elim _ _)
    simp [e]
  let mask : Fin 0 → Bool := Fin.elim0
  refine ⟨e, ?_, ?_, ?_⟩
  · apply SetLike.coe_injective
    rw [coe_map_eq_range_of_coords U e cU.toEquiv (fun t => (0, t, 0)) (by
      intro u; simp [he])]
    ext ⟨z, x, y⟩
    obtain rfl : z = 0 := Subsingleton.elim _ _
    change (∃ t : X, (0, t, 0) = ((0 : Fin 0 → K), x, y)) ↔
      (0 : Fin 0 → K) ∈ supp K mask ∧ x ∈ (⊤ : Submodule K X) ∧ y ∈ (⊥ : Submodule K X)
    rw [and_iff_right (Submodule.zero_mem (supp K mask))]
    simp [eq_comm]
  · apply SetLike.coe_injective
    rw [coe_map_eq_range_of_coords V e cV.toEquiv (fun t => (0, 0, t)) (by
      intro v; simp [he])]
    ext ⟨z, x, y⟩
    obtain rfl : z = 0 := Subsingleton.elim _ _
    change (∃ t : X, (0, 0, t) = ((0 : Fin 0 → K), x, y)) ↔
      (0 : Fin 0 → K) ∈ supp K mask ∧ x ∈ (⊥ : Submodule K X) ∧ y ∈ (⊤ : Submodule K X)
    rw [and_iff_right (Submodule.zero_mem (supp K mask))]
    simp [eq_comm]
  · apply SetLike.coe_injective
    rw [coe_map_eq_range_of_coords W e cW.toEquiv (fun t => (0, t, t)) (by
      intro w; simp [he, ← ha, ← hb, cV, cW])]
    ext ⟨z, x, y⟩
    obtain rfl : z = 0 := Subsingleton.elim _ _
    change (∃ t : X, (0, t, t) = ((0 : Fin 0 → K), x, y)) ↔
      (0 : Fin 0 → K) ∈ supp K mask ∧ x = y
    rw [and_iff_right (Submodule.zero_mem (supp K mask))]
    simp

/-- The normal form of a pairwise complementary triple uses no line coordinates. -/
private theorem nf_of_pairwise_isCompl [FiniteDimensional K E] {U V W : Submodule K E}
    (hUV : IsCompl U V) (hUW : IsCompl U W) (hVW : IsCompl V W) :
    NF U V W (finrank K U) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, exists_equiv_zero_of_pairwise_isCompl hUV hUW hVW⟩

end ThreeSubspaces

namespace ThreeSubspaces
variable {K : Type*} [Field K]

/-- Coordinate subspaces distribute because each summand can be masked coordinate by coordinate. -/
private theorem supp_distrib {n : ℕ} (a b c : Fin n → Bool) :
    supp K a ⊓ (supp K b ⊔ supp K c) = (supp K a ⊓ supp K b) ⊔ (supp K a ⊓ supp K c) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hax, hbc⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hbc
  let mask (v : Fin n → K) (i : Fin n) := if a i then v i else 0
  have ha (v : Fin n → K) : mask v ∈ supp K a := by
    intro i hi; simp [mask, hi]
  refine Submodule.mem_sup.mpr ⟨mask y, ⟨ha y, ?_⟩, mask z, ⟨ha z, ?_⟩, ?_⟩
  · intro i hi; simp [mask, hy i hi]
  · intro i hi; simp [mask, hz i hi]
  · funext i
    cases h : a i with
    | false => simpa [mask, h] using (hax i h).symm
    | true => simp [mask, h]

end ThreeSubspaces

namespace ThreeSubspaces

variable {K : Type*} [Field K]

private lemma count_finrank_prod {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (P : Submodule K A) (Q : Submodule K B) :
    finrank K (P.prod Q) = finrank K P + finrank K Q := by
  rw [(P.prodEquiv Q).finrank_eq, Module.finrank_prod]

private lemma model_exceptional_count {n p : ℕ} (a b c : Fin n → Bool)
    (hcoord : supp K a ⊓ (supp K b ⊔ supp K c) =
      (supp K a ⊓ supp K b) ⊔ (supp K a ⊓ supp K c)) :
    finrank K (S₁ K p a ⊓ (S₂ K p b ⊔ S₃ K p c) : Submodule K (Coord K n p)) =
      finrank K ((S₁ K p a ⊓ S₂ K p b) ⊔ (S₁ K p a ⊓ S₃ K p c) :
        Submodule K (Coord K n p)) + p := by
  let X := (⊤ : Submodule K (Fin p → K)).prod (⊥ : Submodule K (Fin p → K))
  let Y := (⊥ : Submodule K (Fin p → K)).prod (⊤ : Submodule K (Fin p → K))
  let D := diag K p
  have hYD : Y ⊔ D = ⊤ := by
    apply top_unique
    rintro ⟨u, v⟩ _
    exact Submodule.mem_sup.mpr ⟨(0, v - u), ⟨by simp, by simp⟩, (u, u), rfl,
      Prod.ext (zero_add u) (sub_add_cancel v u)⟩
  have hXY : X ⊓ Y = ⊥ := by simp [X, Y]
  have hXD : X ⊓ D = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨u, v⟩ ⟨hx, hd⟩
    have hv : v = 0 := hx.2
    have huv : u = v := hd
    exact Prod.ext (huv.trans hv) hv
  have hX : finrank K X = p := by
    simp [X, count_finrank_prod]
  let C := (supp K a ⊓ supp K b) ⊔ (supp K a ⊓ supp K c)
  have hnum : S₁ K p a ⊓ (S₂ K p b ⊔ S₃ K p c) = C.prod X := by
    change (supp K a).prod X ⊓ ((supp K b).prod Y ⊔ (supp K c).prod D) = _
    rw [Submodule.prod_sup_prod, hYD, Submodule.prod_inf_prod, inf_top_eq, hcoord]
  have hden : (S₁ K p a ⊓ S₂ K p b) ⊔ (S₁ K p a ⊓ S₃ K p c) = C.prod ⊥ := by
    change ((supp K a).prod X ⊓ (supp K b).prod Y) ⊔
      ((supp K a).prod X ⊓ (supp K c).prod D) = _
    rw [Submodule.prod_inf_prod, hXY, Submodule.prod_inf_prod, hXD,
      Submodule.prod_sup_prod, sup_bot_eq]
  rw [hnum, hden, count_finrank_prod C X, hX, count_finrank_prod, finrank_bot, Nat.add_zero]

/-- In every triple normal form, the excess dimension counts the exceptional planes. -/
private theorem finrank_inf_sup_of_nf {E : Type*} [AddCommGroup E] [Module K E]
    {U V W : Submodule K E} {p : ℕ} (h : NF U V W p) :
    finrank K (U ⊓ (V ⊔ W) : Submodule K E) =
      finrank K ((U ⊓ V) ⊔ (U ⊓ W) : Submodule K E) + p := by
  obtain ⟨n, a, b, c, e, hU, hV, hW⟩ := h
  have hnum : (U ⊓ (V ⊔ W)).map e.toLinearMap = S₁ K p a ⊓ (S₂ K p b ⊔ S₃ K p c) := by
    rw [Submodule.map_inf _ e.injective, Submodule.map_sup, hU, hV, hW]
  have hden : ((U ⊓ V) ⊔ (U ⊓ W)).map e.toLinearMap =
      (S₁ K p a ⊓ S₂ K p b) ⊔ (S₁ K p a ⊓ S₃ K p c) := by
    rw [Submodule.map_sup, Submodule.map_inf _ e.injective, Submodule.map_inf _ e.injective,
      hU, hV, hW]
  rw [← e.finrank_map_eq (U ⊓ (V ⊔ W)), ← e.finrank_map_eq ((U ⊓ V) ⊔ (U ⊓ W)), hnum, hden]
  exact model_exceptional_count a b c (supp_distrib a b c)

end ThreeSubspaces

namespace ThreeSubspaces
universe u v
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]

private theorem exists_nf_aux (m : ℕ) :
    ∀ (F : Type v) [AddCommGroup F] [Module K F] [FiniteDimensional K F], finrank K F = m →
      ∀ A B C : Submodule K F, ∃ p, NF A B C p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F _ _ _ hdim A B C
    rcases peel_or_pairwise_isCompl A B C with hp | ⟨hab, hac, hbc⟩
    · obtain ⟨H, e, a, b, c, hsmall, hA, hB, hC⟩ := Peel.split hp
      obtain ⟨p, h⟩ := ih (finrank K H) (hsmall.trans_eq hdim) H rfl
        (A.comap H.subtype) (B.comap H.subtype) (C.comap H.subtype)
      exact ⟨p, nf_of_splitLine e a b c hA hB hC h⟩
    · exact ⟨_, nf_of_pairwise_isCompl hab hac hbc⟩

/-- **Simultaneous line and plane coordinates for three ordered subspaces.**
The equivalence sends the ambient space to $K^n\oplus(K^p\oplus K^p)$. Three Boolean labels
at each scalar coordinate specify which of $U,V,W$ contain its entire line. At each of the $p$
paired coordinates, $U$ selects the first axis, $V$ the second, and $W$ the diagonal. Each
membership equivalence describes the *whole* subspace in the same coordinates.

Source: M. Enomoto and Y. Watatani, *Relative position of three subspaces in a Hilbert space*,
Acta Sci. Math. (Szeged) 85 (2019), nos. 3–4, 519–537,
[DOI](https://doi.org/10.14232/actasm-018-821-x), read in arXiv:1407.6852v2,
[§1, list before Theorem 1.1, p. 2](https://arxiv.org/pdf/1407.6852v2#page=2). They describe
these complex line and plane configurations in their formulation of S. Brenner's theorem;
Brenner's 1967 paper was not read. -/
@[expose] public def HasNormalForm (U V W : Submodule K E) (p : ℕ) : Prop :=
  ∃ (n : ℕ) (a b c : Fin n → Bool) (e : E ≃ₗ[K] ((Fin n → K) × ((Fin p → K) × (Fin p → K)))),
    (∀ z, z ∈ U ↔ (∀ i, a i = false → (e z).1 i = 0) ∧ (e z).2.2 = 0) ∧
    (∀ z, z ∈ V ↔ (∀ i, b i = false → (e z).1 i = 0) ∧ (e z).2.1 = 0) ∧
    ∀ z, z ∈ W ↔ (∀ i, c i = false → (e z).1 i = 0) ∧ (e z).2.1 = (e z).2.2

private theorem map_eq_iff_mem {F : Type*} [AddCommGroup F] [Module K F]
    (A : Submodule K E) (e : E ≃ₗ[K] F) (S : Submodule K F) :
    A.map e.toLinearMap = S ↔ ∀ z, z ∈ A ↔ e z ∈ S := by
  constructor
  · rintro rfl z; rw [Submodule.mem_map_equiv, e.symm_apply_apply]
  · intro h; ext z; simpa only [Submodule.mem_map_equiv, e.apply_symm_apply] using h (e.symm z)

private theorem nf_iff {U V W : Submodule K E} {p : ℕ} : NF U V W p ↔ HasNormalForm U V W p := by
  simp only [NF, HasNormalForm, map_eq_iff_mem, S₁, S₂, S₃, Submodule.mem_prod, Submodule.mem_top,
    Submodule.mem_bot, true_and, and_true]
  rfl

/-- **Three-subspace normal form over any field.** A finite-dimensional vector space equipped
with three ordered subspaces splits simultaneously into lines of the eight membership types
and planes on which the three intersections are the two axes and the diagonal. The number of
planes is the excess of $\dim(U\cap(V+W))$ over $\dim((U\cap V)+(U\cap W))$. The subspaces
are carried to the displayed coordinate subspaces by one linear isomorphism. No inner product
is assumed, and no choice of summands is asserted to be canonical.

Source: M. Enomoto and Y. Watatani, *Relative position of three subspaces in a Hilbert space*,
Acta Sci. Math. (Szeged) 85 (2019), nos. 3–4, 519–537,
[DOI](https://doi.org/10.14232/actasm-018-821-x), read in arXiv:1407.6852v2,
[§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1407.6852v2#page=2). Their preprint states the
complex finite-dimensional case and attributes the result to S. Brenner (1967), whose paper was
not read. The extension to an arbitrary field and the exceptional-plane count are proved here. -/
public theorem hasNormalForm_defect [FiniteDimensional K E] (U V W : Submodule K E) :
    HasNormalForm U V W (finrank K (U ⊓ (V ⊔ W) : Submodule K E) -
      finrank K ((U ⊓ V) ⊔ (U ⊓ W) : Submodule K E)) := by
  obtain ⟨p, h⟩ := exists_nf_aux (K := K) (finrank K E) E rfl U V W
  have hdim := finrank_inf_sup_of_nf h
  rw [hdim, Nat.add_sub_cancel_left]
  exact nf_iff.mp h

/-- **Counting the exceptional planes in any compatible three-subspace normal form.**
If the coordinate model for $(U,V,W)$ uses $p$ axes-and-diagonal planes, then
$\dim(U\cap(V+W))=\dim((U\cap V)+(U\cap W))+p$. Thus the number $p$ does not depend on the
chosen decomposition: every membership line contributes zero to the difference, and each plane
contributes one.

Source: The dimension identity is derived here from the line and plane models listed by
M. Enomoto and Y. Watatani, *Relative position of three subspaces in a Hilbert space*, Acta Sci.
Math. (Szeged) 85 (2019), nos. 3–4, 519–537, [DOI](https://doi.org/10.14232/actasm-018-821-x),
read in [arXiv:1407.6852v2, §1, p. 2](https://arxiv.org/pdf/1407.6852v2#page=2). -/
public theorem HasNormalForm.finrank_inf_sup {U V W : Submodule K E} {p : ℕ}
    (h : HasNormalForm U V W p) :
    finrank K (U ⊓ (V ⊔ W) : Submodule K E) = finrank K ((U ⊓ V) ⊔ (U ⊓ W) : Submodule K E) + p :=
  finrank_inf_sup_of_nf (nf_iff.mpr h)

end ThreeSubspaces
