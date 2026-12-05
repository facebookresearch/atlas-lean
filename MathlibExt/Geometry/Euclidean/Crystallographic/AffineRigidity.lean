/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Basic

/-!
# Isomorphic crystallographic groups are affinely conjugate

Let `E` be a finite-dimensional real inner product space. This file proves that every group
isomorphism `φ : Γ₁ ≃* Γ₂` between crystallographic groups of affine isometries of `E` is induced
by an affine automorphism `α` of `E`: `φ g ∘ α = α ∘ g` for every `g ∈ Γ₁`
(`AffineIsometryEquiv.IsCrystallographic.exists_affineEquiv_apply_eq`).

* `AffineIsometryEquiv.IsCrystallographic.linearIsometryEquiv_map_eq_refl`: since the abelian
  subgroups of finite index of a crystallographic group consist of translations
  (`AffineIsometryEquiv.IsCrystallographic.le_translationSubgroup`), a group isomorphism between
  crystallographic groups sends translations to translations. It induces an isomorphism of
  translation lattices, which extends to a real linear automorphism `Λ` of `E`.
* Conjugating translations shows that `Λ` intertwines the linear parts of `g` and `φ g`. The
  defects `φ g 0 - Λ (g 0)` then only depend on the coset of `g` modulo the translations, and their
  average over the finite set of cosets is the translation part of `α`.
* `AffineIsometryEquiv.IsCrystallographic.exists_affineEquiv_conj`: hence `α` conjugates `Γ₁` onto
  `Γ₂` inside the group of affine automorphisms of `E`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, Chapter 7, §7.5 (crystallographic groups).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Function

noncomputable section

namespace AffineIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ Γ₁ Γ₂ : Subgroup (E ≃ᵃⁱ[ℝ] E)}

/-! ### Translations are preserved -/

/-- A group isomorphism between crystallographic groups sends translations to translations. -/
theorem IsCrystallographic.linearIsometryEquiv_map_eq_refl (h₁ : IsCrystallographic Γ₁)
    (h₂ : IsCrystallographic Γ₂) (φ : Γ₁ ≃* Γ₂) {g : Γ₁}
    (hg : (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E) :
    (φ g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
  have := h₁.finiteIndex_translationSubgroup
  set T := (translationSubgroup Γ₁).subgroupOf Γ₁
  set H : Subgroup (E ≃ᵃⁱ[ℝ] E) := (T.map φ.toMonoidHom).map Γ₂.subtype
  have hHΓ : H ≤ Γ₂ := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hHsub : H.subgroupOf Γ₂ = T.map φ.toMonoidHom := by
    refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := (Subgroup.mem_subgroupOf).1 hy
    rwa [Subtype.ext hzy] at hz
  have : (H.subgroupOf Γ₂).FiniteIndex := by
    rw [hHsub]
    constructor
    rw [show φ.toMonoidHom = ((φ : Γ₁ ≃* Γ₂) : Γ₁ →* Γ₂) from rfl, Subgroup.index_map_equiv]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hcomm : ∀ x ∈ H, ∀ y ∈ H, Commute x y := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hab : Commute a b := Subtype.ext
      (commute_of_linearIsometryEquiv_eq_refl ((Subgroup.mem_subgroupOf).1 ha).2
        ((Subgroup.mem_subgroupOf).1 hb).2).eq
    exact congrArg Subtype.val ((hab.map φ.toMonoidHom).eq)
  have hle := h₂.le_translationSubgroup hHΓ hcomm
  have hmem : (φ g : E ≃ᵃⁱ[ℝ] E) ∈ H :=
    ⟨φ g, ⟨g, (Subgroup.mem_subgroupOf).2 ⟨g.2, hg⟩, rfl⟩, rfl⟩
  exact (hle hmem).2

/-! ### The induced map of translation lattices -/

/-- The map of translation lattices induced by a homomorphism sending translations to
translations. -/
private def translationLatticeHom (φ : Γ₁ →* Γ₂)
    (hφ : ∀ g : Γ₁, (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E →
      (φ g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E) :
    translationLattice Γ₁ →+ translationLattice Γ₂ where
  toFun v := ⟨(φ ⟨constVAdd ℝ E v, v.2⟩ : E ≃ᵃⁱ[ℝ] E) 0, by
    rw [mem_translationLattice, ← (linearIsometryEquiv_eq_refl_iff _).1
      (hφ _ (linearIsometryEquiv_constVAdd _))]
    exact (φ _).2⟩
  map_zero' := by
    have h : (⟨constVAdd ℝ E ((0 : translationLattice Γ₁) : E), (0 : translationLattice Γ₁).2⟩ :
        Γ₁) = 1 := Subtype.ext (by ext x; simp)
    apply Subtype.ext
    change (φ _ : E ≃ᵃⁱ[ℝ] E) 0 = 0
    rw [h, map_one]
    rfl
  map_add' v w := by
    have h : (⟨constVAdd ℝ E ((v + w : translationLattice Γ₁) : E), (v + w).2⟩ : Γ₁) =
        ⟨constVAdd ℝ E v, v.2⟩ * ⟨constVAdd ℝ E w, w.2⟩ := by
      apply Subtype.ext
      ext x
      simp [add_assoc]
    apply Subtype.ext
    change (φ _ : E ≃ᵃⁱ[ℝ] E) 0 = (φ _ : E ≃ᵃⁱ[ℝ] E) 0 + (φ _ : E ≃ᵃⁱ[ℝ] E) 0
    rw [h, map_mul, Subgroup.coe_mul, coe_mul, comp_apply,
      apply_eq_add (φ ⟨constVAdd ℝ E v, v.2⟩ : E ≃ᵃⁱ[ℝ] E),
      hφ _ (linearIsometryEquiv_constVAdd _)]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem coe_translationLatticeHom_apply (φ : Γ₁ →* Γ₂) (hφ) (v : translationLattice Γ₁) :
    (translationLatticeHom φ hφ v : E) = (φ ⟨constVAdd ℝ E v, v.2⟩ : E ≃ᵃⁱ[ℝ] E) 0 :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem map_constVAdd_eq (φ : Γ₁ →* Γ₂) (hφ) (v : translationLattice Γ₁) :
    φ ⟨constVAdd ℝ E v, v.2⟩ =
      ⟨constVAdd ℝ E (translationLatticeHom φ hφ v), (translationLatticeHom φ hφ v).2⟩ :=
  Subtype.ext ((linearIsometryEquiv_eq_refl_iff _).1 (hφ _ (linearIsometryEquiv_constVAdd _)))

/-- A group isomorphism between crystallographic groups induces an isomorphism of their
translation lattices, compatible with the translations. -/
private theorem exists_latticeEquiv (h₁ : IsCrystallographic Γ₁) (h₂ : IsCrystallographic Γ₂)
    (φ : Γ₁ ≃* Γ₂) :
    ∃ ψ : translationLattice Γ₁ ≃+ translationLattice Γ₂, ∀ v : translationLattice Γ₁,
      φ ⟨constVAdd ℝ E v, v.2⟩ = ⟨constVAdd ℝ E (ψ v), (ψ v).2⟩ := by
  have hφ := fun g ↦ h₁.linearIsometryEquiv_map_eq_refl h₂ φ (g := g)
  have hφ' := fun g ↦ h₂.linearIsometryEquiv_map_eq_refl h₁ φ.symm (g := g)
  let f := translationLatticeHom (φ : Γ₁ →* Γ₂) hφ
  let f' := translationLatticeHom (φ.symm : Γ₂ →* Γ₁) hφ'
  refine ⟨{ f with
    invFun := f'
    left_inv := fun v ↦ ?_
    right_inv := fun w ↦ ?_ }, fun v ↦ map_constVAdd_eq (φ : Γ₁ →* Γ₂) hφ v⟩
  · apply Subtype.ext
    change (translationLatticeHom (φ.symm : Γ₂ →* Γ₁) hφ' (f v) : E) = v
    rw [coe_translationLatticeHom_apply]
    have h : (φ.symm : Γ₂ →* Γ₁) ⟨constVAdd ℝ E (f v), (f v).2⟩ = ⟨constVAdd ℝ E v, v.2⟩ := by
      apply φ.injective
      change φ (φ.symm _) = _
      rw [MulEquiv.apply_symm_apply]
      exact (map_constVAdd_eq (φ : Γ₁ →* Γ₂) hφ v).symm
    rw [h]
    simp
  · apply Subtype.ext
    change (translationLatticeHom (φ : Γ₁ →* Γ₂) hφ (f' w) : E) = w
    rw [coe_translationLatticeHom_apply]
    have h : (φ : Γ₁ →* Γ₂) ⟨constVAdd ℝ E (f' w), (f' w).2⟩ = ⟨constVAdd ℝ E w, w.2⟩ := by
      apply φ.symm.injective
      change φ.symm (φ _) = _
      rw [MulEquiv.symm_apply_apply]
      exact (map_constVAdd_eq (φ.symm : Γ₂ →* Γ₁) hφ' w).symm
    rw [h]
    simp

/-- An isomorphism of full-rank lattices extends to a real linear automorphism of `E`. -/
private theorem exists_linearEquiv_of_latticeEquiv (L₁ L₂ : Submodule ℤ E) [DiscreteTopology L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (ψ : L₁ ≃+ L₂) :
    ∃ Λ : E ≃ₗ[ℝ] E, ∀ v : L₁, Λ v = ψ v := by
  have := ZLattice.module_free ℝ L₁
  have := ZLattice.module_finite ℝ L₁
  let bZ := Module.Free.chooseBasis ℤ L₁
  let b₁ := bZ.ofZLatticeBasis ℝ L₁
  let b₂ := (bZ.map ψ.toIntLinearEquiv).ofZLatticeBasis ℝ L₂
  refine ⟨b₁.equiv b₂ (Equiv.refl _), fun v ↦ ?_⟩
  have h : ((b₁.equiv b₂ (Equiv.refl _)).toLinearMap.restrictScalars ℤ ∘ₗ L₁.subtype) =
      L₂.subtype ∘ₗ ψ.toIntLinearEquiv.toLinearMap := by
    refine bZ.ext fun i ↦ ?_
    have h1 := b₁.equiv_apply i b₂ (Equiv.refl _)
    simp only [b₁, b₂, Module.Basis.ofZLatticeBasis_apply, Module.Basis.map_apply,
      Equiv.refl_apply] at h1
    simpa using h1
  exact LinearMap.congr_fun h v

/-! ### Bieberbach's second theorem -/

/-- **Isomorphic crystallographic groups are affinely conjugate.** Every group isomorphism
`φ : Γ₁ ≃* Γ₂` between crystallographic groups of affine isometries of a finite-dimensional real
inner product space `E` is induced by an affine automorphism `α` of `E`:
`φ g (α x) = α (g x)` for all `g ∈ Γ₁` and `x ∈ E`. -/
theorem IsCrystallographic.exists_affineEquiv_apply_eq (h₁ : IsCrystallographic Γ₁)
    (h₂ : IsCrystallographic Γ₂) (φ : Γ₁ ≃* Γ₂) :
    ∃ α : E ≃ᵃ[ℝ] E, ∀ (g : Γ₁) (x : E), (φ g : E ≃ᵃⁱ[ℝ] E) (α x) = α ((g : E ≃ᵃⁱ[ℝ] E) x) := by
  classical
  have := h₁.discreteTopology
  have := h₂.discreteTopology
  have := h₁.isZLattice
  have := h₂.isZLattice
  obtain ⟨ψ, hψ⟩ := exists_latticeEquiv h₁ h₂ φ
  obtain ⟨Λ, hΛ⟩ := exists_linearEquiv_of_latticeEquiv _ _ ψ
  -- Notation for the linear parts.
  let A : Γ₁ → E ≃ₗᵢ[ℝ] E := fun g ↦ (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv
  let B : Γ₁ → E ≃ₗᵢ[ℝ] E := fun g ↦ (φ g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv
  -- Step 1: `Λ` intertwines the linear parts on the lattice, by conjugating translations.
  have hinter_lattice (g : Γ₁) (v : translationLattice Γ₁) : B g (Λ v) = Λ (A g v) := by
    have hAv : A g v ∈ translationLattice Γ₁ := by
      rw [mem_translationLattice, ← mul_constVAdd_mul_inv]
      exact Γ₁.mul_mem (Γ₁.mul_mem g.2 v.2) (Γ₁.inv_mem g.2)
    have hconj : g * ⟨constVAdd ℝ E v, v.2⟩ * g⁻¹ = ⟨constVAdd ℝ E (A g v), hAv⟩ :=
      Subtype.ext (mul_constVAdd_mul_inv _ _)
    have h := congrArg (fun y : Γ₁ ↦ (φ y : E ≃ᵃⁱ[ℝ] E)) hconj
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h
    rw [hψ v, hψ ⟨A g v, hAv⟩] at h
    change (φ g : E ≃ᵃⁱ[ℝ] E) * constVAdd ℝ E ((ψ v : translationLattice Γ₂) : E) *
      (φ g : E ≃ᵃⁱ[ℝ] E)⁻¹ = constVAdd ℝ E ((ψ ⟨A g v, hAv⟩ : translationLattice Γ₂) : E) at h
    rw [mul_constVAdd_mul_inv] at h
    have h0 := congrArg (fun f : E ≃ᵃⁱ[ℝ] E ↦ f 0) h
    simp only [coe_constVAdd, vadd_eq_add, add_zero] at h0
    rw [hΛ v, hΛ ⟨A g v, hAv⟩]
    exact h0
  -- Step 2: hence on all of `E`, using a basis of `E` made of lattice vectors.
  have hinter (g : Γ₁) (x : E) : B g (Λ x) = Λ (A g x) := by
    have := ZLattice.module_free ℝ (translationLattice Γ₁)
    have := ZLattice.module_finite ℝ (translationLattice Γ₁)
    let b := (Module.Free.chooseBasis ℤ (translationLattice Γ₁)).ofZLatticeBasis ℝ _
    have h : ((B g : E ≃ₗᵢ[ℝ] E).toLinearEquiv.toLinearMap ∘ₗ Λ.toLinearMap) =
        Λ.toLinearMap ∘ₗ (A g).toLinearEquiv.toLinearMap := by
      refine b.ext fun i ↦ ?_
      simp only [b, Module.Basis.ofZLatticeBasis_apply, LinearMap.coe_comp, comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      exact hinter_lattice g _
    exact LinearMap.congr_fun h x
  -- Step 3: the defect `δ g = φ g 0 - Λ (g 0)` is a cocycle vanishing on translations.
  let δ : Γ₁ → E := fun g ↦ (φ g : E ≃ᵃⁱ[ℝ] E) 0 - Λ ((g : E ≃ᵃⁱ[ℝ] E) 0)
  have hδmul (g h : Γ₁) : δ (g * h) = δ g + B g (δ h) := by
    simp only [δ, map_mul, Subgroup.coe_mul, coe_mul, comp_apply]
    rw [apply_eq_add (φ g : E ≃ᵃⁱ[ℝ] E), apply_eq_add (g : E ≃ᵃⁱ[ℝ] E), map_add, ← hinter,
      map_sub]
    change _ = _ + (B g ((φ h : E ≃ᵃⁱ[ℝ] E) 0) - B g (Λ ((h : E ≃ᵃⁱ[ℝ] E) 0)))
    abel
  have hδtrans (t : Γ₁) (ht : t ∈ (translationSubgroup Γ₁).subgroupOf Γ₁) : δ t = 0 := by
    have ht' := (Subgroup.mem_subgroupOf).1 ht
    obtain ⟨v, hv, hvt⟩ := mem_translationSubgroup_iff.1 ht'
    have htv : t = ⟨constVAdd ℝ E v, hv⟩ := Subtype.ext hvt
    subst htv
    simp only [δ]
    rw [hψ ⟨v, hv⟩]
    change ψ ⟨v, hv⟩ + 0 - Λ (v + 0) = 0
    rw [add_zero, add_zero, hΛ ⟨v, hv⟩, sub_self]
  -- Step 4: average the defect over the finite set of cosets of the translations.
  have := h₁.finiteIndex_translationSubgroup
  set T := (translationSubgroup Γ₁).subgroupOf Γ₁
  have : Finite (Γ₁ ⧸ T) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Γ₁ ⧸ T)
  let δQ : Γ₁ ⧸ T → E := Quotient.lift δ fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ T := QuotientGroup.leftRel_apply.1 hab
    have h := hδmul a (a⁻¹ * b)
    rw [mul_inv_cancel_left, hδtrans _ hmem, map_zero, add_zero] at h
    exact h.symm
  have hδQ (g : Γ₁) (q : Γ₁ ⧸ T) : δQ (g • q) = δ g + B g (δQ q) := by
    induction q using QuotientGroup.induction_on with
    | H h => exact hδmul g h
  set S := ∑ q, δQ q
  set n : ℝ := (Fintype.card (Γ₁ ⧸ T) : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set s := n⁻¹ • S
  have hs (g : Γ₁) : δ g + B g s = s := by
    have hsum : ∑ q, δQ (g • q) = S :=
      Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl
    simp only [hδQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at hsum
    have h := congrArg (fun y ↦ n⁻¹ • y) hsum
    simp only [smul_add] at h
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul] at h
    rw [show s = n⁻¹ • S from rfl, map_smul]
    exact h
  -- Step 5: the affine map `x ↦ s + Λ x` intertwines `g` and `φ g`.
  refine ⟨Λ.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E s), fun g x ↦ ?_⟩
  change (φ g : E ≃ᵃⁱ[ℝ] E) (s + Λ x) = s + Λ ((g : E ≃ᵃⁱ[ℝ] E) x)
  have hδ : (φ g : E ≃ᵃⁱ[ℝ] E) 0 = δ g + Λ ((g : E ≃ᵃⁱ[ℝ] E) 0) := by
    simp only [δ]
    abel
  have h1 : (φ g : E ≃ᵃⁱ[ℝ] E) (s + Λ x) = δ g + Λ ((g : E ≃ᵃⁱ[ℝ] E) 0) + (B g s + Λ (A g x)) := by
    rw [apply_eq_add (φ g : E ≃ᵃⁱ[ℝ] E), hδ, map_add]
    change _ + (B g s + B g (Λ x)) = _
    rw [hinter]
  have h2 : Λ ((g : E ≃ᵃⁱ[ℝ] E) x) = Λ ((g : E ≃ᵃⁱ[ℝ] E) 0) + Λ (A g x) := by
    rw [apply_eq_add (g : E ≃ᵃⁱ[ℝ] E), map_add]
  rw [h1, h2]
  calc δ g + Λ ((g : E ≃ᵃⁱ[ℝ] E) 0) + (B g s + Λ (A g x))
      = (δ g + B g s) + (Λ ((g : E ≃ᵃⁱ[ℝ] E) 0) + Λ (A g x)) := by abel
    _ = s + (Λ ((g : E ≃ᵃⁱ[ℝ] E) 0) + Λ (A g x)) := by rw [hs g]

/-- **Isomorphic crystallographic groups are conjugate in the affine group.** If two
crystallographic groups `Γ₁` and `Γ₂` of affine isometries of `E` are isomorphic, some affine
automorphism `α` of `E` conjugates the affine maps of `Γ₁` onto those of `Γ₂`. -/
theorem IsCrystallographic.exists_affineEquiv_conj (h₁ : IsCrystallographic Γ₁)
    (h₂ : IsCrystallographic Γ₂) (φ : Γ₁ ≃* Γ₂) :
    ∃ α : E ≃ᵃ[ℝ] E, ∀ f : E ≃ᵃ[ℝ] E,
      (∃ g ∈ Γ₁, f = α * g.toAffineEquiv * α⁻¹) ↔ ∃ h ∈ Γ₂, f = h.toAffineEquiv := by
  obtain ⟨α, hα⟩ := h₁.exists_affineEquiv_apply_eq h₂ φ
  have hconj (g : Γ₁) : α * (g : E ≃ᵃⁱ[ℝ] E).toAffineEquiv * α⁻¹ =
      (φ g : E ≃ᵃⁱ[ℝ] E).toAffineEquiv := by
    ext x
    simp only [AffineEquiv.coe_mul, comp_apply, coe_toAffineEquiv]
    rw [← hα g, AffineEquiv.inv_def, AffineEquiv.apply_symm_apply]
  refine ⟨α, fun f ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨φ ⟨g, hg⟩, (φ ⟨g, hg⟩).2, hconj ⟨g, hg⟩⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨φ.symm ⟨h, hh⟩, (φ.symm ⟨h, hh⟩).2, ?_⟩
    rw [hconj, MulEquiv.apply_symm_apply]

end AffineIsometryEquiv
