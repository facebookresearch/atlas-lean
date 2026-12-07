/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.AffineRigidity
public import MathlibExt.Geometry.Euclidean.Crystallographic.Normalization
public import MathlibExt.GroupTheory.GroupExtension.FiniteClasses

/-!
# Finitely many crystallographic groups in each dimension

Let `E` be a finite-dimensional real inner product space. This file proves that the crystallographic
groups of affine isometries of `E` fall into finitely many isomorphism classes
(`AffineIsometryEquiv.exists_finite_family_mulEquiv`), hence, by the affine rigidity of
crystallographic groups, into finitely many classes up to conjugation by affine automorphisms of
`E` (`AffineIsometryEquiv.exists_finite_family_affineEquiv_conj`).

* A linear automorphism `Φ` of `E` matching the translation lattices and the point groups of two
  groups `Γ` and `Γ₀` of affine isometries (`AffineIsometryEquiv.IsLatticePointMatch`) makes `Γ`
  an extension of the point group of `Γ₀` by the translation lattice of `Γ₀`
  (`AffineIsometryEquiv.IsLatticePointMatch.extension`), inducing the natural action
  `AffineIsometryEquiv.latticeAction`. For `Φ = id`
  (`AffineIsometryEquiv.IsLatticePointMatch.refl`), this presents a group of affine isometries as
  an extension of its point group by its translation lattice.
* By normalization, every crystallographic group is isomorphic to one whose translation lattice is
  full-scale and contains a basis `u` of unit vectors. In such a basis, the translation lattice
  and the point group are described by finitely many data: lattice vectors have coordinates in
  `d⁻¹ ℤ`, and the matrices of the point group, multiplied by `d`, are integer matrices with
  entries bounded in terms of `n = finrank ℝ E` only. Two normalized groups with the same data are
  matched by the linear map sending one normalized basis to the other.
* For a fixed reference group, the extensions of its point group by its translation lattice fall
  into finitely many isomorphism classes, by the finiteness of extensions of a finite group by a
  lattice.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, Chapter 7, §7.5 (Bieberbach's third theorem and the normalization of
  crystallographic groups).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Module Set Submodule.IsFullScale

open InnerProductSpace (packingBound)

noncomputable section

namespace AffineIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Extensions of point groups by translation lattices -/

omit [FiniteDimensional ℝ E] in
/-- An element of the point group sends the translation lattice into itself. -/
theorem apply_mem_translationLattice {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {A : E ≃ₗᵢ[ℝ] E}
    (hA : A ∈ pointGroup Γ) {v : E} (hv : v ∈ translationLattice Γ) :
    A v ∈ translationLattice Γ := by
  obtain ⟨f, hf, rfl⟩ := hA
  change f.linearIsometryEquiv v ∈ translationLattice Γ
  rw [mem_translationLattice, ← mul_constVAdd_mul_inv]
  exact Γ.mul_mem (Γ.mul_mem hf hv) (Γ.inv_mem hf)

omit [FiniteDimensional ℝ E] in
/-- The linear part of an element of `Γ` lies in the point group of `Γ`. -/
theorem linearIsometryEquiv_mem_pointGroup {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {f : E ≃ᵃⁱ[ℝ] E}
    (hf : f ∈ Γ) : f.linearIsometryEquiv ∈ pointGroup Γ :=
  ⟨f, hf, rfl⟩

/-- The action of the point group on the translation lattice, as automorphisms of the
multiplicative group of the lattice. -/
def latticeAction (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) :
    pointGroup Γ →* MulAut (Multiplicative (translationLattice Γ)) :=
  MonoidHom.mk' (fun B ↦ AddEquiv.toMultiplicative
    { toFun := fun v ↦ ⟨(B : E ≃ₗᵢ[ℝ] E) (v : E), apply_mem_translationLattice B.2 v.2⟩
      invFun := fun v ↦ ⟨(B⁻¹ : pointGroup Γ).1 (v : E), apply_mem_translationLattice B⁻¹.2 v.2⟩
      left_inv := fun v ↦ Subtype.ext ((B : E ≃ₗᵢ[ℝ] E).symm_apply_apply (v : E))
      right_inv := fun v ↦ Subtype.ext ((B : E ≃ₗᵢ[ℝ] E).apply_symm_apply (v : E))
      map_add' := fun v w ↦ Subtype.ext (map_add (B : E ≃ₗᵢ[ℝ] E) (v : E) w) })
    fun _ _ ↦ by ext; rfl

omit [FiniteDimensional ℝ E] in
/-- An element `B` of the point group acts on the translation lattice by applying `B`. -/
theorem latticeAction_apply (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (B : pointGroup Γ)
    (v : Multiplicative (translationLattice Γ)) :
    ((latticeAction Γ B v).toAdd : E) = (B : E ≃ₗᵢ[ℝ] E) (v.toAdd : E) :=
  rfl

/-- A linear automorphism `Φ` of `E` matches two groups `Γ` and `Γ₀` of affine isometries if it
maps the translation lattice of `Γ` onto that of `Γ₀` and conjugates the point group of `Γ` onto
that of `Γ₀`. -/
structure IsLatticePointMatch (Γ Γ₀ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (Φ : E ≃ₗ[ℝ] E) : Prop where
  mem_translationLattice_iff : ∀ x, x ∈ translationLattice Γ ↔ Φ x ∈ translationLattice Γ₀
  exists_pointGroup : ∀ A ∈ pointGroup Γ, ∃ B ∈ pointGroup Γ₀, ∀ x, Φ (A x) = B (Φ x)
  exists_pointGroup_symm : ∀ B ∈ pointGroup Γ₀, ∃ A ∈ pointGroup Γ, ∀ x, Φ (A x) = B (Φ x)

variable {Γ Γ₀ : Subgroup (E ≃ᵃⁱ[ℝ] E)} {Φ : E ≃ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
private theorem eq_of_comp_eq {A B B' : E ≃ₗᵢ[ℝ] E} (hB : ∀ x, Φ (A x) = B (Φ x))
    (hB' : ∀ x, Φ (A x) = B' (Φ x)) : B = B' := by
  ext y
  rw [← Φ.apply_symm_apply y, ← hB, hB']

namespace IsLatticePointMatch

omit [FiniteDimensional ℝ E] in
/-- The identity matches a group with itself. -/
theorem refl (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) : IsLatticePointMatch Γ Γ (LinearEquiv.refl ℝ E) :=
  ⟨fun _ ↦ Iff.rfl, fun A hA ↦ ⟨A, hA, fun _ ↦ rfl⟩, fun B hB ↦ ⟨B, hB, fun _ ↦ rfl⟩⟩

/-- The point group element matching the linear part of `g`. -/
def pointHom (h : IsLatticePointMatch Γ Γ₀ Φ) : Γ →* pointGroup Γ₀ :=
  MonoidHom.mk' (fun g ↦ ⟨(h.exists_pointGroup _ (linearIsometryEquiv_mem_pointGroup g.2)).choose,
      (h.exists_pointGroup _ (linearIsometryEquiv_mem_pointGroup g.2)).choose_spec.1⟩) fun g k ↦ by
    apply Subtype.ext
    refine eq_of_comp_eq (A := ((g : E ≃ᵃⁱ[ℝ] E) * k).linearIsometryEquiv)
      (h.exists_pointGroup _ (linearIsometryEquiv_mem_pointGroup (g * k).2)).choose_spec.2
      fun x ↦ ?_
    have hg := (h.exists_pointGroup _ (linearIsometryEquiv_mem_pointGroup g.2)).choose_spec.2
    have hk := (h.exists_pointGroup _ (linearIsometryEquiv_mem_pointGroup k.2)).choose_spec.2
    have hmul : ((g : E ≃ᵃⁱ[ℝ] E) * k).linearIsometryEquiv =
        (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv * (k : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv :=
      map_mul (linearIsometryEquivHom E) _ _
    rw [hmul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hg, hk]
    rfl

omit [FiniteDimensional ℝ E] in
theorem apply_pointHom (h : IsLatticePointMatch Γ Γ₀ Φ) (g : Γ) (x : E) :
    Φ ((g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv x) = (h.pointHom g : E ≃ₗᵢ[ℝ] E) (Φ x) :=
  (h.exists_pointGroup _ (linearIsometryEquiv_mem_pointGroup g.2)).choose_spec.2 x

/-- The translations by vectors of the translation lattice of `Γ₀`, transported by `Φ⁻¹`. -/
def latticeHom (h : IsLatticePointMatch Γ Γ₀ Φ) : Multiplicative (translationLattice Γ₀) →* Γ :=
  ((constVAddHom E).comp (AddMonoidHom.toMultiplicative
    ((Φ.symm : E →ₗ[ℝ] E).toAddMonoidHom.comp (translationLattice Γ₀).subtype.toAddMonoidHom))
    ).codRestrict Γ fun v ↦ by
      change constVAdd ℝ E (Φ.symm (v.toAdd : E)) ∈ Γ
      rw [← mem_translationLattice, h.mem_translationLattice_iff, Φ.apply_symm_apply]
      exact v.toAdd.2

omit [FiniteDimensional ℝ E] in
theorem coe_latticeHom (h : IsLatticePointMatch Γ Γ₀ Φ)
    (v : Multiplicative (translationLattice Γ₀)) :
    (h.latticeHom v : E ≃ᵃⁱ[ℝ] E) = constVAdd ℝ E (Φ.symm (v.toAdd : E)) :=
  rfl

/-- `Γ` as an extension of the point group of `Γ₀` by the translation lattice of `Γ₀`. -/
def extension (h : IsLatticePointMatch Γ Γ₀ Φ) :
    GroupExtension (Multiplicative (translationLattice Γ₀)) Γ (pointGroup Γ₀) where
  inl := h.latticeHom
  rightHom := h.pointHom
  inl_injective v w hvw := by
    have h1 := congrArg (fun g : Γ ↦ (g : E ≃ᵃⁱ[ℝ] E) 0) hvw
    simp only [coe_latticeHom, coe_constVAdd, vadd_eq_add, add_zero] at h1
    exact Multiplicative.toAdd.injective (Subtype.ext (Φ.symm.injective h1))
  range_inl_eq_ker_rightHom := by
    ext g
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      refine Subtype.ext (eq_of_comp_eq (A := (h.latticeHom v : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv)
        (h.apply_pointHom _) fun x ↦ ?_)
      rw [coe_latticeHom, linearIsometryEquiv_constVAdd]
      rfl
    · intro hg
      have hlin : (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
        ext x
        apply Φ.injective
        rw [h.apply_pointHom, hg]
        rfl
      have hg0 := (linearIsometryEquiv_eq_refl_iff _).1 hlin
      have hmem : (g : E ≃ᵃⁱ[ℝ] E) 0 ∈ translationLattice Γ := by
        rw [mem_translationLattice, ← hg0]
        exact g.2
      refine ⟨Multiplicative.ofAdd ⟨Φ ((g : E ≃ᵃⁱ[ℝ] E) 0),
        (h.mem_translationLattice_iff _).1 hmem⟩, Subtype.ext ?_⟩
      rw [coe_latticeHom, toAdd_ofAdd, Φ.symm_apply_apply]
      exact hg0.symm
  rightHom_surjective B := by
    obtain ⟨A, ⟨g, hg, rfl⟩, hA⟩ := h.exists_pointGroup_symm B B.2
    exact ⟨⟨g, hg⟩, Subtype.ext (eq_of_comp_eq (h.apply_pointHom _) hA)⟩

omit [FiniteDimensional ℝ E] in
/-- The extension induces the natural action of the point group of `Γ₀` on its lattice. -/
theorem extension_conjAct (h : IsLatticePointMatch Γ Γ₀ Φ) :
    h.extension.conjAct = (latticeAction Γ₀).comp h.extension.rightHom := by
  ext g v : 2
  apply h.extension.inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  apply Subtype.ext
  change (g : E ≃ᵃⁱ[ℝ] E) * h.latticeHom v * (g : E ≃ᵃⁱ[ℝ] E)⁻¹ =
    h.latticeHom (latticeAction Γ₀ (h.pointHom g) v)
  rw [coe_latticeHom, coe_latticeHom, mul_constVAdd_mul_inv]
  congr 1
  apply Φ.injective
  rw [Φ.apply_symm_apply, h.apply_pointHom, Φ.apply_symm_apply]
  rfl

end IsLatticePointMatch

/-! ### Normalized groups and their codes -/

/-- The common denominator `d = (packingBound n (n / 2))!` of the coordinates of lattice vectors in
a normalized basis. -/
private abbrev normalizedDenom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℕ :=
  (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial

/-- The bound `d * packingBound n (n / 2 + 1)` on the entries of `d` times the matrices of the point
group in a normalized basis. -/
private abbrev normalizedEntryBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℕ :=
  normalizedDenom E * packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1)

/-- A basis `u` of `E` is normalized for `Γ` if the translation lattice of `Γ` is full-scale and
contains the vectors of `u`, which have norm `1`. -/
private def IsNormalizedBasis (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (u : Basis (Fin (finrank ℝ E)) ℝ E) :
    Prop :=
  (translationLattice Γ).IsFullScale ∧ ∀ i, u i ∈ translationLattice Γ ∧ ‖u i‖ = 1

/-- The coordinates in a normalized basis of the lattice vectors, multiplied by `d` and reduced
modulo `d`. -/
private def latticeCode (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (u : Basis (Fin (finrank ℝ E)) ℝ E) :
    Set (Fin (finrank ℝ E) → ZMod (normalizedDenom E)) :=
  {m | ∃ v ∈ translationLattice Γ,
    ∀ i, ((round ((normalizedDenom E : ℝ) * u.repr v i) : ℤ) : ZMod (normalizedDenom E)) = m i}

/-- The matrices in a normalized basis of the elements of the point group, multiplied by `d`. -/
private def pointCode (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (u : Basis (Fin (finrank ℝ E)) ℝ E) :
    Set (Fin (finrank ℝ E) → Fin (finrank ℝ E) →
      Icc (-(normalizedEntryBound E : ℤ)) (normalizedEntryBound E)) :=
  {M | ∃ A ∈ pointGroup Γ,
    ∀ i j, ((M i j : ℤ) : ℝ) = normalizedDenom E * u.repr (A (u j)) i}

/-- In a normalized basis, lattice vectors have coordinates in `d⁻¹ ℤ`. -/
private theorem exists_int_mul_repr {u : Basis (Fin (finrank ℝ E)) ℝ E}
    (hu : IsNormalizedBasis Γ u) {v : E}
    (hv : v ∈ translationLattice Γ) (i : Fin (finrank ℝ E)) :
    ∃ z : ℤ, (normalizedDenom E : ℝ) * u.repr v i = z := by
  have hmem := hu.1.factorial_smul_mem_span u (fun i ↦ (hu.2 i).1) (fun i ↦ (hu.2 i).2.le) hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  refine ⟨c i, ?_⟩
  have hrepr : u.repr ((normalizedDenom E) • v) i = c i := by
    rw [← hc]
    have h : ∑ k, c k • u k = ∑ k, (c k : ℝ) • u k :=
      Finset.sum_congr rfl fun k _ ↦ (Int.cast_smul_eq_zsmul ℝ _ _).symm
    rw [h, u.repr_sum_self]
  rw [← hrepr, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

/-- A linear map preserving coordinates in normalized bases, for groups with the same lattice code,
sends the translation lattice of the first group into that of the second. -/
private theorem apply_mem_of_latticeCode_eq {u u₀ : Basis (Fin (finrank ℝ E)) ℝ E}
    (hu : IsNormalizedBasis Γ u)
    (hu₀ : IsNormalizedBasis Γ₀ u₀) (hcode : latticeCode Γ u = latticeCode Γ₀ u₀)
    (Φ : E ≃ₗ[ℝ] E) (hΦ : ∀ x i, u₀.repr (Φ x) i = u.repr x i) {x : E}
    (hx : x ∈ translationLattice Γ) : Φ x ∈ translationLattice Γ₀ := by
  set d := normalizedDenom E
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  choose z hz using exists_int_mul_repr hu hx
  have hm : (fun i ↦ ((z i : ℤ) : ZMod d)) ∈ latticeCode Γ u :=
    ⟨x, hx, fun i ↦ by rw [hz, round_intCast]⟩
  rw [hcode] at hm
  obtain ⟨v, hv, hvm⟩ := hm
  choose w hw using exists_int_mul_repr hu₀ hv
  have hk (i : Fin (finrank ℝ E)) : ∃ k : ℤ, z i - w i = d * k := by
    have h := hvm i
    rw [hw, round_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    exact h
  choose k hk using hk
  have hdiff : Φ x - v = ∑ i, k i • u₀ i := by
    apply u₀.repr.injective
    ext i
    have h1 : (d : ℝ) * (u₀.repr (Φ x - v) i) = d * k i := by
      rw [map_sub, Finsupp.sub_apply, hΦ, mul_sub, hz, hw]
      exact_mod_cast hk i
    have h2 : ∑ j, k j • u₀ j = ∑ j, (k j : ℝ) • u₀ j :=
      Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ _ _).symm
    rw [h2, u₀.repr_sum_self]
    exact mul_left_cancel₀ hd h1
  have hspan : Submodule.span ℤ (range u₀) ≤ translationLattice Γ₀ :=
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ (hu₀.2 i).1)
  have hmem : Φ x - v ∈ translationLattice Γ₀ := by
    rw [hdiff]
    exact hspan (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have := (translationLattice Γ₀).add_mem hmem hv
  rwa [sub_add_cancel] at this

/-- A linear map preserving coordinates in normalized bases, for groups with the same point code,
conjugates the point group of the first group into that of the second. -/
private theorem exists_pointGroup_of_pointCode_eq {u u₀ : Basis (Fin (finrank ℝ E)) ℝ E}
    (hu : IsNormalizedBasis Γ u)
    (hcode : pointCode Γ u = pointCode Γ₀ u₀)
    (Φ : E ≃ₗ[ℝ] E) (hΦ : ∀ x i, u₀.repr (Φ x) i = u.repr x i) {A : E ≃ₗᵢ[ℝ] E}
    (hA : A ∈ pointGroup Γ) : ∃ B ∈ pointGroup Γ₀, ∀ x, Φ (A x) = B (Φ x) := by
  set d := normalizedDenom E
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hint (i j : Fin (finrank ℝ E)) := hu.1.exists_int_eq_mul_repr u (fun i ↦ (hu.2 i).1)
    (fun i ↦ (hu.2 i).2.le) A.toLinearEquiv.toLinearMap
    (fun v hv ↦ apply_mem_translationLattice hA hv)
    (fun j ↦ by rw [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, A.norm_map,
      (hu.2 j).2]) i j
  choose M hM hMb using hint
  have hMc : (fun i j ↦ (⟨M i j, abs_le.1 (hMb i j)⟩ :
      Icc (-(normalizedEntryBound E : ℤ)) (normalizedEntryBound E))) ∈ pointCode Γ u :=
    ⟨A, hA, fun i j ↦ hM i j⟩
  rw [hcode] at hMc
  obtain ⟨B, hB, hBM⟩ := hMc
  refine ⟨B, hB, fun x ↦ ?_⟩
  have hΦu (j : Fin (finrank ℝ E)) : Φ (u j) = u₀ j := by
    apply u₀.repr.injective
    ext i
    rw [hΦ, u.repr_self, u₀.repr_self]
  have hbasis (j : Fin (finrank ℝ E)) : Φ (A (u j)) = B (Φ (u j)) := by
    rw [hΦu]
    apply u₀.repr.injective
    ext i
    rw [hΦ]
    have h := (hBM i j).symm.trans (hM i j)
    exact (mul_left_cancel₀ hd h).symm
  have hlin : (Φ : E →ₗ[ℝ] E) ∘ₗ A.toLinearEquiv.toLinearMap =
      B.toLinearEquiv.toLinearMap ∘ₗ (Φ : E →ₗ[ℝ] E) :=
    u.ext fun j ↦ hbasis j
  exact LinearMap.congr_fun hlin x

/-- Two groups with normalized bases and the same codes are matched by the linear map sending one
basis to the other. -/
private theorem isLatticePointMatch_of_code_eq {u u₀ : Basis (Fin (finrank ℝ E)) ℝ E}
    (hu : IsNormalizedBasis Γ u)
    (hu₀ : IsNormalizedBasis Γ₀ u₀) (hlat : latticeCode Γ u = latticeCode Γ₀ u₀)
    (hpt : pointCode Γ u = pointCode Γ₀ u₀) :
    IsLatticePointMatch Γ Γ₀ (u.equiv u₀ (Equiv.refl _)) := by
  set Φ := u.equiv u₀ (Equiv.refl _)
  have hΦ (x : E) (i : Fin (finrank ℝ E)) : u₀.repr (Φ x) i = u.repr x i := by
    have h : (u₀.coord i) ∘ₗ (Φ : E →ₗ[ℝ] E) = u.coord i := by
      refine u.ext fun j ↦ ?_
      simp [Φ, Module.Basis.equiv_apply, Finsupp.single_apply, eq_comm]
    exact LinearMap.congr_fun h x
  have hΦ' (y : E) (i : Fin (finrank ℝ E)) : u.repr (Φ.symm y) i = u₀.repr y i := by
    rw [← hΦ, Φ.apply_symm_apply]
  refine ⟨fun x ↦ ⟨apply_mem_of_latticeCode_eq hu hu₀ hlat Φ hΦ, fun hx ↦ ?_⟩,
    fun A hA ↦ exists_pointGroup_of_pointCode_eq hu hpt Φ hΦ hA, fun B hB ↦ ?_⟩
  · have := apply_mem_of_latticeCode_eq hu₀ hu hlat.symm Φ.symm hΦ' hx
    rwa [Φ.symm_apply_apply] at this
  · obtain ⟨A, hA, hBA⟩ := exists_pointGroup_of_pointCode_eq hu₀ hpt.symm Φ.symm hΦ' hB
    refine ⟨A, hA, fun x ↦ ?_⟩
    have := hBA (Φ x)
    rw [Φ.symm_apply_apply] at this
    rw [← this, Φ.apply_symm_apply]

/-! ### Finitely many crystallographic groups -/

omit [FiniteDimensional ℝ E] in
private theorem isMulTorsionFree_multiplicative (L : Submodule ℤ E) :
    IsMulTorsionFree (Multiplicative L) :=
  ⟨fun n hn a b _ h ↦ by
    have h' : (n : ℝ) • ((Multiplicative.toAdd a : L) : E) =
        (n : ℝ) • ((Multiplicative.toAdd b : L) : E) := by
      have := congrArg (fun x : Multiplicative L ↦ ((Multiplicative.toAdd x : L) : E)) h
      simpa only [toAdd_pow, AddSubmonoidClass.coe_nsmul, Nat.cast_smul_eq_nsmul] using this
    exact Multiplicative.toAdd.injective
      (Subtype.ext (smul_right_injective E (by exact_mod_cast hn) h'))⟩

/-- **Bieberbach's third theorem.** There are finitely many crystallographic groups of affine
isometries of `E` up to isomorphism: some finite family of crystallographic groups contains a group
isomorphic to every crystallographic group. -/
theorem exists_finite_family_mulEquiv :
    ∃ (k : ℕ) (Γ : Fin k → Subgroup (E ≃ᵃⁱ[ℝ] E)), (∀ i, IsCrystallographic (Γ i)) ∧
      ∀ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E), IsCrystallographic Γ' → ∃ i, Nonempty (Γ' ≃* Γ i) := by
  classical
  have : NeZero (normalizedDenom E) := ⟨(Nat.factorial_pos _).ne'⟩
  set X := {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E) // IsCrystallographic Γ}
  -- Normalize every crystallographic group.
  have hnorm (Γ : X) : ∃ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E), IsCrystallographic Γ' ∧
      Nonempty ((Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) ≃* Γ') ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, IsNormalizedBasis Γ' u := by
    obtain ⟨Γ', hΓ', he, hfs, u, hu⟩ := Γ.2.exists_normalized
    exact ⟨Γ', hΓ', he, u, hfs, hu⟩
  choose nor hnorC hnorE nb hnb using hnorm
  -- The finitely many codes.
  let code : X → Set (Fin (finrank ℝ E) → ZMod (normalizedDenom E)) ×
      Set (Fin (finrank ℝ E) → Fin (finrank ℝ E) →
        Icc (-(normalizedEntryBound E : ℤ)) (normalizedEntryBound E)) :=
    fun Γ ↦ (latticeCode (nor Γ) (nb Γ), pointCode (nor Γ) (nb Γ))
  let ref : range code → X := fun c ↦ c.2.choose
  have href (c : range code) : code (ref c) = c := c.2.choose_spec
  -- For each code, the extensions of the reference point group by the reference lattice.
  have hfam (c : range code) : ∃ (ι : Type _) (_ : Finite ι) (G : ι → Type _)
      (_ : ∀ i, Group (G i)) (S : ∀ i, GroupExtension (Multiplicative
        (translationLattice (nor (ref c)))) (G i) (pointGroup (nor (ref c)))),
      (∀ i, (S i).conjAct = (latticeAction (nor (ref c))).comp (S i).rightHom) ∧
      ∀ (E' : Type _) [Group E'] (S' : GroupExtension (Multiplicative
        (translationLattice (nor (ref c)))) E' (pointGroup (nor (ref c)))),
        S'.conjAct = (latticeAction (nor (ref c))).comp S'.rightHom →
          ∃ i, Nonempty (G i ≃* E') := by
    have hc := hnorC (ref c)
    have := hc.discreteTopology
    have := hc.isZLattice
    have := hc.finite_pointGroup
    have : Group.FG (Multiplicative (translationLattice (nor (ref c)))) :=
      AddGroup.fg_iff_mul_fg.1 (Module.Finite.iff_addGroup_fg.1
        (ZLattice.module_finite ℝ (translationLattice (nor (ref c)))))
    have := isMulTorsionFree_multiplicative (translationLattice (nor (ref c)))
    exact GroupExtension.exists_finite_family_mulEquiv (latticeAction (nor (ref c)))
  choose ι hι G hG S hSρ hSiso using hfam
  -- Every crystallographic group is isomorphic to one of the groups `G c i`.
  have hiso (Γ : X) : ∃ j : Σ c : range code, ι c,
      Nonempty ((Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) ≃* G j.1 j.2) := by
    set c : range code := ⟨code Γ, Γ, rfl⟩
    have hcode : code Γ = code (ref c) := (href c).symm
    have hmatch := isLatticePointMatch_of_code_eq (hnb Γ) (hnb (ref c))
      (congrArg Prod.fst hcode) (congrArg Prod.snd hcode)
    obtain ⟨i, ⟨e⟩⟩ := hSiso c (nor Γ) hmatch.extension hmatch.extension_conjAct
    obtain ⟨e'⟩ := hnorE Γ
    exact ⟨⟨c, i⟩, ⟨e'.trans e.symm⟩⟩
  -- Choose a crystallographic representative for each realized group `G c i`.
  set R := {j : Σ c : range code, ι c //
    ∃ Γ : X, Nonempty ((Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) ≃* G j.1 j.2)}
  have : ∀ c, Finite (ι c) := hι
  have : Finite R := inferInstance
  let rep : R → X := fun j ↦ j.2.choose
  have hrep (j : R) : Nonempty (((rep j : X) : Subgroup (E ≃ᵃⁱ[ℝ] E)) ≃* G j.1.1 j.1.2) :=
    j.2.choose_spec
  obtain ⟨k, ⟨eR⟩⟩ := Finite.exists_equiv_fin R
  refine ⟨k, fun i ↦ (rep (eR.symm i) : Subgroup (E ≃ᵃⁱ[ℝ] E)),
    fun i ↦ (rep (eR.symm i)).2, fun Γ' hΓ' ↦ ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := hiso ⟨Γ', hΓ'⟩
  set r : R := ⟨j, ⟨Γ', hΓ'⟩, ⟨e⟩⟩
  refine ⟨eR r, ?_⟩
  change Nonempty (Γ' ≃* ((rep (eR.symm (eR r)) : X) : Subgroup (E ≃ᵃⁱ[ℝ] E)))
  rw [eR.symm_apply_apply r]
  obtain ⟨e₀⟩ := hrep r
  exact ⟨e.trans e₀.symm⟩

/-- **Bieberbach's third theorem**, affine form. Some finite family of crystallographic groups of
affine isometries of `E` contains, for every crystallographic group `Γ'`, a group conjugate to `Γ'`
by an affine automorphism of `E`. -/
theorem exists_finite_family_affineEquiv_conj :
    ∃ (k : ℕ) (Γ : Fin k → Subgroup (E ≃ᵃⁱ[ℝ] E)), (∀ i, IsCrystallographic (Γ i)) ∧
      ∀ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E), IsCrystallographic Γ' → ∃ i, ∃ α : E ≃ᵃ[ℝ] E,
        ∀ f : E ≃ᵃ[ℝ] E, (∃ g ∈ Γ i, f = α * g.toAffineEquiv * α⁻¹) ↔
          ∃ h ∈ Γ', f = h.toAffineEquiv := by
  obtain ⟨k, Γ, hΓ, hiso⟩ := exists_finite_family_mulEquiv (E := E)
  refine ⟨k, Γ, hΓ, fun Γ' hΓ' ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hiso Γ' hΓ'
  exact ⟨i, (hΓ i).exists_affineEquiv_conj hΓ' e.symm⟩

end AffineIsometryEquiv
