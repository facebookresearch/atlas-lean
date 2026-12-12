/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Determinants of lattices

For a discrete `ℤ`-submodule `L` of a finite-dimensional real inner product space `E`, the
determinant `latticeDet L` is `√(det G)`, where `G` is the Gram matrix of the basis
`Module.finBasis ℤ L`. This file shows that this does not depend on the basis and proves the
basic invariance properties of the determinant.

## Main results

* `latticeDet_eq_of_basis`: `latticeDet L = √(det (Gram b))` for every `ℤ`-basis `b` of `L`;
* `latticeDet_pos`, `latticeDet_bot`: the determinant of a lattice is positive, and the trivial
  lattice has determinant `1`;
* `latticeDet_span`: the `ℤ`-span of a finite `ℝ`-linearly independent family `v` is a lattice of
  determinant `√(det (Gram v))`, and `latticeDet_span_singleton`: `det (ℤ y) = ‖y‖` for `y ≠ 0`;
* `latticeDet_map_linearIsometry`, `latticeDet_map_linearIsometryEquiv`,
  `latticeDet_comap_subtype`: invariance under linear isometries and under moving a lattice into
  a subspace containing it;
* `latticeDet_map_smul`: scaling by `c ≠ 0` multiplies the determinant by `|c| ^ rank`;
* `latticeDet_map_linearMap`, `latticeDet_eq_covolume`: for a full-rank lattice,
  `det (A L) = |det A| det L`, and `latticeDet L` is the covolume of `L`.

Along the way we record the Gram-matrix identities that the later files use: the change of
basis formula `gram_eq_transpose_mul_mul` and the block formula `det_gram_sum_elim`, which
computes the Gram determinant of a concatenated family through an orthogonal projection.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024, Section 2.1.
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real Submodule
open scoped RealInnerProductSpace

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram determinant does not change when the family is reindexed by an equivalence. -/
theorem det_gram_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (v : ι → E) (e : κ ≃ ι) :
    (Matrix.gram ℝ (v ∘ e)).det = (Matrix.gram ℝ v).det := by
  rw [← Matrix.submatrix_gram, Matrix.det_submatrix_equiv_self]

/-- **Change of family.** If `w j = ∑ i, M i j • v i`, then `Gram w = Mᵀ * Gram v * M`. -/
theorem gram_eq_transpose_mul_mul {ι κ : Type*} [Fintype ι] (v : ι → E) (M : Matrix ι κ ℝ)
    (w : κ → E) (hw : ∀ j, w j = ∑ i, M i j • v i) :
    Matrix.gram ℝ w = M.transpose * Matrix.gram ℝ v * M := by
  ext j k
  simp only [Matrix.gram_apply, hw, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Integral change of family.** If `w j = ∑ i, M i j • v i` for a square integer matrix `M`,
then `det (Gram w) = (det M)² * det (Gram v)`. -/
theorem det_gram_eq_of_int_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → E)
    (M : Matrix ι ι ℤ) (hw : ∀ j, w j = ∑ i, M i j • v i) :
    (Matrix.gram ℝ w).det = ((M.det : ℤ) : ℝ) ^ 2 * (Matrix.gram ℝ v).det := by
  have h := gram_eq_transpose_mul_mul v (M.map fun x ↦ (x : ℝ)) w (fun j ↦ by
    rw [hw j]
    simp [Int.cast_smul_eq_zsmul])
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Int.cast_det]
  ring

/-- **Block formula, orthogonal case.** If every vector of `a` is orthogonal to every vector of
`c`, then the Gram determinant of the concatenated family is the product of the two Gram
determinants. -/
theorem det_gram_sum_elim_of_orthogonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : ι → E) (c : κ → E) (h : ∀ i j, ⟪a i, c j⟫ = 0) :
    (Matrix.gram ℝ (Sum.elim a c)).det = (Matrix.gram ℝ a).det * (Matrix.gram ℝ c).det := by
  have : Matrix.gram ℝ (Sum.elim a c) =
      Matrix.fromBlocks (Matrix.gram ℝ a) 0 0 (Matrix.gram ℝ c) := by
    ext (i | i) (j | j)
    · simp [Matrix.gram_apply]
    · simp [Matrix.gram_apply, h]
    · simp [Matrix.gram_apply, real_inner_comm (a j) (c i), h]
    · simp [Matrix.gram_apply]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

/-- The Gram determinant of the family `v` is the square of the determinant of `v` in an
orthonormal basis indexed by the same type. -/
theorem det_gram_eq_det_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (o : OrthonormalBasis ι ℝ E)
    (v : ι → E) : (Matrix.gram ℝ v).det = (o.toBasis.det v) ^ 2 := by
  have h := Matrix.gram_eq_conjTranspose_mul o v
  dsimp only at h
  have hm : o.toBasis.toMatrix v = Matrix.of fun i j ↦ o.repr (v j) i := by
    ext i j
    simp [Basis.toMatrix_apply]
  rw [h, Matrix.det_mul, Matrix.det_conjTranspose, Basis.det_apply, hm]
  simp [sq]

variable [FiniteDimensional ℝ E]

/-- **Block formula.** The Gram determinant of the concatenation of `a` and `c` is the Gram
determinant of `a` times the Gram determinant of the projections of the vectors of `c` onto the
orthogonal complement of the span of `a`. -/
theorem det_gram_sum_elim {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ι → E) (c : κ → E) :
    (Matrix.gram ℝ (Sum.elim a c)).det = (Matrix.gram ℝ a).det *
      (Matrix.gram ℝ (fun j ↦ (span ℝ (Set.range a))ᗮ.starProjection (c j))).det := by
  set K := span ℝ (Set.range a)
  set d : κ → E := fun j ↦ Kᗮ.starProjection (c j) with hd
  have hmem : ∀ j, c j - d j ∈ K := fun j ↦ by simp [d]
  choose α hα using fun j ↦ (mem_span_range_iff_exists_fun ℝ).1 (hmem j)
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 (Matrix.of fun i j ↦ α j i) 0 1
  have hT : ∀ j, Sum.elim a c j = ∑ k, T k j • Sum.elim a d k := by
    rintro (j | j)
    · simp [T, Fintype.sum_sum_type, Matrix.one_apply]
    · have h1 : ∑ k : ι, T (Sum.inl k) (Sum.inr j) • Sum.elim a d (Sum.inl k) = c j - d j := by
        rw [← hα j]
        simp [T]
      have h2 : ∑ k : κ, T (Sum.inr k) (Sum.inr j) • Sum.elim a d (Sum.inr k) = d j := by
        simp [T, Matrix.one_apply]
      rw [Fintype.sum_sum_type, h1, h2]
      simp
  rw [gram_eq_transpose_mul_mul _ T _ hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_gram_sum_elim_of_orthogonal a d ?_]
  · simp [T, Matrix.det_fromBlocks_zero₂₁]
  · intro i j
    exact Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i))
      (starProjection_apply_mem _ _)

end Gram

section Span

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- A `ℤ`-submodule is the `ℤ`-span of the vectors of any of its `ℤ`-bases. -/
theorem span_range_basis_coe (L : Submodule ℤ V) {ι : Type*} (b : Basis ι ℤ L) :
    span ℤ (Set.range fun i ↦ (b i : V)) = L := by
  have h := congrArg (Submodule.map L.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h
  exact h

/-- The `ℤ`-span of a finite `ℝ`-linearly independent family is discrete. -/
theorem discreteTopology_span_of_linearIndependent {ι : Type*} [Finite ι] {v : ι → V}
    (hv : LinearIndependent ℝ v) : DiscreteTopology (span ℤ (Set.range v)) := by
  set U := span ℝ (Set.range v)
  let bU : Basis ι ℝ U := Basis.span hv
  have hbU : ∀ i, (bU i : V) = v i := fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  have hspan : span ℤ (Set.range v) =
      (span ℤ (Set.range bU)).map (U.subtype.restrictScalars ℤ) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    simp [Function.comp_def, hbU]
  have hmem : ∀ x : span ℤ (Set.range v), ∃ y : span ℤ (Set.range bU), ((y : U) : V) = x := by
    rintro ⟨x, hx⟩
    rw [hspan] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨⟨y, hy⟩, rfl⟩
  choose g hg using hmem
  refine DiscreteTopology.of_continuous_injective (f := g) ?_ ?_
  · refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    exact continuous_subtype_val.congr fun x ↦ (hg x).symm
  · intro x y hxy
    apply Subtype.ext
    rw [← hg x, ← hg y, hxy]

end Span

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rank of a lattice is the dimension of its real span. -/
theorem finrank_eq_finrank_span (L : Submodule ℤ E) [DiscreteTopology L] :
    finrank ℤ L = finrank ℝ (span ℝ (L : Set E)) := by
  have h := Real.finrank_eq_int_finrank_of_discrete (s := (L : Set E)) (by rwa [span_eq])
  rw [Set.finrank, Set.finrank, span_eq] at h
  exact h.symm

/-- The vectors of a `ℤ`-basis of a lattice are linearly independent over `ℝ`. -/
theorem linearIndependent_real_of_basis (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*}
    [Finite ι] (b : Basis ι ℤ L) : LinearIndependent ℝ (fun i ↦ (b i : E)) := by
  have := Fintype.ofFinite ι
  rw [linearIndependent_iff_card_eq_finrank_span]
  have h1 : span ℝ (Set.range fun i ↦ (b i : E)) = span ℝ (L : Set E) := by
    rw [← span_span_of_tower ℤ, span_range_basis_coe L b]
  rw [Set.finrank, h1, ← finrank_eq_finrank_span, finrank_eq_card_basis b]

/-- The Gram determinant of a `ℤ`-basis of a lattice is positive. -/
theorem det_gram_pos_of_basis (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) : 0 < (Matrix.gram ℝ (fun i ↦ (b i : E))).det :=
  (Matrix.posDef_gram_of_linearIndependent (linearIndependent_real_of_basis L b)).det_pos

/-- **Basis independence of the determinant.** For every `ℤ`-basis `b` of a lattice `L`,
`latticeDet L = √(det (Gram b))`. -/
theorem latticeDet_eq_of_basis (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) :
    latticeDet L = √(Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
  rw [latticeDet_eq_sqrt_det_gram]
  congr 1
  set b₀ := finBasis ℤ L
  let e : Fin (finrank ℤ L) ≃ ι := b₀.indexEquiv b
  let b' := b.reindex e.symm
  have h1 : (Matrix.gram ℝ (fun i ↦ (b' i : E))).det =
      (Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
    have : (fun i ↦ (b' i : E)) = (fun i ↦ (b i : E)) ∘ e := by
      ext i
      simp [b']
    rw [this, det_gram_comp_equiv]
  rw [← h1]
  let M : Matrix (Fin (finrank ℤ L)) (Fin (finrank ℤ L)) ℤ := b₀.toMatrix b'
  have hM : ∀ j, (b' j : E) = ∑ i, M i j • (b₀ i : E) := by
    intro j
    conv_lhs => rw [← b₀.sum_toMatrix_smul_self b' j]
    rw [Submodule.coe_sum]
    rfl
  have hmul : M.det * (b'.toMatrix b₀).det = 1 := by
    rw [← Matrix.det_mul, b₀.toMatrix_mul_toMatrix_flip b', Matrix.det_one]
  have hdet : IsUnit M.det := isUnit_iff_exists_inv.2 ⟨_, hmul⟩
  rw [det_gram_eq_of_int_matrix _ _ M hM]
  rcases Int.isUnit_iff.1 hdet with h | h <;> simp [h]

/-- The determinant of a lattice is positive. -/
theorem latticeDet_pos (L : Submodule ℤ E) [DiscreteTopology L] : 0 < latticeDet L := by
  rw [latticeDet_eq_sqrt_det_gram]
  exact Real.sqrt_pos.2 (det_gram_pos_of_basis L _)

/-- The determinant is nonnegative; a `ℤ`-submodule that is not discrete has the junk value `0`.
-/
theorem latticeDet_nonneg (L : Submodule ℤ E) : 0 ≤ latticeDet L := by
  unfold latticeDet
  split_ifs <;> positivity

/-- A `ℤ`-submodule that is not discrete has the junk determinant `0`. -/
theorem latticeDet_of_not_discreteTopology {L : Submodule ℤ E} (h : ¬ DiscreteTopology L) :
    latticeDet L = 0 := by
  simp [latticeDet, h]

/-- The trivial lattice has determinant `1`. -/
theorem latticeDet_bot : latticeDet (⊥ : Submodule ℤ E) = 1 := by
  rw [latticeDet_eq_of_basis ⊥ (Basis.empty (⊥ : Submodule ℤ E) : Basis (Fin 0) ℤ _)]
  simp

/-- **Determinant of a span.** The `ℤ`-span of a finite `ℝ`-linearly independent family `v`
is a lattice of determinant `√(det (Gram v))`. -/
theorem latticeDet_span {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E}
    (hv : LinearIndependent ℝ v) :
    latticeDet (span ℤ (Set.range v)) = √(Matrix.gram ℝ v).det := by
  have := discreteTopology_span_of_linearIndependent hv
  have hvZ : LinearIndependent ℤ v := hv.restrict_scalars' ℤ
  rw [latticeDet_eq_of_basis _ (Basis.span hvZ)]
  simp [Basis.span_apply]

/-- The lattice `ℤ y` spanned by a nonzero vector `y` has determinant `‖y‖`. -/
theorem latticeDet_span_singleton {y : E} (hy : y ≠ 0) [DiscreteTopology (span ℤ {y})] :
    latticeDet (span ℤ {y}) = ‖y‖ := by
  classical
  have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ y) :=
    (linearIndependent_unique_iff.2 hy : LinearIndependent ℝ (fun _ : Fin 1 ↦ y)).restrict_scalars'
      ℤ
  have hrange : span ℤ (Set.range fun _ : Fin 1 ↦ y) = span ℤ {y} := by
    rw [Set.range_const]
  let b : Basis (Fin 1) ℤ (span ℤ {y}) := (Basis.span hli).map (LinearEquiv.ofEq _ _ hrange)
  have hb : ∀ i, (b i : E) = y := fun i ↦ by
    simp [b, Basis.span_apply]
  rw [latticeDet_eq_of_basis _ b, Matrix.det_unique]
  simp [Matrix.gram, hb]

section Map

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The image of a `ℤ`-submodule under a real linear map is the `ℤ`-span of the images of the
vectors of a basis. -/
theorem map_eq_span_range (L : Submodule ℤ E) (f : E →ₗ[ℝ] F) {ι : Type*} (b : Basis ι ℤ L) :
    L.map (f.restrictScalars ℤ) = span ℤ (Set.range fun i ↦ f (b i)) := by
  conv_lhs => rw [← span_range_basis_coe L b]
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

omit [FiniteDimensional ℝ F] in
/-- The image of a lattice under an injective real linear map is a lattice. -/
theorem discreteTopology_map (L : Submodule ℤ E) [DiscreteTopology L] (f : E →ₗ[ℝ] F)
    (hf : Function.Injective f) : DiscreteTopology (L.map (f.restrictScalars ℤ)) := by
  rw [map_eq_span_range L f (finBasis ℤ L)]
  exact discreteTopology_span_of_linearIndependent
    ((linearIndependent_real_of_basis L _).map' f (LinearMap.ker_eq_bot.2 hf))

omit [FiniteDimensional ℝ F] in
/-- A `ℤ`-submodule whose image under an injective real linear map is discrete is discrete. -/
theorem discreteTopology_of_map (L : Submodule ℤ E) (f : E →ₗ[ℝ] F) (hf : Function.Injective f)
    [DiscreteTopology (L.map (f.restrictScalars ℤ))] : DiscreteTopology L := by
  have h : (L.map (f.restrictScalars ℤ)).comap (f.restrictScalars ℤ) = L :=
    Submodule.comap_map_eq_of_injective (f := f.restrictScalars ℤ) hf L
  have := ZLattice.comap_discreteTopology ℝ (L.map (f.restrictScalars ℤ))
    (e := f) f.continuous_of_finiteDimensional hf
  rw [← h]
  exact this

/-- The determinant of the image of a lattice under an injective real linear map `f`, computed
from a `ℤ`-basis `b` of the lattice: `√(det (Gram (f ∘ b)))`. -/
theorem latticeDet_map_of_injective (L : Submodule ℤ E) [DiscreteTopology L] (f : E →ₗ[ℝ] F)
    (hf : Function.Injective f) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    latticeDet (L.map (f.restrictScalars ℤ)) = √(Matrix.gram ℝ (fun i ↦ f (b i))).det := by
  rw [map_eq_span_range L f b]
  exact latticeDet_span ((linearIndependent_real_of_basis L b).map' f (LinearMap.ker_eq_bot.2 hf))

/-- **Isometry invariance.** A linear isometry (not necessarily onto) preserves the determinant
of every `ℤ`-submodule. -/
theorem latticeDet_map_linearIsometry (L : Submodule ℤ E) (f : E →ₗᵢ[ℝ] F) :
    latticeDet (L.map (f.toLinearMap.restrictScalars ℤ)) = latticeDet L := by
  by_cases h : DiscreteTopology L
  · rw [latticeDet_map_of_injective L f.toLinearMap f.injective (finBasis ℤ L),
      latticeDet_eq_sqrt_det_gram]
    congr 2
    ext i j
    simp [Matrix.gram_apply]
  · have h' : ¬ DiscreteTopology (L.map (f.toLinearMap.restrictScalars ℤ)) := fun h' ↦
      h (discreteTopology_of_map L f.toLinearMap f.injective)
    rw [latticeDet_of_not_discreteTopology h, latticeDet_of_not_discreteTopology h']

/-- **Isometry invariance.** A linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` preserves the
determinant of every `ℤ`-submodule. -/
theorem latticeDet_map_linearIsometryEquiv (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] F) :
    latticeDet (L.map (e.toLinearMap.restrictScalars ℤ)) = latticeDet L :=
  latticeDet_map_linearIsometry L e.toLinearIsometry

end Map

/-- **Moving a lattice into a subspace.** If `L ≤ W`, then the lattice `L` seen inside `W`
(the comap of `L` along the inclusion `W → E`) has the same determinant as `L`. -/
theorem latticeDet_comap_subtype (W : Submodule ℝ E) (L : Submodule ℤ E)
    (hL : L ≤ W.restrictScalars ℤ) :
    latticeDet (L.comap (W.subtype.restrictScalars ℤ)) = latticeDet L := by
  have h : (L.comap (W.subtype.restrictScalars ℤ)).map (W.subtype.restrictScalars ℤ) = L :=
    Submodule.map_comap_eq_self fun x hx ↦ LinearMap.mem_range.2 ⟨⟨x, hL hx⟩, rfl⟩
  conv_rhs => rw [← h]
  exact (latticeDet_map_linearIsometry _ W.subtypeₗᵢ).symm

/-- **Scaling.** For `c ≠ 0`, `latticeDet (c • L) = |c| ^ rank L * latticeDet L`. -/
theorem latticeDet_map_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    latticeDet (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) =
      |c| ^ finrank ℤ L * latticeDet L := by
  have hinj : Function.Injective (c • LinearMap.id : E →ₗ[ℝ] E) := fun x y hxy ↦ by
    simpa [hc] using hxy
  by_cases h : DiscreteTopology L
  · rw [latticeDet_map_of_injective L _ hinj (finBasis ℤ L), latticeDet_eq_sqrt_det_gram]
    have hg : Matrix.gram ℝ (fun i ↦ (c • LinearMap.id : E →ₗ[ℝ] E) (finBasis ℤ L i)) =
        c ^ 2 • Matrix.gram ℝ (fun i ↦ (finBasis ℤ L i : E)) := by
      ext i j
      simp [Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hg, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity),
      show (c ^ 2) ^ finrank ℤ L = (|c| ^ finrank ℤ L) ^ 2 by rw [← sq_abs c]; ring,
      Real.sqrt_sq (by positivity)]
  · have h' : ¬ DiscreteTopology
        (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) := fun h' ↦
      h (discreteTopology_of_map L _ hinj)
    rw [latticeDet_of_not_discreteTopology h, latticeDet_of_not_discreteTopology h', mul_zero]

/-- **Linear images of full-rank lattices.** For a full-rank lattice `L` and a linear map `A`
with `det A ≠ 0`, `latticeDet (A L) = |det A| * latticeDet L`. -/
theorem latticeDet_map_linearMap (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : E →ₗ[ℝ] E) (hA : LinearMap.det A ≠ 0) :
    latticeDet (L.map (A.restrictScalars ℤ)) = |LinearMap.det A| * latticeDet L := by
  have hinj : Function.Injective A :=
    LinearMap.ker_eq_bot.1 (by_contra fun h ↦ hA (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  set b := finBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  rw [latticeDet_map_of_injective L A hinj b, latticeDet_eq_sqrt_det_gram]
  have hM : ∀ j, A (b j) = ∑ i, (LinearMap.toMatrix bR bR A) i j • (b i : E) := by
    intro j
    conv_lhs => rw [← bR.sum_repr (A (b j))]
    simp [LinearMap.toMatrix_apply, bR]
  rw [gram_eq_transpose_mul_mul _ _ _ hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix,
    show LinearMap.det A * (Matrix.gram ℝ fun i ↦ (b i : E)).det * LinearMap.det A =
      LinearMap.det A ^ 2 * (Matrix.gram ℝ fun i ↦ (b i : E)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Linear images of full-rank lattices.** For a full-rank lattice `L` and a linear
equivalence `A`, `latticeDet (A L) = |det A| * latticeDet L`. -/
theorem latticeDet_map_linearEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : E ≃ₗ[ℝ] E) :
    latticeDet (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) =
      |LinearMap.det (A : E →ₗ[ℝ] E)| * latticeDet L :=
  latticeDet_map_linearMap L _ A.isUnit_det'.ne_zero

/-- **Determinant and covolume.** For a full-rank lattice `L`, `latticeDet L` is the covolume
of `L` for the volume of the inner product space `E`. -/
theorem latticeDet_eq_covolume [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : latticeDet L = ZLattice.covolume L := by
  set b := finBasis ℤ L
  have hr : finrank ℝ E = finrank ℤ L := (ZLattice.rank ℝ L).symm
  let o : OrthonormalBasis (Fin (finrank ℤ L)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hr)
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [MeasureTheory.measure_congr
      (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis MeasureTheory.volume),
      OrthonormalBasis.coe_toBasis, o.volume_parallelepiped]
  have h := ZLattice.covolume_eq_det_mul_measureReal L MeasureTheory.volume b o.toBasis
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_one, mul_one] at h
  rw [latticeDet_eq_sqrt_det_gram, det_gram_eq_det_sq o, Real.sqrt_sq_eq_abs]
  exact Eq.trans rfl h.symm

end MathlibExt.GeometryOfNumbers
