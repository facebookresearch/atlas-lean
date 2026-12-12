/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-!
# Determinants of sublattices form a discrete set

Let `L` be a lattice (a discrete `ℤ`-submodule) of a finite-dimensional real inner product space
`E`. The determinants of the sublattices of `L` take only finitely many values below any bound.
This is the fact behind the remark of Regev and Stephens-Davidowitz (Section 2.3) that for every
rank `k` some sublattice of rank `k` has minimal determinant among the sublattices of that rank.

The proof is the Plücker (Cauchy–Binet) argument. Fix a `ℤ`-basis `e₁, …, eₙ` of `L` and an
orthonormal basis of `E`. For `v₁, …, v_k ∈ L`, the Gram determinant `det (⟪vᵢ, vⱼ⟫)` is the value
at `v₁ ∧ ⋯ ∧ v_k` of the bilinear form that the inner product induces on the exterior power
`⋀ᵏ E`, which is the sum of the squares of the coordinates in the exterior power of the
orthonormal basis. The vector `v₁ ∧ ⋯ ∧ v_k` is an integer combination of the wedges
`e_{i₁} ∧ ⋯ ∧ e_{i_k}`, which are linearly independent over `ℝ`. So the Gram determinant is a
positive definite quadratic form evaluated at an integer vector, and only finitely many integer
vectors give a value at most `D²`.

## Main results

* `finite_latticeDet_le`: the determinants at most `D` of the sublattices of `L` form a finite set;
* `exists_latticeDet_min`: for `k ≤ rank L`, some sublattice of rank `k` has the least determinant
  among the sublattices of `L` of rank `k`;
* `exists_norm_ge`: the nonzero vectors of a discrete `ℤ`-submodule have norms bounded below by a
  positive constant;
* `one_le_norm_of_isStable`: every nonzero vector of a stable lattice has norm at least `1`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024, Section 2.3.
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real exteriorPower
open scoped RealInnerProductSpace

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-- **Discrete submodules have a positive first minimum.** For a discrete `ℤ`-submodule `L` of a
normed group, there is `r > 0` with `r ≤ ‖y‖` for every nonzero `y ∈ L`. -/
theorem exists_norm_ge (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ r > 0, ∀ y ∈ L, y ≠ 0 → r ≤ ‖y‖ := by
  have h0 : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h0 0 (Set.mem_singleton 0)
  refine ⟨ε, hε, fun y hy hy0 ↦ ?_⟩
  by_contra hlt
  have hmem : (⟨y, hy⟩ : L) ∈ Metric.ball (0 : L) ε := by
    rw [mem_ball_zero_iff]
    exact not_le.mp hlt
  have h := hball hmem
  rw [Set.mem_singleton_iff] at h
  exact hy0 (congrArg Subtype.val h)

end Norm

section LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The real inner product of `E`, as a bilinear form. -/
private noncomputable def innerForm : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y : E ↦ ⟪x, y⟫) (fun x y z ↦ inner_add_left x y z)
    (fun c x y ↦ real_inner_smul_left x y c) (fun x y z ↦ inner_add_right x y z)
    (fun c x y ↦ real_inner_smul_right x y c)

/-- The Gram determinant of `v` is the value at `v₁ ∧ ⋯ ∧ v_k` of the bilinear form that the
inner product induces on the `k`-th exterior power. -/
private theorem det_gram_eq_innerForm {k : ℕ} (v : Fin k → E) :
    (Matrix.gram ℝ v).det = (innerForm E).exteriorPower k (ιMulti ℝ k v) (ιMulti ℝ k v) := by
  rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
  congr 1
  ext i j
  simp only [Matrix.gram_apply, Matrix.of_apply, innerForm, LinearMap.mk₂_apply]
  exact real_inner_comm _ _

/-- Pairing with a vector of the exterior power of an orthonormal basis is the corresponding
coordinate function. -/
private theorem innerForm_exteriorPower_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ob : OrthonormalBasis ι ℝ E) (k : ℕ) (S : Set.powersetCard ι k) :
    (innerForm E).exteriorPower k (ob.toBasis.exteriorPower k S) =
      (ob.toBasis.exteriorPower k).coord S := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, Basis.coord_apply,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext i j
  simp [innerForm, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

/-- In the exterior power of an orthonormal basis, the induced form is the sum of the squares of
the coordinates. -/
private theorem innerForm_self_eq_sum_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ob : OrthonormalBasis ι ℝ E) (k : ℕ) (w : ⋀[ℝ]^k E) :
    (innerForm E).exteriorPower k w w = ∑ S, ((ob.toBasis.exteriorPower k).repr w S) ^ 2 := by
  set bE := ob.toBasis.exteriorPower k
  calc (innerForm E).exteriorPower k w w
      = (innerForm E).exteriorPower k (∑ S, bE.repr w S • bE S) w := by rw [bE.sum_repr]
    _ = ∑ S, bE.repr w S * bE.repr w S := by
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, innerForm_exteriorPower_basis ob k S,
          Basis.coord_apply, smul_eq_mul]
    _ = _ := by simp [sq]

/-- **Cauchy–Binet for Gram determinants.** The Gram determinant of `v₁, …, v_k` is the sum of
the squares of the coordinates of `v₁ ∧ ⋯ ∧ v_k` in the exterior power of an orthonormal
basis. -/
private theorem det_gram_eq_sum_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ob : OrthonormalBasis ι ℝ E) {k : ℕ} (v : Fin k → E) :
    (Matrix.gram ℝ v).det = ∑ S, ((ob.toBasis.exteriorPower k).repr (ιMulti ℝ k v) S) ^ 2 := by
  rw [det_gram_eq_innerForm, innerForm_self_eq_sum_sq ob]

/-- The alternating map `(v₁, …, v_k) ↦ v₁ ∧ ⋯ ∧ v_k` from `L` to the real exterior power. -/
private noncomputable def wedgeAlt (L : Submodule ℤ E) (k : ℕ) :
    L [⋀^Fin k]→ₗ[ℤ] ⋀[ℝ]^k E :=
  { ((ιMulti ℝ k : E [⋀^Fin k]→ₗ[ℝ] ⋀[ℝ]^k E).toMultilinearMap.restrictScalars ℤ).compLinearMap
      (fun _ ↦ L.subtype) with
    map_eq_zero_of_eq' := fun v _ _ h hij ↦
      (ιMulti ℝ k : E [⋀^Fin k]→ₗ[ℝ] ⋀[ℝ]^k E).map_eq_zero_of_eq (fun l ↦ (v l : E))
        (congrArg Subtype.val h) hij }

/-- The `ℤ`-linear map from the integral exterior power of `L` to the real exterior power
of `E`. -/
private noncomputable def wedgeLin (L : Submodule ℤ E) (k : ℕ) : ⋀[ℤ]^k L →ₗ[ℤ] ⋀[ℝ]^k E :=
  exteriorPower.alternatingMapLinearEquiv (wedgeAlt L k)

private theorem wedgeLin_ιMulti (L : Submodule ℤ E) (k : ℕ) (v : Fin k → L) :
    wedgeLin L k (ιMulti ℤ k v) = ιMulti ℝ k (fun i ↦ (v i : E)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (wedgeAlt L k) v

/-- The wedge of vectors of `L` is an integer combination of the wedges of a basis of `L`. -/
private theorem mem_span_wedge (L : Submodule ℤ E) {ι : Type*} [LinearOrder ι]
    (e : Basis ι ℤ L) (k : ℕ) (v : Fin k → L) :
    ιMulti ℝ k (fun i ↦ (v i : E)) ∈
      Submodule.span ℤ (Set.range (ιMulti_family ℝ k fun i ↦ (e i : E))) := by
  have hφ : ∀ s, wedgeLin L k (e.exteriorPower k s) = ιMulti_family ℝ k (fun i ↦ (e i : E)) s :=
    fun s ↦ by
      rw [exteriorPower.basis_apply]
      exact wedgeLin_ιMulti L k _
  have hr : ⇑(wedgeLin L k) '' Set.range (e.exteriorPower k) =
      Set.range (ιMulti_family ℝ k fun i ↦ (e i : E)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hφ)
  rw [← hr, ← Submodule.map_span, ← wedgeLin_ιMulti L k v]
  exact Submodule.mem_map_of_mem ((e.exteriorPower k).mem_span _)

/-- The Gram determinant of a basis of a `ℤ`-module does not depend on the basis. -/
private theorem det_gram_basis_eq (L : Submodule ℤ E) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (b : Basis ι ℤ L) (b' : Basis ι' ℤ L) :
    (Matrix.gram ℝ (fun i ↦ (b' i : E))).det = (Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
  set σ : ι' ≃ ι := b'.indexEquiv b
  set c := b'.reindex σ with hc_def
  have hc : (Matrix.gram ℝ (fun i ↦ (b' i : E))).det = (Matrix.gram ℝ (fun i ↦ (c i : E))).det := by
    have : (fun i ↦ (c i : E)) = (fun i ↦ (b' i : E)) ∘ σ.symm := by
      funext i
      simp [hc_def]
    rw [this, ← Matrix.submatrix_gram, Matrix.det_submatrix_equiv_self]
  rw [hc]
  set P := b.toMatrix c with hP_def
  have hcomb : ∀ j, (c j : E) = ∑ i, (P i j : ℝ) • (b i : E) := by
    intro j
    have h := congrArg L.subtype (b.sum_repr (c j))
    simp only [map_sum, map_zsmul, Submodule.subtype_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP_def, Basis.toMatrix_apply, Int.cast_smul_eq_zsmul]
  have hgram : Matrix.gram ℝ (fun i ↦ (c i : E)) =
      Matrix.transpose (P.map fun x ↦ (x : ℝ)) * Matrix.gram ℝ (fun i ↦ (b i : E)) *
        P.map fun x ↦ (x : ℝ) := by
    ext i j
    simp only [Matrix.gram_apply, hcomb, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  have hunit : (P.det : ℝ) ^ 2 = 1 := by
    have := b.invertibleToMatrix c
    have h2 := Int.isUnit_sq (Matrix.isUnit_det_of_invertible P)
    exact_mod_cast h2
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Int.cast_det]
  linear_combination (Matrix.gram ℝ (fun i ↦ (b i : E))).det * hunit

end LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of a lattice computed from any of its bases. -/
private theorem latticeDet_eq_of_basis' (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    latticeDet L = √(Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
  rw [latticeDet_eq_sqrt_det_gram, det_gram_basis_eq L b (finBasis ℤ L)]

/-- The rank-one lattice `ℤ y` has determinant `‖y‖`. -/
private theorem latticeDet_span_unit {y : E} (hy : y ≠ 0)
    [DiscreteTopology (Submodule.span ℤ (Set.range fun _ : Unit ↦ y))] :
    latticeDet (Submodule.span ℤ (Set.range fun _ : Unit ↦ y)) = ‖y‖ := by
  have hli : LinearIndependent ℤ (fun _ : Unit ↦ y) :=
    LinearIndependent.restrict_scalars' ℤ ((linearIndependent_unique_iff (R := ℝ)).mpr hy)
  rw [latticeDet_eq_of_basis' _ (Basis.span hli)]
  simp [Basis.span_apply, Matrix.det_unique, Matrix.gram_apply]

/-- A `ℤ`-basis of a discrete `ℤ`-submodule is linearly independent over `ℝ`. -/
private theorem linearIndependent_real_of_basis (L : Submodule ℤ E) [DiscreteTopology L]
    {ι : Type*} [Finite ι] (b : Basis ι ℤ L) :
    LinearIndependent ℝ (fun i ↦ (b i : E)) := by
  have := Fintype.ofFinite ι
  have hspan : Submodule.span ℤ (Set.range fun i ↦ (b i : E)) = L := by
    have h := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  have hd : DiscreteTopology (Submodule.span ℤ (Set.range fun i ↦ (b i : E))) := by
    rw [hspan]
    infer_instance
  rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete hd,
    Set.finrank, hspan, finrank_eq_card_basis b]

/-- For each `k`, the Gram determinants at most `D²` of `k`-tuples of vectors of a discrete
`ℤ`-submodule `L` form a finite set. -/
private theorem finite_det_gram_le (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ) (D : ℝ) :
    {x : ℝ | ∃ v : Fin k → L, (Matrix.gram ℝ (fun i ↦ (v i : E))).det = x ∧ x ≤ D ^ 2}.Finite := by
  classical
  set n := finrank ℤ L
  let e := finBasis ℤ L
  let u := ιMulti_family ℝ k fun i ↦ (e i : E)
  have hu : LinearIndependent ℝ u :=
    ιMulti_family_linearIndependent_field k (linearIndependent_real_of_basis L e)
  let ob := stdOrthonormalBasis ℝ E
  let bE := ob.toBasis.exteriorPower k
  let P : (Set.powersetCard (Fin n) k → ℝ) →ₗ[ℝ] (Set.powersetCard (Fin (finrank ℝ E)) k → ℝ) :=
    bE.equivFun.toLinearMap ∘ₗ Fintype.linearCombination ℝ u
  have hP : LinearMap.ker P = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact bE.equivFun.injective.comp
      (linearIndependent_iff_injective_fintypeLinearCombination.mp hu)
  obtain ⟨K, -, hK⟩ := P.exists_antilipschitzWith hP
  set M : ℤ := ⌈(K : ℝ) * |D|⌉
  let F : (Set.powersetCard (Fin n) k → ℤ) → ℝ := fun c ↦ ∑ S, (P (fun s ↦ (c s : ℝ)) S) ^ 2
  refine ((Set.finite_Icc (fun _ ↦ -M) (fun _ ↦ M)).image F).subset ?_
  rintro x ⟨v, rfl, hx⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (mem_span_wedge L e k v)
  have hw : Fintype.linearCombination ℝ u (fun s ↦ (c s : ℝ)) = ιMulti ℝ k (fun i ↦ (v i : E)) := by
    rw [Fintype.linearCombination_apply, ← hc]
    exact Finset.sum_congr rfl fun s _ ↦ Int.cast_smul_eq_zsmul ℝ (c s) (u s)
  have hdet : (Matrix.gram ℝ (fun i ↦ (v i : E))).det = F c := by
    rw [det_gram_eq_sum_sq ob, ← hw]
    rfl
  refine ⟨c, ?_, hdet.symm⟩
  have hF : F c ≤ D ^ 2 := hdet ▸ hx
  set a : Set.powersetCard (Fin n) k → ℝ := fun s ↦ (c s : ℝ) with ha_def
  have hPa : ‖P a‖ ≤ √(F c) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun S ↦ ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun S ↦ (P a S) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ S))
  have hsq : √(F c) ≤ |D| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hF
  have ha : ‖a‖ ≤ K * |D| := (ZeroHomClass.bound_of_antilipschitz P hK a).trans
    (mul_le_mul_of_nonneg_left (hPa.trans hsq) K.coe_nonneg)
  have hcs : ∀ s, |c s| ≤ M := fun s ↦ by
    have h1 : ‖a s‖ ≤ ‖a‖ := norm_le_pi_norm a s
    rw [ha_def, Real.norm_eq_abs] at h1
    have h2 : |(c s : ℝ)| ≤ M := (h1.trans ha).trans (Int.le_ceil _)
    exact_mod_cast h2
  exact ⟨Pi.le_def.mpr fun s ↦ (abs_le.mp (hcs s)).1, Pi.le_def.mpr fun s ↦ (abs_le.mp (hcs s)).2⟩

/-- **Determinants of sublattices form a discrete set.** For a discrete `ℤ`-submodule `L` of a
finite-dimensional real inner product space and a real `D`, the set of determinants
`latticeDet L'` of the `ℤ`-submodules `L' ≤ L` with `latticeDet L' ≤ D` is finite (all ranks
together). -/
theorem finite_latticeDet_le (L : Submodule ℤ E) [DiscreteTopology L] (D : ℝ) :
    ((fun L' : Submodule ℤ E ↦ latticeDet L') '' {L' | L' ≤ L ∧ latticeDet L' ≤ D}).Finite := by
  refine ((Set.finite_Iic (finrank ℤ L)).biUnion fun k _ ↦
    (finite_det_gram_le L k D).image Real.sqrt).subset ?_
  rintro _ ⟨L', ⟨hle, hD⟩, rfl⟩
  have := discreteTopology_of_le hle
  refine Set.mem_biUnion (x := finrank ℤ L') (Submodule.finrank_mono hle) ?_
  beta_reduce
  rw [latticeDet_eq_sqrt_det_gram] at hD ⊢
  exact ⟨_, ⟨fun i ↦ ⟨(finBasis ℤ L' i : E), hle (finBasis ℤ L' i).2⟩, rfl,
    (Real.sqrt_le_iff.mp hD).2⟩, rfl⟩

/-- **Densest sublattices exist.** For a discrete `ℤ`-submodule `L` and `k ≤ finrank ℤ L`, some
`ℤ`-submodule `L' ≤ L` of rank `k` has the least determinant among the `ℤ`-submodules of `L` of
rank `k`. -/
theorem exists_latticeDet_min (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ)
    (hk : k ≤ finrank ℤ L) :
    ∃ L' ≤ L, finrank ℤ L' = k ∧
      ∀ L'' ≤ L, finrank ℤ L'' = k → latticeDet L' ≤ latticeDet L'' := by
  set e := finBasis ℤ L
  let v : Fin k → E := fun i ↦ (e (Fin.castLE hk i) : E)
  have hv : LinearIndependent ℤ v :=
    (e.linearIndependent.map' L.subtype (Submodule.ker_subtype L)).comp _ (Fin.castLE_injective hk)
  set L₀ := Submodule.span ℤ (Set.range v)
  have hL₀ : L₀ ≤ L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (e _).2)
  have hrk₀ : finrank ℤ L₀ = k := by rw [finrank_span_eq_card hv, Fintype.card_fin]
  set T := (fun L' : Submodule ℤ E ↦ latticeDet L') ''
    {L' | (L' ≤ L ∧ finrank ℤ L' = k) ∧ latticeDet L' ≤ latticeDet L₀}
  have hT : T.Finite :=
    (finite_latticeDet_le L (latticeDet L₀)).subset (Set.image_mono fun L' h ↦ ⟨h.1.1, h.2⟩)
  have hne : T.Nonempty := ⟨_, L₀, ⟨⟨hL₀, hrk₀⟩, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨L₁, ⟨⟨hL₁, hrk₁⟩, hle₁⟩, rfl⟩, hmin⟩ := Set.exists_min_image T id hT hne
  refine ⟨L₁, hL₁, hrk₁, fun L'' hL'' hrk'' ↦ ?_⟩
  by_cases h : latticeDet L'' ≤ latticeDet L₀
  · exact hmin _ ⟨L'', ⟨⟨hL'', hrk''⟩, h⟩, rfl⟩
  · exact hle₁.trans (not_le.mp h).le

/-- **Stable lattices have first minimum at least `1`.** If `L` is stable, then every nonzero
`y ∈ L` has `1 ≤ ‖y‖`: the rank-one sublattice `ℤ y` has determinant `‖y‖`. -/
theorem one_le_norm_of_isStable {L : Submodule ℤ E} (hL : IsStable L) {y : E} (hyL : y ∈ L)
    (hy : y ≠ 0) : 1 ≤ ‖y‖ := by
  have hd : DiscreteTopology L := by
    by_contra h
    have h0 : latticeDet L = 0 := by simp [latticeDet, h]
    exact zero_ne_one (h0.symm.trans hL.1)
  have hle : Submodule.span ℤ (Set.range fun _ : Unit ↦ y) ≤ L :=
    Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; exact hyL)
  have := discreteTopology_of_le hle
  have h := hL.2 _ hle
  rwa [latticeDet_span_unit hy] at h

end MathlibExt.GeometryOfNumbers

