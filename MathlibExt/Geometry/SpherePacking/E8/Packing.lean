/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Gareth Ma

Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted from
`SpherePacking/E8/Packing.lean` of `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes made: ported to Lean 4.36 and Mathlib
v4.36.0; the packing is a `MathlibExt.Geometry.SpherePacking.PeriodicPacking` and its density
is the upper density of `MathlibExt.Geometry.EuclideanPacking`; moved the declarations into the
`MathlibExt.Geometry.SpherePacking` namespace; stated the density as
`upperDensity_E8Packing`.
-/
module

public import MathlibExt.Geometry.SpherePacking.E8.Basic

/-!
# The `E₈` lattice packing

`E8Lattice` is the `E₈` lattice as a full-rank discrete `ℤ`-lattice in `EuclideanSpace ℝ (Fin 8)`.
Its nonzero vectors have norm at least `√2`, so it is the set of centers of a packing of balls of
radius `√2 / 2` (`E8Packing`), whose density is `π⁴ / 384` (`upperDensity_E8Packing`).

## References

* M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015.
* `thefundamentaltheor3m/Sphere-Packing-Lean`, `SpherePacking/E8/Packing.lean`.
-/

namespace MathlibExt.Geometry.SpherePacking

open Module InnerProductSpace RCLike

lemma E8_norm_lower_bound (v : Fin 8 → ℝ) (hv : v ∈ E8Submodule ℝ) :
    v = 0 ∨ √2 ≤ ‖WithLp.toLp 2 v‖ := by
  rw [or_iff_not_imp_left, ← ne_eq]
  intro hv'
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℤ, Even n ∧ n = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      show (inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 v) : ℝ) = v ⬝ᵥ star v from
        EuclideanSpace.inner_toLp_toLp v v, star_trivial]
    exact exists_even_eq_dotProduct_self_of_mem_E8Submodule _ hv
  have hn_ne : n ≠ 0 := fun hn ↦ hv' (by simpa [hn] using hn'.symm)
  have hn2 : 2 ≤ n := by
    have : 0 ≤ n := by exact_mod_cast (by simp [hn'] : (0 : ℝ) ≤ (n : ℝ))
    obtain ⟨k, rfl⟩ := hn; omega
  exact le_of_sq_le_sq
    (by simpa [hn', Real.sq_sqrt zero_le_two] using (show (2 : ℝ) ≤ n from mod_cast hn2)) (by simp)

/-- **The $E_8$ lattice in $\mathbb{R}^8$.** The $E_8$ lattice `E8Submodule ℝ` of the vectors
$v \in \mathbb{R}^8$ whose coordinates are all integers or all in $\mathbb{Z} + \tfrac12$ and whose
coordinate sum is even, as a $\mathbb{Z}$-submodule of the Euclidean space $\mathbb{R}^8$
(`EuclideanSpace ℝ (Fin 8)`). -/
public noncomputable def E8Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 8)) :=
  (E8Submodule ℝ).map (WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm.toLinearMap

/-- The $E_8$ lattice is discrete in the Euclidean space $\mathbb{R}^8$. -/
public instance instDiscreteE8Lattice : DiscreteTopology E8Lattice := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨1, by norm_num, ?_⟩
  rintro ⟨_, ⟨v, hv, rfl⟩⟩ hx'
  suffices v = 0 by simpa using congrArg (WithLp.toLp 2) this
  refine (E8_norm_lower_bound v hv).resolve_right (not_le_of_gt (lt_trans ?_ Real.one_lt_sqrt_two))
  have hd : dist (WithLp.toLp 2 v) (0 : EuclideanSpace ℝ (Fin 8)) < 1 := by
    simpa [Subtype.dist_eq] using hx'
  simpa [dist_zero_right] using hd

/-- The $E_8$ lattice spans the Euclidean space $\mathbb{R}^8$ over $\mathbb{R}$. -/
public instance instIsZLatticeE8Lattice : IsZLattice ℝ E8Lattice where
  span_top := by
    have hE8 : Submodule.span ℝ (E8Submodule ℝ : Set (Fin 8 → ℝ)) = ⊤ :=
      eq_top_iff.2 (by simpa [span_E8Matrix_eq_top ℝ] using
        Submodule.span_mono (R := ℝ) (range_E8Matrix_row_subset ℝ))
    change Submodule.span ℝ
      ((WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm.toLinearMap '' (E8Submodule ℝ : Set _)) = ⊤
    rw [Submodule.span_image, hE8]; simp

noncomputable def E8_ℤBasis : Basis (Fin 8) ℤ E8Lattice := by
  refine Basis.mk
      (v := fun i ↦ ⟨(WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm ((E8Matrix ℝ).row i), ?_⟩) ?_ ?_
  · exact Submodule.mem_map_of_mem (E8Matrix_row_mem_E8 i)
  · exact LinearIndependent.of_comp (Submodule.subtype _) <|
      LinearIndependent.of_comp (M' := (Fin 8 → ℝ)) (WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ))
        ((linearIndependent_E8Matrix ℝ).restrict_scalars' ℤ)
  · rw [← Submodule.map_le_map_iff_of_injective (f := E8Lattice.subtype) (by simp),
      Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    refine (?_ : Submodule.span ℤ
        (Set.range fun i ↦ (WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm ((E8Matrix ℝ).row i)) =
        E8Lattice).ge
    rw [show Set.range (fun i ↦ (WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm ((E8Matrix ℝ).row i)) =
          ((WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm :
              (Fin 8 → ℝ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 8)) '' Set.range (E8Matrix ℝ).row by
        simpa [Function.comp_def] using
          Set.range_comp (WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm (E8Matrix ℝ).row,
      ← Submodule.map_span, span_E8Matrix ℝ]
    simp [E8Lattice]

open scoped Real

/-- **Minimal norm of the $E_8$ lattice.** Every nonzero vector $v$ of the $E_8$ lattice in the
Euclidean space $\mathbb{R}^8$ has $\lVert v \rVert \ge \sqrt 2$. -/
public theorem sqrt_two_le_norm_of_mem_E8Lattice :
    ∀ v ∈ E8Lattice, v ≠ 0 → √2 ≤ ‖v‖ := by
  rintro _ ⟨a, ha, rfl⟩ hv
  simp only [LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply] at hv ⊢
  exact (E8_norm_lower_bound a ha).resolve_left fun h ↦ hv (by simp [h])

/-- **The $E_8$ lattice packing.** The periodic packing in $\mathbb{R}^8$ whose set of centers and
lattice of periods are the $E_8$ lattice and whose separation is $\sqrt 2$, so that its balls have
radius $\sqrt 2 / 2$. -/
@[expose] public noncomputable def E8Packing : PeriodicPacking 8 :=
  latticePacking E8Lattice (r := √2) (by positivity) sqrt_two_le_norm_of_mem_E8Lattice

open MeasureTheory ZSpan in
/-- **Covolume of the $E_8$ lattice.** The $E_8$ lattice in the Euclidean space $\mathbb{R}^8$ has
covolume $1$ for Lebesgue measure. -/
public theorem covolume_E8Lattice : ZLattice.covolume E8Lattice = 1 := by
  have hpreim : (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm ⁻¹' fundamentalDomain
      (E8_ℤBasis.ofZLatticeBasis ℝ E8Lattice) = fundamentalDomain (E8Basis ℝ) := by
    rw [← LinearEquiv.image_eq_preimage_symm, ZSpan.map_fundamentalDomain]
    congr! 1; ext i : 1; simp [E8_ℤBasis, E8Basis_apply]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain E8Lattice volume
    (ZLattice.isAddFundamentalDomain E8_ℤBasis volume), measureReal_def,
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm.measure_preimage_equiv]
  rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
    show (WithLp.toLp 2 : (Fin 8 → ℝ) → EuclideanSpace ℝ (Fin 8)) ⁻¹'
      fundamentalDomain (E8_ℤBasis.ofZLatticeBasis ℝ E8Lattice) =
        fundamentalDomain (E8Basis ℝ) from hpreim,
    show volume (fundamentalDomain (E8Basis ℝ)) = 1 by
      simp [volume_fundamentalDomain (b := E8Basis ℝ), of_E8Basis_eq_E8Matrix,
        det_E8Matrix (R := ℝ)]]
  simp

open MeasureTheory in
private theorem upperDensity_E8Packing_aux :
    E8Packing.upperDensity = ENNReal.ofReal π ^ 4 / 384 := by
  rw [E8Packing, upperDensity_latticePacking _ _ _ (by norm_num), covolume_E8Lattice,
    ENNReal.ofReal_one, div_one,
    InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp), finrank_euclideanSpace,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow Real.pi_pos.le, ← ENNReal.ofReal_ofNat 384,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1
  have h2 : (√2 / 2 : ℝ) ^ 8 = 1 / 16 := by
    rw [div_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h2]
  norm_num [Nat.factorial]
  ring

/-- **Density of the $E_8$ lattice packing.** The periodic packing of $\mathbb{R}^8$ by the open
balls of radius $\sqrt 2 / 2$ centered at the vectors of the $E_8$ lattice (`E8Packing`) has upper
density $\pi^4 / 384$. -/
public theorem upperDensity_E8Packing :
    E8Packing.upperDensity = ENNReal.ofReal (π ^ 4 / 384) := by
  rw [upperDensity_E8Packing_aux, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_ofNat]

end MathlibExt.Geometry.SpherePacking
