/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.LatticeDet
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Sublattices, quotient lattices and the uncrossing inequality

Let `L` be a lattice (a discrete `ℤ`-submodule) of a finite-dimensional real inner product space
and `L'` a primitive sublattice of `L`. The quotient lattice `quotLattice L L'` is the orthogonal
projection of `L` onto the orthogonal complement of the real span of `L'`. This file proves the
facts about sublattices and quotient lattices that the reverse Minkowski theorem uses.

## Main results

* `discreteTopology_quotLattice`, `finrank_quotLattice`, `latticeDet_eq_mul_latticeDet_quotLattice`:
  the quotient lattice is a lattice of rank `rank L - rank L'`, and
  `det L = det L' * det (L / L')`;
* `quotLattice_le_orthogonal`, `isZLattice_comap_quotLattice`, `isZLattice_comap_span`: the
  quotient lattice lives in the orthogonal complement `W ᗮ` of `W = span ℝ L'`; seen inside `W ᗮ`
  it has full rank when `L` has full rank in `E`, and `L'` has full rank inside `W`;
* `latticeDet_sup_of_orthogonal`: the determinant of an orthogonal direct sum is the product of
  the determinants;
* `latticeDet_le_of_le_of_finrank_eq`: a sublattice of full rank has determinant at least that
  of the lattice; `saturation L L'` is a primitive sublattice of the same rank as `L'` and of
  determinant at most `latticeDet L'`;
* `liftLattice`: every sublattice `M` of `L / L'` is the quotient `liftLattice L L' M / L'` of a
  sublattice between `L'` and `L`, with `det (liftLattice L L' M) = det L' * det M`;
* `finrank_inf_add_finrank_sup`, `latticeDet_inf_mul_latticeDet_sup_le`: the uncrossing lemma
  (Lemma 2.4 of the paper);
* `sqrt_det_transpose_mul_eq_latticeDet`: the basis-matrix formula `√(det (Bᵀ B))` for the
  determinant of a lattice in `ℝⁿ` agrees with `latticeDet`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024, Sections 2.1 and 2.4.
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Gram determinants under projections -/

/-- A variant of `det_gram_sum_elim` in which the span of `a` is given as a hypothesis. -/
theorem det_gram_sum_elim_of_span_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : ι → E) (c : κ → E) (K : Submodule ℝ E)
    (hK : span ℝ (Set.range a) = K) :
    (Matrix.gram ℝ (Sum.elim a c)).det =
      (Matrix.gram ℝ a).det * (Matrix.gram ℝ (fun j ↦ Kᗮ.starProjection (c j))).det := by
  subst hK
  exact det_gram_sum_elim a c

/-- Projecting a family onto a subspace moves the remaining vector closer to the span of the
projected family: the distance from `π x` to the span of `π ∘ a` is at most the distance from
`x` to the span of `a`, where `π` is an orthogonal projection. -/
theorem norm_starProjection_orthogonal_span_le (K : Submodule ℝ E) {ι : Type*} [Finite ι]
    (a : ι → E) (x : E) :
    ‖(span ℝ (Set.range fun i ↦ K.starProjection (a i)))ᗮ.starProjection (K.starProjection x)‖ ≤
      ‖(span ℝ (Set.range a))ᗮ.starProjection x‖ := by
  have := Fintype.ofFinite ι
  have hw : K.starProjection ((span ℝ (Set.range a)).starProjection x) ∈
      span ℝ (Set.range fun i ↦ K.starProjection (a i)) := by
    obtain ⟨α, hα⟩ := (mem_span_range_iff_exists_fun ℝ).1
      (starProjection_apply_mem (span ℝ (Set.range a)) x)
    rw [← hα, map_sum]
    exact sum_mem fun i _ ↦ by
      rw [map_smul]
      exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  rw [starProjection_orthogonal_val, starProjection_orthogonal_val]
  calc ‖K.starProjection x -
        (span ℝ (Set.range fun i ↦ K.starProjection (a i))).starProjection (K.starProjection x)‖
      ≤ ‖K.starProjection x - K.starProjection ((span ℝ (Set.range a)).starProjection x)‖ := by
        rw [starProjection_minimal]
        refine ciInf_le ⟨0, ?_⟩
          (⟨_, hw⟩ : span ℝ (Set.range fun i ↦ K.starProjection (a i)))
        rintro _ ⟨z, rfl⟩
        exact norm_nonneg _
    _ = ‖K.starProjection (x - (span ℝ (Set.range a)).starProjection x)‖ := by rw [map_sub]
    _ ≤ ‖x - (span ℝ (Set.range a)).starProjection x‖ := K.norm_starProjection_apply_le _

private theorem det_gram_starProjection_le_fin (K : Submodule ℝ E) :
    ∀ (n : ℕ) (v : Fin n → E),
      (Matrix.gram ℝ (fun i ↦ K.starProjection (v i))).det ≤ (Matrix.gram ℝ v).det
  | 0, v => by simp
  | n + 1, v => by
    let a : Fin n → E := fun i ↦ v (Fin.castAdd 1 i)
    let c : Fin 1 → E := fun j ↦ v (Fin.natAdd n j)
    have hv : v ∘ finSumFinEquiv = Sum.elim a c := by
      ext (i | j) <;> simp [a, c]
    have hPv : (fun i ↦ K.starProjection (v i)) ∘ finSumFinEquiv =
        Sum.elim (fun i ↦ K.starProjection (a i)) (fun j ↦ K.starProjection (c j)) := by
      ext (i | j) <;> simp [a, c]
    rw [← det_gram_comp_equiv v finSumFinEquiv,
      ← det_gram_comp_equiv (fun i ↦ K.starProjection (v i)) finSumFinEquiv, hv, hPv,
      det_gram_sum_elim, det_gram_sum_elim]
    have ih := det_gram_starProjection_le_fin K n a
    have h0 : 0 ≤ (Matrix.gram ℝ fun i ↦ K.starProjection (a i)).det :=
      Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
    have h1 : (Matrix.gram ℝ fun j ↦
          (span ℝ (Set.range fun i ↦ K.starProjection (a i)))ᗮ.starProjection
            (K.starProjection (c j))).det ≤
        (Matrix.gram ℝ fun j ↦ (span ℝ (Set.range a))ᗮ.starProjection (c j)).det := by
      simp only [Matrix.det_fin_one, Matrix.gram_apply, real_inner_self_eq_norm_sq]
      gcongr
      exact norm_starProjection_orthogonal_span_le K a (c 0)
    have h2 : 0 ≤ (Matrix.gram ℝ fun j ↦
        (span ℝ (Set.range fun i ↦ K.starProjection (a i)))ᗮ.starProjection
          (K.starProjection (c j))).det :=
      Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
    exact mul_le_mul ih h1 h2 (h0.trans ih)

/-- **Projections decrease Gram determinants.** For an orthogonal projection `π` onto a
subspace, `det (Gram (π ∘ v)) ≤ det (Gram v)`. -/
theorem det_gram_starProjection_le (K : Submodule ℝ E) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) :
    (Matrix.gram ℝ (fun i ↦ K.starProjection (v i))).det ≤ (Matrix.gram ℝ v).det := by
  let e := Fintype.equivFin ι
  rw [← det_gram_comp_equiv v e.symm,
    ← det_gram_comp_equiv (fun i ↦ K.starProjection (v i)) e.symm]
  exact det_gram_starProjection_le_fin K _ (v ∘ e.symm)

/-! ### Primitive sublattices and quotient lattices -/

omit [FiniteDimensional ℝ E] in
/-- A `ℤ`-submodule of a lattice that is primitive in it stays primitive in any intermediate
`ℤ`-submodule. -/
theorem IsPrimitive.mono {L N L' : Submodule ℤ E} (hp : IsPrimitive L L') (hL'N : L' ≤ N)
    (hNL : N ≤ L) : IsPrimitive N L' :=
  ⟨hL'N, fun x hx ↦ hp.2 x (hNL hx)⟩

/-- Membership in the quotient lattice. -/
theorem mem_quotLattice {L L' : Submodule ℤ E} {y : E} :
    y ∈ quotLattice L L' ↔ ∃ x ∈ L, (span ℝ (L' : Set E))ᗮ.starProjection x = y :=
  Iff.rfl

/-- For a primitive sublattice `L'` of `L`, a vector of `L` is killed by the projection onto the
orthogonal complement of the span of `L'` exactly when it lies in `L'`. -/
theorem starProjection_eq_zero_iff_of_isPrimitive {L L' : Submodule ℤ E} (hp : IsPrimitive L L')
    {x : E} (hx : x ∈ L) : (span ℝ (L' : Set E))ᗮ.starProjection x = 0 ↔ x ∈ L' := by
  rw [starProjection_apply_eq_zero_iff, orthogonal_orthogonal]
  exact ⟨hp.2 x hx, fun h ↦ subset_span h⟩

/-- The quotient lattice `quotLattice L L'` lies in the orthogonal complement of the real span
of `L'`. -/
theorem quotLattice_le_orthogonal (L L' : Submodule ℤ E) :
    quotLattice L L' ≤ (span ℝ (L' : Set E))ᗮ.restrictScalars ℤ := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := mem_quotLattice.1 hy
  exact starProjection_apply_mem _ x

/-- The quotient lattice of a sum is the sum of the quotient lattices. -/
theorem quotLattice_sup (L₁ L₂ L' : Submodule ℤ E) :
    quotLattice (L₁ ⊔ L₂) L' = quotLattice L₁ L' ⊔ quotLattice L₂ L' :=
  Submodule.map_sup _ _ _

/-- **Rank of the quotient lattice** (additive form): for a primitive sublattice `L'` of a
lattice `L`, `rank (L / L') + rank L' = rank L`. -/
theorem finrank_quotLattice_add_finrank {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : finrank ℤ (quotLattice L L') + finrank ℤ L' = finrank ℤ L := by
  let g : L →ₗ[ℤ] E :=
    ((span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ).comp L.subtype
  have hrange : LinearMap.range g = quotLattice L L' := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hker : LinearMap.ker g = L'.comap L.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, g, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
    exact starProjection_eq_zero_iff_of_isPrimitive hp x.2
  have h := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq, hrange, hker,
    (Submodule.comapSubtypeEquivOfLe hp.1).finrank_eq] at h
  exact h

/-- An adapted family for a primitive sublattice: a basis `a` of `L'` and vectors `c` of `L`
such that `a, c` is a basis of `L` and the projections of `c` form a basis of `L / L'`. -/
private theorem exists_adapted {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') :
    ∃ (k : ℕ) (a : Fin (finrank ℤ L') → E) (c : Fin k → E),
      span ℤ (Set.range a) = L' ∧ LinearIndependent ℝ a ∧
      span ℤ (Set.range (Sum.elim a c)) = L ∧ LinearIndependent ℝ (Sum.elim a c) ∧
      quotLattice L L' =
        span ℤ (Set.range fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) ∧
      LinearIndependent ℝ (fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) ∧
      (Matrix.gram ℝ (Sum.elim a c)).det = (Matrix.gram ℝ a).det *
        (Matrix.gram ℝ fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)).det := by
  have := discreteTopology_of_le hp.1
  have : Module.Finite ℤ (quotLattice L L') := Module.Finite.map L _
  have : Module.Free ℤ (quotLattice L L') := by
    have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
    have : HasUniqueDiv E := .of_module_rat _
    infer_instance
  let d := finBasis ℤ (quotLattice L L')
  choose c hcL hcP using fun j ↦ (mem_quotLattice.1 (d j).2)
  let b' := finBasis ℤ L'
  let a : Fin (finrank ℤ L') → E := fun i ↦ (b' i : E)
  have ha : span ℤ (Set.range a) = L' := span_range_basis_coe L' b'
  have haR : span ℝ (Set.range a) = span ℝ (L' : Set E) := by
    rw [← span_span_of_tower ℤ, ha]
  have hspan : span ℤ (Set.range (Sum.elim a c)) = L := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i | j, rfl⟩
      · exact hp.1 (b' i).2
      · exact hcL j
    · intro x hx
      obtain ⟨y, hyx⟩ : ∃ y : quotLattice L L',
          (y : E) = (span ℝ (L' : Set E))ᗮ.starProjection x :=
        ⟨⟨_, mem_quotLattice.2 ⟨x, hx, rfl⟩⟩, rfl⟩
      have hy : (span ℝ (L' : Set E))ᗮ.starProjection x = ∑ j, (d.repr y j) • (d j : E) := by
        rw [← hyx]
        conv_lhs => rw [← d.sum_repr y]
        rw [Submodule.coe_sum]
        rfl
      have hzspan : ∑ j, d.repr y j • c j ∈ span ℤ (Set.range (Sum.elim a c)) :=
        sum_mem fun j _ ↦ zsmul_mem
          (subset_span ⟨Sum.inr j, rfl⟩ : c j ∈ span ℤ (Set.range (Sum.elim a c))) _
      have hzL : ∑ j, d.repr y j • c j ∈ L := sum_mem fun j _ ↦ zsmul_mem (hcL j) _
      have hPz : (span ℝ (L' : Set E))ᗮ.starProjection (∑ j, d.repr y j • c j) =
          (span ℝ (L' : Set E))ᗮ.starProjection x := by
        rw [map_sum, hy]
        simp [map_zsmul, hcP]
      have hxz : x - ∑ j, d.repr y j • c j ∈ L' :=
        (starProjection_eq_zero_iff_of_isPrimitive hp (sub_mem hx hzL)).1
          (by rw [map_sub, hPz, sub_self])
      have : x - ∑ j, d.repr y j • c j ∈ span ℤ (Set.range (Sum.elim a c)) :=
        span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) (ha.ge hxz)
      simpa using add_mem this hzspan
  have hcard : Fintype.card (Fin (finrank ℤ L') ⊕ Fin (finrank ℤ (quotLattice L L'))) =
      finrank ℤ L := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm,
      finrank_quotLattice_add_finrank hp]
  have hli : LinearIndependent ℝ (Sum.elim a c) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspan,
      ← finrank_eq_finrank_span, hcard]
  have hdet := det_gram_sum_elim_of_span_eq a c _ haR
  have hPc : (fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) = fun j ↦ (d j : E) :=
    funext hcP
  have hd : LinearIndependent ℝ (fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    intro h0
    have hpos := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
    rw [hdet, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨_, a, c, ha, linearIndependent_real_of_basis L' b', hspan, hli, ?_, hd, hdet⟩
  rw [hPc]
  exact (span_range_basis_coe _ d).symm

/-- **The quotient lattice is a lattice.** For a primitive sublattice `L'` of a lattice `L`,
`quotLattice L L'` is discrete. -/
theorem discreteTopology_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : DiscreteTopology (quotLattice L L') := by
  obtain ⟨k, a, c, -, -, -, -, hq, hd, -⟩ := exists_adapted hp
  rw [hq]
  exact discreteTopology_span_of_linearIndependent hd

/-- **Rank of the quotient lattice.** For a primitive sublattice `L'` of a lattice `L`,
`rank (L / L') = rank L - rank L'`. -/
theorem finrank_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : finrank ℤ (quotLattice L L') = finrank ℤ L - finrank ℤ L' := by
  have := finrank_quotLattice_add_finrank hp
  omega

/-- **Determinant of the quotient lattice.** For a primitive sublattice `L'` of a lattice `L`,
`det L = det L' * det (L / L')`. -/
theorem latticeDet_eq_mul_latticeDet_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : latticeDet L = latticeDet L' * latticeDet (quotLattice L L') := by
  obtain ⟨k, a, c, ha, haL, hspan, hli, hq, hd, hdet⟩ := exists_adapted hp
  have h1 : latticeDet L = √(Matrix.gram ℝ (Sum.elim a c)).det := by
    rw [← latticeDet_span hli, hspan]
  have h2 : latticeDet L' = √(Matrix.gram ℝ a).det := by
    rw [← latticeDet_span haL, ha]
  rw [h1, h2, hq, latticeDet_span hd, hdet,
    Real.sqrt_mul (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]

omit [FiniteDimensional ℝ E] in
/-- A lattice seen inside a subspace (the comap along the inclusion) is discrete. -/
theorem discreteTopology_comap_subtype (W : Submodule ℝ E) (M : Submodule ℤ E)
    [DiscreteTopology M] : DiscreteTopology (M.comap (W.subtype.restrictScalars ℤ)) :=
  ZLattice.comap_discreteTopology ℝ M (e := W.subtype) continuous_subtype_val
    Subtype.val_injective

omit [FiniteDimensional ℝ E] in
/-- A `ℤ`-submodule contained in a subspace `W` has the same rank when it is seen inside `W`. -/
theorem finrank_comap_subtype (W : Submodule ℝ E) (M : Submodule ℤ E)
    (hM : M ≤ W.restrictScalars ℤ) :
    finrank ℤ (M.comap (W.subtype.restrictScalars ℤ)) = finrank ℤ M :=
  (Submodule.comapSubtypeEquivOfLe (p := M) (q := W.restrictScalars ℤ) hM).finrank_eq

/-- A lattice whose rank is the dimension of the ambient space has full rank. -/
theorem isZLattice_of_finrank_eq (M : Submodule ℤ E) [DiscreteTopology M]
    (h : finrank ℤ M = finrank ℝ E) : IsZLattice ℝ M :=
  ⟨Submodule.eq_top_of_finrank_eq ((finrank_eq_finrank_span M).symm.trans h)⟩

/-- **The sublattice has full rank in its span.** A lattice `L'`, seen inside its real span
`W`, is a full-rank lattice of `W`. -/
theorem isZLattice_comap_span (L' : Submodule ℤ E) [DiscreteTopology L']
    [DiscreteTopology (L'.comap ((span ℝ (L' : Set E)).subtype.restrictScalars ℤ))] :
    IsZLattice ℝ (L'.comap ((span ℝ (L' : Set E)).subtype.restrictScalars ℤ)) := by
  apply isZLattice_of_finrank_eq
  rw [finrank_comap_subtype (span ℝ (L' : Set E)) L'
    fun x (hx : x ∈ L') ↦ (subset_span hx : x ∈ span ℝ (L' : Set E)), finrank_eq_finrank_span]

/-- **The quotient lattice has full rank in the orthogonal complement.** If `L` has full rank
in `E` and `L'` is a primitive sublattice with real span `W`, then `L / L'`, seen inside `W ᗮ`,
is a full-rank lattice of `W ᗮ`. -/
theorem isZLattice_comap_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hp : IsPrimitive L L')
    [DiscreteTopology
      ((quotLattice L L').comap ((span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ))] :
    IsZLattice ℝ
      ((quotLattice L L').comap ((span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ)) := by
  have := discreteTopology_of_le hp.1
  apply isZLattice_of_finrank_eq
  rw [finrank_comap_subtype _ _ (quotLattice_le_orthogonal L L')]
  have h1 := finrank_quotLattice_add_finrank hp
  have h2 := ZLattice.rank ℝ L
  have h3 := finrank_eq_finrank_span L'
  have h4 := Submodule.finrank_add_finrank_orthogonal (span ℝ (L' : Set E))
  omega

/-! ### Orthogonal direct sums -/

omit [FiniteDimensional ℝ E] in
/-- The concatenation of two linearly independent families that are orthogonal to each other is
linearly independent. -/
theorem linearIndependent_sum_elim_of_orthogonal {ι κ : Type*} [Finite ι] [Finite κ]
    {a : ι → E} {c : κ → E} (ha : LinearIndependent ℝ a) (hc : LinearIndependent ℝ c)
    (h : ∀ i j, ⟪a i, c j⟫ = 0) : LinearIndependent ℝ (Sum.elim a c) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [det_gram_sum_elim_of_orthogonal a c h]
  exact (mul_pos (Matrix.posDef_gram_of_linearIndependent ha).det_pos
    (Matrix.posDef_gram_of_linearIndependent hc).det_pos).ne'

/-- **Orthogonal direct sums are lattices.** If `L₁` and `L₂` are lattices and every vector of
`L₁` is orthogonal to every vector of `L₂`, then `L₁ ⊔ L₂` is a lattice, of determinant
`det L₁ * det L₂`. -/
theorem discreteTopology_sup_and_latticeDet_sup {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [DiscreteTopology L₂] (h : ∀ x ∈ L₁, ∀ y ∈ L₂, ⟪x, y⟫ = 0) :
    DiscreteTopology ↥(L₁ ⊔ L₂) ∧ latticeDet (L₁ ⊔ L₂) = latticeDet L₁ * latticeDet L₂ := by
  let a := fun i ↦ (finBasis ℤ L₁ i : E)
  let c := fun j ↦ (finBasis ℤ L₂ j : E)
  have hli : LinearIndependent ℝ (Sum.elim a c) :=
    linearIndependent_sum_elim_of_orthogonal (linearIndependent_real_of_basis L₁ _)
      (linearIndependent_real_of_basis L₂ _) fun i j ↦ h _ (finBasis ℤ L₁ i).2 _ (finBasis ℤ L₂ j).2
  have hspan : span ℤ (Set.range (Sum.elim a c)) = L₁ ⊔ L₂ := by
    rw [Set.Sum.elim_range, span_union, span_range_basis_coe, span_range_basis_coe]
  refine ⟨hspan ▸ discreteTopology_span_of_linearIndependent hli, ?_⟩
  rw [← hspan, latticeDet_span hli, latticeDet_eq_of_basis L₁ (finBasis ℤ L₁),
    latticeDet_eq_of_basis L₂ (finBasis ℤ L₂),
    det_gram_sum_elim_of_orthogonal a c fun i j ↦ h _ (finBasis ℤ L₁ i).2 _ (finBasis ℤ L₂ j).2,
    Real.sqrt_mul (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]

/-- **Orthogonal direct sums are lattices.** If `L₁ ≤ W` and `L₂ ≤ W ᗮ` are lattices, then
`L₁ ⊔ L₂` is a lattice. -/
theorem discreteTopology_sup_of_orthogonal (W : Submodule ℝ E) {L₁ L₂ : Submodule ℤ E}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (h₁ : L₁ ≤ W.restrictScalars ℤ)
    (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) : DiscreteTopology ↥(L₁ ⊔ L₂) :=
  (discreteTopology_sup_and_latticeDet_sup fun _ hx _ hy ↦
    Submodule.inner_right_of_mem_orthogonal (h₁ hx) (h₂ hy)).1

/-- **Determinant of an orthogonal direct sum.** If `L₁ ≤ W` and `L₂ ≤ W ᗮ` are lattices, then
`det (L₁ ⊔ L₂) = det L₁ * det L₂`. -/
theorem latticeDet_sup_of_orthogonal (W : Submodule ℝ E) {L₁ L₂ : Submodule ℤ E}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (h₁ : L₁ ≤ W.restrictScalars ℤ)
    (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) :
    latticeDet (L₁ ⊔ L₂) = latticeDet L₁ * latticeDet L₂ :=
  (discreteTopology_sup_and_latticeDet_sup fun _ hx _ hy ↦
    Submodule.inner_right_of_mem_orthogonal (h₁ hx) (h₂ hy)).2

/-! ### Sublattices of finite index and saturation -/

/-- **Sublattices of finite index.** If `L'` is a sublattice of a lattice `L` of the same rank,
then `latticeDet L ≤ latticeDet L'`. -/
theorem latticeDet_le_of_le_of_finrank_eq {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hle : L' ≤ L) (hr : finrank ℤ L' = finrank ℤ L) : latticeDet L ≤ latticeDet L' := by
  have := discreteTopology_of_le hle
  let b := finBasis ℤ L
  let b' : Basis (Fin (finrank ℤ L)) ℤ L' := (finBasis ℤ L').reindex (finCongr hr)
  let M : Matrix (Fin (finrank ℤ L)) (Fin (finrank ℤ L)) ℤ :=
    Matrix.of fun i j ↦ b.repr ⟨b' j, hle (b' j).2⟩ i
  have hM : ∀ j, (b' j : E) = ∑ i, M i j • (b i : E) := by
    intro j
    conv_lhs => rw [show (b' j : E) = ((⟨b' j, hle (b' j).2⟩ : L) : E) from rfl,
      ← b.sum_repr ⟨b' j, hle (b' j).2⟩]
    rw [Submodule.coe_sum]
    rfl
  rw [latticeDet_eq_of_basis L b, latticeDet_eq_of_basis L' b',
    det_gram_eq_of_int_matrix _ _ M hM]
  apply Real.sqrt_le_sqrt
  have hpos := det_gram_pos_of_basis L' b'
  rw [det_gram_eq_of_int_matrix _ _ M hM] at hpos
  have hG := (det_gram_pos_of_basis L b).le
  have hM0 : M.det ≠ 0 := by
    rintro h
    simp [h] at hpos
  have h1 : (1 : ℤ) ≤ M.det ^ 2 := by
    have := Int.one_le_abs hM0
    nlinarith [sq_abs M.det, abs_nonneg M.det]
  have h2 : (1 : ℝ) ≤ ((M.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  nlinarith

/-- **Saturation.** The saturation of a sublattice `L'` in `L` is `L ∩ span ℝ L'`, the set of
vectors of `L` in the real span of `L'`. -/
noncomputable def saturation (L L' : Submodule ℤ E) : Submodule ℤ E :=
  L ⊓ (span ℝ (L' : Set E)).restrictScalars ℤ

omit [FiniteDimensional ℝ E] in
/-- The saturation is contained in the lattice. -/
theorem saturation_le (L L' : Submodule ℤ E) : saturation L L' ≤ L := inf_le_left

omit [FiniteDimensional ℝ E] in
/-- A sublattice is contained in its saturation. -/
theorem le_saturation {L L' : Submodule ℤ E} (hle : L' ≤ L) : L' ≤ saturation L L' :=
  le_inf hle fun x (hx : x ∈ L') ↦ (subset_span hx : x ∈ span ℝ (L' : Set E))

omit [FiniteDimensional ℝ E] in
/-- The saturation of `L'` has the same real span as `L'`. -/
theorem span_saturation {L L' : Submodule ℤ E} (hle : L' ≤ L) :
    span ℝ (saturation L L' : Set E) = span ℝ (L' : Set E) := by
  apply le_antisymm
  · rw [span_le]
    exact fun x hx ↦ (Submodule.mem_inf.1 hx).2
  · exact span_mono (le_saturation hle)

omit [FiniteDimensional ℝ E] in
/-- **The saturation is primitive.** -/
theorem isPrimitive_saturation {L L' : Submodule ℤ E} (hle : L' ≤ L) :
    IsPrimitive L (saturation L L') := by
  refine ⟨saturation_le L L', fun x hx hxs ↦ Submodule.mem_inf.2 ⟨hx, ?_⟩⟩
  rw [span_saturation hle] at hxs
  exact hxs

/-- **Rank of the saturation.** The saturation of `L'` has the same rank as `L'`. -/
theorem finrank_saturation {L L' : Submodule ℤ E} [DiscreteTopology L] (hle : L' ≤ L) :
    finrank ℤ (saturation L L') = finrank ℤ L' := by
  have := discreteTopology_of_le (saturation_le L L')
  have := discreteTopology_of_le hle
  rw [finrank_eq_finrank_span, finrank_eq_finrank_span L', span_saturation hle]

/-- **Determinant of the saturation.** The saturation of `L'` has determinant at most
`latticeDet L'`. -/
theorem latticeDet_saturation_le {L L' : Submodule ℤ E} [DiscreteTopology L] (hle : L' ≤ L) :
    latticeDet (saturation L L') ≤ latticeDet L' := by
  have := discreteTopology_of_le (saturation_le L L')
  exact latticeDet_le_of_le_of_finrank_eq (le_saturation hle) (finrank_saturation hle).symm

/-! ### Lifting sublattices of the quotient -/

/-- **Lift of a sublattice of the quotient.** For `M ≤ quotLattice L L'`,
`liftLattice L L' M` is the set of vectors of `L` whose projection onto the orthogonal
complement of the span of `L'` lies in `M`. -/
noncomputable def liftLattice (L L' M : Submodule ℤ E) : Submodule ℤ E :=
  L ⊓ M.comap ((span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ)

/-- The lift is contained in the lattice. -/
theorem liftLattice_le (L L' M : Submodule ℤ E) : liftLattice L L' M ≤ L := inf_le_left

/-- The lift contains the sublattice. -/
theorem le_liftLattice {L L' : Submodule ℤ E} (M : Submodule ℤ E) (hle : L' ≤ L) :
    L' ≤ liftLattice L L' M := by
  intro x hx
  refine Submodule.mem_inf.2 ⟨hle hx, ?_⟩
  change (span ℝ (L' : Set E))ᗮ.starProjection x ∈ M
  rw [(starProjection_apply_eq_zero_iff _).2
    (Submodule.le_orthogonal_orthogonal _ (subset_span hx))]
  exact zero_mem M

/-- The sublattice is primitive in the lift. -/
theorem isPrimitive_liftLattice {L L' : Submodule ℤ E} (M : Submodule ℤ E)
    (hp : IsPrimitive L L') : IsPrimitive (liftLattice L L' M) L' :=
  hp.mono (le_liftLattice M hp.1) (liftLattice_le L L' M)

/-- **The lift lifts.** For `M ≤ quotLattice L L'`, the quotient of `liftLattice L L' M` by `L'`
is `M`. -/
theorem quotLattice_liftLattice {L L' M : Submodule ℤ E} (hM : M ≤ quotLattice L L') :
    quotLattice (liftLattice L L' M) L' = M := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_quotLattice.1 hy
    exact (Submodule.mem_inf.1 hx).2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_quotLattice.1 (hM hy)
    exact mem_quotLattice.2 ⟨x, Submodule.mem_inf.2 ⟨hx, hy⟩, rfl⟩

/-- **Uniqueness of the lift.** Every `ℤ`-submodule `N` with `L' ≤ N ≤ L` whose quotient by a
primitive `L'` is `M` equals `liftLattice L L' M`. -/
theorem eq_liftLattice {L L' M N : Submodule ℤ E} (hp : IsPrimitive L L') (hL'N : L' ≤ N)
    (hNL : N ≤ L) (hN : quotLattice N L' = M) : N = liftLattice L L' M := by
  apply le_antisymm
  · intro x hx
    exact Submodule.mem_inf.2 ⟨hNL hx, hN ▸ mem_quotLattice.2 ⟨x, hx, rfl⟩⟩
  · intro x hx
    obtain ⟨hxL, hxM⟩ := Submodule.mem_inf.1 hx
    have hxM' : (span ℝ (L' : Set E))ᗮ.starProjection x ∈ quotLattice N L' := by
      rw [hN]
      exact hxM
    obtain ⟨n, hn, hnx⟩ := mem_quotLattice.1 hxM'
    have : x - n ∈ L' :=
      (starProjection_eq_zero_iff_of_isPrimitive hp (sub_mem hxL (hNL hn))).1
        (by rw [map_sub, hnx, sub_self])
    simpa using add_mem (hL'N this) hn

/-- **Primitivity of the lift.** If `M` is a primitive sublattice of `L / L'`, then
`liftLattice L L' M` is a primitive sublattice of `L`. -/
theorem isPrimitive_liftLattice_left {L L' M : Submodule ℤ E}
    (hM : IsPrimitive (quotLattice L L') M) : IsPrimitive L (liftLattice L L' M) := by
  refine ⟨liftLattice_le L L' M, fun x hx hxs ↦ Submodule.mem_inf.2 ⟨hx, ?_⟩⟩
  change (span ℝ (L' : Set E))ᗮ.starProjection x ∈ M
  have h1 : (span ℝ (L' : Set E))ᗮ.starProjection x ∈
      (span ℝ (liftLattice L L' M : Set E)).map
        (span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap :=
    mem_map_of_mem hxs
  rw [Submodule.map_span] at h1
  have h2 : (span ℝ (L' : Set E))ᗮ.starProjection x ∈ span ℝ (M : Set E) := by
    refine span_mono ?_ h1
    rintro _ ⟨y, hy, rfl⟩
    exact (Submodule.mem_inf.1 hy).2
  exact hM.2 _ (mem_quotLattice.2 ⟨x, hx, rfl⟩) h2

/-- **Determinant of the lift.** For a primitive sublattice `L'` of a lattice `L` and
`M ≤ quotLattice L L'`, `det (liftLattice L L' M) = det L' * det M`. -/
theorem latticeDet_liftLattice {L L' M : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') (hM : M ≤ quotLattice L L') :
    latticeDet (liftLattice L L' M) = latticeDet L' * latticeDet M := by
  have := discreteTopology_of_le (liftLattice_le L L' M)
  rw [latticeDet_eq_mul_latticeDet_quotLattice (isPrimitive_liftLattice M hp),
    quotLattice_liftLattice hM]

/-- **Rank of the lift.** For a primitive sublattice `L'` of a lattice `L` and
`M ≤ quotLattice L L'`, `rank (liftLattice L L' M) = rank L' + rank M`. -/
theorem finrank_liftLattice {L L' M : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') (hM : M ≤ quotLattice L L') :
    finrank ℤ (liftLattice L L' M) = finrank ℤ L' + finrank ℤ M := by
  have := discreteTopology_of_le (liftLattice_le L L' M)
  have := finrank_quotLattice_add_finrank (isPrimitive_liftLattice M hp)
  rw [quotLattice_liftLattice hM] at this
  omega

/-- **Lifting sublattices of the quotient.** For a primitive sublattice `L'` of a lattice `L`,
every `M ≤ quotLattice L L'` is the quotient by `L'` of some `N` with `L' ≤ N ≤ L`, in which
`L'` is primitive, with `det N = det L' * det M`; `N` is primitive in `L` when `M` is primitive
in `L / L'`. -/
theorem exists_eq_quotLattice {L L' M : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') (hM : M ≤ quotLattice L L') :
    ∃ N : Submodule ℤ E, L' ≤ N ∧ N ≤ L ∧ IsPrimitive N L' ∧ quotLattice N L' = M ∧
      latticeDet N = latticeDet L' * latticeDet M ∧
      (IsPrimitive (quotLattice L L') M → IsPrimitive L N) :=
  ⟨liftLattice L L' M, le_liftLattice M hp.1, liftLattice_le L L' M, isPrimitive_liftLattice M hp,
    quotLattice_liftLattice hM, latticeDet_liftLattice hp hM, isPrimitive_liftLattice_left⟩

/-! ### Uncrossing -/

/-- **Uncrossing, ranks.** For sublattices `L₁` and `L₂` of a lattice `L`,
`rank (L₁ ⊓ L₂) + rank (L₁ ⊔ L₂) = rank L₁ + rank L₂`. -/
theorem finrank_inf_add_finrank_sup {L L₁ L₂ : Submodule ℤ E} [DiscreteTopology L]
    (h₁ : L₁ ≤ L) (h₂ : L₂ ≤ L) :
    finrank ℤ ↥(L₁ ⊓ L₂) + finrank ℤ ↥(L₁ ⊔ L₂) = finrank ℤ L₁ + finrank ℤ L₂ := by
  have := discreteTopology_of_le h₁
  have := discreteTopology_of_le h₂
  have := discreteTopology_of_le (sup_le h₁ h₂)
  have := discreteTopology_of_le (inf_le_left.trans h₁ : L₁ ⊓ L₂ ≤ L)
  have h := Submodule.rank_sup_add_rank_inf_eq L₁ L₂
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    ← Module.finrank_eq_rank] at h
  norm_cast at h
  omega

/-- The determinant of the sum of two lattices meeting only in `0` is at most the product of
their determinants. -/
theorem latticeDet_sup_le_of_inf_eq_bot {M₁ M₂ : Submodule ℤ E} [DiscreteTopology ↥(M₁ ⊔ M₂)]
    (h : M₁ ⊓ M₂ = ⊥) : latticeDet (M₁ ⊔ M₂) ≤ latticeDet M₁ * latticeDet M₂ := by
  have := discreteTopology_of_le (le_sup_left : M₁ ≤ M₁ ⊔ M₂)
  have := discreteTopology_of_le (le_sup_right : M₂ ≤ M₁ ⊔ M₂)
  let a := fun i ↦ (finBasis ℤ M₁ i : E)
  let c := fun j ↦ (finBasis ℤ M₂ j : E)
  have hspan : span ℤ (Set.range (Sum.elim a c)) = M₁ ⊔ M₂ := by
    rw [Set.Sum.elim_range, span_union, span_range_basis_coe, span_range_basis_coe]
  have hrank : finrank ℤ ↥(M₁ ⊔ M₂) = finrank ℤ M₁ + finrank ℤ M₂ := by
    have := finrank_inf_add_finrank_sup (L := M₁ ⊔ M₂) le_sup_left le_sup_right
    rw [h, finrank_bot] at this
    omega
  have hli : LinearIndependent ℝ (Sum.elim a c) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspan,
      ← finrank_eq_finrank_span, hrank]
    simp
  rw [← hspan, latticeDet_span hli, latticeDet_eq_of_basis M₁ (finBasis ℤ M₁),
    latticeDet_eq_of_basis M₂ (finBasis ℤ M₂),
    ← Real.sqrt_mul (det_gram_pos_of_basis M₁ _).le]
  apply Real.sqrt_le_sqrt
  rw [det_gram_sum_elim]
  exact mul_le_mul_of_nonneg_left (det_gram_starProjection_le _ _)
    (det_gram_pos_of_basis M₁ _).le

/-- **Uncrossing** (Lemma 2.4 of the paper). For primitive sublattices `L₁` and `L₂` of a
lattice `L`, `det (L₁ ⊓ L₂) * det (L₁ ⊔ L₂) ≤ det L₁ * det L₂`. -/
theorem latticeDet_inf_mul_latticeDet_sup_le {L L₁ L₂ : Submodule ℤ E} [DiscreteTopology L]
    (h₁ : IsPrimitive L L₁) (h₂ : IsPrimitive L L₂) :
    latticeDet (L₁ ⊓ L₂) * latticeDet (L₁ ⊔ L₂) ≤ latticeDet L₁ * latticeDet L₂ := by
  have hI : IsPrimitive L (L₁ ⊓ L₂) :=
    ⟨inf_le_left.trans h₁.1, fun x hx hxs ↦ Submodule.mem_inf.2
      ⟨h₁.2 x hx (span_mono (SetLike.coe_subset_coe.2 inf_le_left) hxs),
        h₂.2 x hx (span_mono (SetLike.coe_subset_coe.2 inf_le_right) hxs)⟩⟩
  have := discreteTopology_of_le h₁.1
  have := discreteTopology_of_le h₂.1
  have := discreteTopology_of_le (sup_le h₁.1 h₂.1)
  have hS := latticeDet_eq_mul_latticeDet_quotLattice
    (hI.mono (inf_le_left.trans le_sup_left) (sup_le h₁.1 h₂.1))
  have hL₁ := latticeDet_eq_mul_latticeDet_quotLattice (hI.mono inf_le_left h₁.1)
  have hL₂ := latticeDet_eq_mul_latticeDet_quotLattice (hI.mono inf_le_right h₂.1)
  have hdisc : DiscreteTopology ↥(quotLattice (L₁ ⊔ L₂) (L₁ ⊓ L₂)) :=
    discreteTopology_quotLattice (hI.mono (inf_le_left.trans le_sup_left) (sup_le h₁.1 h₂.1))
  rw [quotLattice_sup] at hS hdisc
  have hbot : quotLattice L₁ (L₁ ⊓ L₂) ⊓ quotLattice L₂ (L₁ ⊓ L₂) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := Submodule.mem_inf.1 hy
    obtain ⟨x₁, hx₁, rfl⟩ := mem_quotLattice.1 hy₁
    obtain ⟨x₂, hx₂, hx₂y⟩ := mem_quotLattice.1 hy₂
    have h12 : x₁ - x₂ ∈ L₁ ⊓ L₂ :=
      (starProjection_eq_zero_iff_of_isPrimitive hI (sub_mem (h₁.1 hx₁) (h₂.1 hx₂))).1
        (by rw [map_sub, hx₂y, sub_self])
    have hx₁₂ : x₁ ∈ L₂ := by
      simpa using add_mem (Submodule.mem_inf.1 h12).2 hx₂
    exact (starProjection_eq_zero_iff_of_isPrimitive hI (h₁.1 hx₁)).2
      (Submodule.mem_inf.2 ⟨hx₁, hx₁₂⟩)
  have hle := latticeDet_sup_le_of_inf_eq_bot hbot
  have hI0 := latticeDet_nonneg (L₁ ⊓ L₂)
  rw [hS, hL₁, hL₂]
  calc latticeDet (L₁ ⊓ L₂) *
        (latticeDet (L₁ ⊓ L₂) *
          latticeDet (quotLattice L₁ (L₁ ⊓ L₂) ⊔ quotLattice L₂ (L₁ ⊓ L₂)))
      ≤ latticeDet (L₁ ⊓ L₂) * (latticeDet (L₁ ⊓ L₂) *
          (latticeDet (quotLattice L₁ (L₁ ⊓ L₂)) * latticeDet (quotLattice L₂ (L₁ ⊓ L₂)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hI0) hI0
    _ = _ := by ring

/-! ### The basis-matrix formula for the determinant -/

/-- **Basis-matrix formula.** For a discrete `ℤ`-submodule `L` of `ℝⁿ` with basis matrix `B`
(the `n × rank L` matrix whose columns are the vectors of the basis `Module.finBasis ℤ L`),
`√(det (Bᵀ B)) = latticeDet L`. -/
theorem sqrt_det_transpose_mul_eq_latticeDet {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    let B : Matrix (Fin n) (Fin (finrank ℤ L)) ℝ := (Matrix.of fun i ↦ (finBasis ℤ L) i).transpose
    √(B.transpose * B).det = latticeDet L := by
  intro B
  rw [latticeDet_eq_sqrt_det_gram]
  congr 2
  ext i j
  simp [B, Matrix.mul_apply, Matrix.gram_apply, PiLp.inner_apply, mul_comm]

end MathlibExt.GeometryOfNumbers
