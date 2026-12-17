/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundary
public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# Incoming-boundary stabilization for nonnegative resolution rows

If the bicomplex has no terms in negative resolution degrees, an adjacent
tail map at a negative cut is an isomorphism. Its layer is zero, so the
spectral sequence has no negative first-column terms on any page.
At `(p,q)` its incoming differential is consequently zero for `r>p`.

The genuine recursive initial-page boundary subobjects then stabilize
at offset `p.toNat`, and their supremum is that finite-stage subobject.
The first-page boundary inclusion is preserved by this identification.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.SpectralSequence

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

include hz

/-- Below resolution degree zero, the graded retraction is also an
inverse on the earlier tail because every omitted cell is zero. -/
theorem negativeTailRetraction_map (p n : ℤ) (hp : p < 0) :
    K.dualResolutionTailDegreeRetraction p (p + 1) n ≫
      (K.dualResolutionTailMap p (p + 1) (by omega)).f n =
        𝟙 ((K.dualResolutionTail p).X n) := by
  apply K.dualResolutionTailDegree_hom_ext p n
  intro i j hij
  rw [Category.assoc, dualResolutionTailDegreeProjection_naturality,
    Category.id_comp]
  by_cases hj : p + 1 ≤ j
  · obtain ⟨m, rfl⟩ := Int.le.dest hj
    obtain rfl : i = n - ((p + 1) + (m : ℤ)) := by omega
    exact K.dualResolutionTailDegreeRetraction_projection p (p + 1) n m
  · have h0 := (hz i j (by omega)).unop
    rw [h0.eq_of_tgt (K.dualResolutionTailDegreeProjection (p + 1) i j n hij) 0,
      h0.eq_of_tgt (K.dualResolutionTailDegreeProjection p i j n hij) 0, comp_zero]

theorem negativeTailMap_f_epi (p n : ℤ) (hp : p < 0) :
    Epi ((K.dualResolutionTailMap p (p + 1) (by omega)).f n) :=
  epi_of_epi_fac (negativeTailRetraction_map K hz p n hp)

theorem negativeTailMap_epi (p : ℤ) (hp : p < 0) :
    Epi (K.dualResolutionTailMap p (p + 1) (by omega)) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => negativeTailMap_f_epi K hz p n hp)

theorem negativeLayer_isZero (p : ℤ) (hp : p < 0) : IsZero (layer K p) := by
  letI := negativeTailMap_epi K hz p hp
  exact isZero_cokernel_of_epi _

theorem negativeLayerHomology_isZero (p n : ℤ) (hp : p < 0) :
    IsZero ((layer K p).homology n) :=
  (HomologicalComplex.homologyFunctor D (.up ℤ) n).map_isZero
    (negativeLayer_isZero K hz p hp)

local notation "S" => K.dualResolutionTailSpectralSequence

/-- The original sequence has zero negative first-column terms
on every page, starting from its original adjacent-layer comparison. -/
theorem negativePage_isZero (p q : ℤ) (hp : p < 0) (r : ℤ) (hr : 1 ≤ r) :
    IsZero ((S.page r hr).X (p, q)) := by
  have h1 : IsZero ((S.page 1 le_rfl).X (p, q)) :=
    IsZero.of_iso (negativeLayerHomology_isZero K hz p (p + q) hp)
      (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q)
  have hk : ∀ k : ℕ, IsZero ((S.page (1 + (k : ℤ)) (by omega)).X (p, q)) := by
    intro k
    induction k with
    | zero => simpa only [Nat.cast_zero, add_zero] using h1
    | succ k ih =>
      have hsc : ((S.page (1 + (k : ℤ)) (by omega)).sc (p, q)).Exact :=
        ShortComplex.exact_of_isZero_X₂ _ ih
      have hh : IsZero ((S.page (1 + (k : ℤ)) (by omega)).homology (p, q)) :=
        (ShortComplex.exact_iff_isZero_homology _).1 hsc
      exact IsZero.of_iso hh
        (S.iso (1 + (k : ℤ)) (1 + ((k + 1 : ℕ) : ℤ)) (p, q)
          (by omega) (by omega)).symm
  obtain ⟨k, rfl⟩ := Int.le.dest hr
  exact hk k

/-- The incoming differential of the page vanishes once its
source first-column index is negative. -/
theorem incomingPage_zero (p q r : ℤ) (hr : 1 ≤ r) (hpr : p < r) :
    ((S.page r hr).sc (p, q)).f = 0 := by
  have hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel
      (p - r, q + r - 1) (p, q) := by
    change (p - r, q + r - 1) + (r, 1 - r) = (p, q)
    ext <;> dsimp <;> omega
  have hprev := (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' hrel
  change (S.page r hr).d ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev (p, q))
    (p, q) = 0
  rw [hprev]
  exact (negativePage_isZero K hz (p - r) (q + r - 1) (by omega) r hr).eq_of_src _ _

section InfiniteBoundary

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]

/-- The original recursive boundary subobjects are equal beyond the
finite offset forced by the nonnegative resolution degree. -/
theorem initialBoundary_eventually_eq (p q : ℤ) (k : ℕ) (hk : p.toNat ≤ k) :
    initialPageBoundarySubobject S (p, q) k =
      initialPageBoundarySubobject S (p, q) p.toNat := by
  have hstep (j : ℕ) (hj : p.toNat ≤ j) :
      initialPageBoundarySubobject S (p, q) j =
        initialPageBoundarySubobject S (p, q) (j + 1) :=
    initialPageBoundarySubobject_succ_eq_of_incoming_zero S (p, q) j
      (incomingPage_zero K hz p q (1 + (j : ℤ)) (by omega) (by omega))
  have hconst : ∀ t : ℕ,
      initialPageBoundarySubobject S (p, q) (p.toNat + t) =
        initialPageBoundarySubobject S (p, q) p.toNat := by
    intro t
    induction t with
    | zero => simp only [add_zero]
    | succ t ih =>
      have he : p.toNat + (t + 1) = (p.toNat + t) + 1 := by omega
      rw [he, ← hstep (p.toNat + t) (by omega)]
      exact ih
  have he : p.toNat + (k - p.toNat) = k := by omega
  simpa only [he] using hconst (k - p.toNat)

/-- The genuine infinity-boundary object is the original finite-stage
boundary subobject; no compatible outgoing-cycle family is assumed. -/
theorem initialBoundariesInfinity_eq_finite (p q : ℤ) :
    initialPageBoundariesInfinity S (p, q) =
      initialPageBoundarySubobject S (p, q) p.toNat := by
  change (⨆ k : ℕ, initialPageBoundarySubobject S (p, q) k) = _
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : k ≤ p.toNat
    · exact initialPageBoundarySubobject_monotone S (p, q) hk
    · exact le_of_eq (initialBoundary_eventually_eq K hz p q k (by omega))
  · exact le_iSup (fun k : ℕ => initialPageBoundarySubobject S (p, q) k) p.toNat

end InfiniteBoundary

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
