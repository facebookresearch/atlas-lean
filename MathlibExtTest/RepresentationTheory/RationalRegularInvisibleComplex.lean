/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Functor
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupCoefficientExactness
public import MathlibExtTest.RepresentationTheory.RationalRegularAveraging

/-!
# **A nonzero coefficient object invisible to every group-cohomology degree**

For the original regular \(C_2\)-representation \(A=\mathbf Q[C_2]\), let
\(P=\tfrac12N_A\) and \(V=\ker P\). The nonzero complement \(1-P\) factors through
\(V\), so \(V\ne0\). Nevertheless \(H^n(C_2,V)=0\) for every \(n\).
The constant \(\mathbf Z\)-indexed coefficient complex with term \(V\) and zero
differential is therefore nonexact in every integer degree, while every degreewise
group-cohomology image is exact. The exact coefficient functor family does not reflect
isomorphisms or ordinary unbounded exactness in this explicit nontrivial representation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits groupCohomology

namespace RationalRegularAveraging

/-- **The original complementary morphism has zero composite with the projector.**
For \(Q=1-P\), the actual coefficient maps satisfy \(Q\gg P=0\).

Source: derived here. -/
theorem complement_comp_projector : complement ≫ projector = 0 := by
  ext a
  change projector.hom (a - projector.hom a) = 0
  rw [map_sub]
  simp only [projector_apply]
  rw [A.ρ.averageMap_id _ (A.ρ.averageMap_invariant a), sub_self]

/-- **The actual invisible coefficient representation.**
The object \(V=\ker P\) is the original categorical kernel in \(\mathrm{Rep}_{\mathbf Q}(C_2)\).

Source: derived here. -/
abbrev invisible : Rep ℚ G := kernel projector

/-- **The invisible coefficient object is nonzero.**
The actual nonzero complement \(Q\) factors through \(V\), so \(V\) is not a zero object.

Source: derived here. -/
theorem invisible_not_isZero : ¬ IsZero invisible := by
  intro hV
  have h := hV.eq_zero_of_tgt
    (kernel.lift projector complement complement_comp_projector)
  have hc := congrArg (fun f : A ⟶ invisible => f ≫ kernel.ι projector) h
  exact complement_ne_zero (by simpa only [kernel.lift_ι, zero_comp] using hc)

/-- **The original degree-zero kernel coefficient map is zero.**
Its composite with \(H^0(P)=1\) is zero, hence
\(H^0(\ker P\hookrightarrow A)=0\).

Source: derived here. -/
theorem invisible_inclusion_map_zero :
    map (MonoidHom.id G) (kernel.ι projector) 0 = 0 := by
  calc
    _ = map (MonoidHom.id G) (kernel.ι projector) 0 ≫
        map (MonoidHom.id G) projector 0 := by rw [projector_map_zero, Category.comp_id]
    _ = map (MonoidHom.id G) (kernel.ι projector ≫ projector) 0 :=
      (map_id_comp (kernel.ι projector) projector 0).symm
    _ = 0 := by
      rw [kernel.condition]
      exact (functor ℚ G 0).map_zero _ _

/-- **The original degree-zero cohomology of the invisible object vanishes.**
The kernel inclusion stays monic under \(H^0\), and its actual coefficient map is zero.

Source: derived here. -/
theorem invisible_H0_isZero : IsZero (groupCohomology invisible 0) := by
  letI : Mono (map (MonoidHom.id G) (kernel.ι projector) 0) := by infer_instance
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (map (MonoidHom.id G) (kernel.ι projector) 0)).1
  rw [invisible_inclusion_map_zero, comp_zero, comp_zero]

/-- **Every original group-cohomology degree of the nonzero kernel vanishes.**
For \(V=\ker P\), the actual objects satisfy \(H^n(C_2,V)=0\) for all \(n\ge0\).

Source: derived here. -/
theorem invisible_cohomology_isZero (n : ℕ) : IsZero (groupCohomology invisible n) := by
  cases n with
  | zero => exact invisible_H0_isZero
  | succ n => exact isZero_succ_of_invertible_card invisible n

/-- **The zero coefficient endomorphism is not an isomorphism.**
The actual object \(V\) is nonzero, so \(0:V\to V\) cannot be invertible.

Source: derived here. -/
theorem invisible_zero_not_isIso : ¬ IsIso (0 : invisible ⟶ invisible) := by
  intro h
  exact invisible_not_isZero
    ((isIsoZero_iff_source_target_isZero invisible invisible).1 h).1

/-- **Every group-cohomology coefficient functor makes that zero morphism invertible.**
For all \(n\), \(H^n(0):H^n(C_2,V)\to H^n(C_2,V)\) is the unique map of zero objects.

Source: derived here. -/
theorem invisible_zero_cohomology_isIso (n : ℕ) :
    IsIso (map (MonoidHom.id G) (0 : invisible ⟶ invisible) n) :=
  (invisible_cohomology_isZero n).isIso (invisible_cohomology_isZero n) _

/-- **The original unbounded invisible coefficient complex.**
In every integer degree the term is the same nonzero \(V\), and every differential is zero.

Source: derived here. -/
def invisibleComplex : CochainComplex (Rep ℚ G) ℤ where
  X _ := invisible
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- **The original invisible complex is nonexact in every integer degree.**
For every \(m\in\mathbf Z\), the two zero differentials around the nonzero term \(V\)
cannot form an exact short complex.

Source: derived here. -/
theorem invisibleComplex_not_exactAt (m : ℤ) : ¬ invisibleComplex.ExactAt m := by
  intro h
  have hs := (HomologicalComplex.exactAt_iff invisibleComplex m).1 h
  exact invisible_not_isZero (hs.isZero_of_both_zeros rfl rfl)

/-- **Every group-cohomology image of the same unbounded coefficient complex is exact.**
For every \(n\ge0\) and \(m\in\mathbf Z\), the original degreewise image
\(H^n(C_2,\mathrm{invisibleComplex})\) is exact at \(m\), because its actual middle term is zero.

Source: derived here. -/
theorem invisibleComplex_groupCohomology_exactAt (n : ℕ) (m : ℤ) :
    (((functor ℚ G n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      invisibleComplex).ExactAt m := by
  rw [HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ (invisible_cohomology_isZero n)

end RationalRegularAveraging
