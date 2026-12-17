/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.InnerConjugationAllDegrees
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierMackeyLowDegree

/-!
# **The actual stabilizer Mackey formula in every ordinary degree**

The proved bar-resolution inner-conjugation identity removes the correction
from the original all-degree stabilizer Shapiro square. The existing actual
counit decomposition then gives the full Mackey formula in every degree,
with its original subgroup intersections, conjugation coefficients,
coinduction maps and group-cohomology objects.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

attribute [local instance] schreierOrbitTransversalFintype
  schreierOrbitQuotientFintype schreierOrbitFintype

/-- **Right-coset relations have classical decisions.** For a subgroup
\(L\le X\), the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance classicalAllMackeyRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The original stabilizer Shapiro square is uncorrected in every degree.**
For every \(n\ge0\),
\(\operatorname{Sh}_H;H^n(c_t,1)=H^n(\iota,e_t)\).
The generic conjugation identity is proved by the actual bar comparison.

Source: derived here.
-/
theorem schreierStabilizer_shapiro_all (B : Rep k H) (K : Subgroup G)
    (t : G) (n : ℕ) :
    (coindIso B n).hom ≫
        map (Subgroup.schreierStabilizerConjHom H K t)
          (𝟙 (res (Subgroup.schreierStabilizerConjHom H K t) B)) n =
      map (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)
        (schreierCoinducedEvaluation B K t) n := by
  rw [schreierStabilizer_shapiro_twisted, map_innerConjugation_all, Category.id_comp]

/-- **The inverse Shapiro chart gives the actual stabilizer map in every degree.**
For \(n\ge0\),
\(\operatorname{Sh}_H^{-1};\operatorname{res}_K;H^n(\tau_t);
\operatorname{Sh}_{J_t}=H^n(c_t,1)\).

Source: derived here.
-/
@[reassoc]
theorem schreierStabilizer_inverse_shapiro_all (B : Rep k H)
    (K : Subgroup G) (t : G) (n : ℕ) :
    (coindIso B n).inv ≫ map K.subtype (𝟙 (res K.subtype (coind H.subtype B))) n ≫
        map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n ≫
          (coindIso (res (Subgroup.schreierStabilizerConjHom H K t) B) n).hom =
      map (Subgroup.schreierStabilizerConjHom H K t)
        (𝟙 (res (Subgroup.schreierStabilizerConjHom H K t) B)) n := by
  rw [schreierStabilizer_restriction_coinduction_shapiro,
    ← schreierStabilizer_shapiro_all B K t n, Iso.inv_hom_id_assoc]

/-- **A stabilizer counit term gives the Mackey term in every degree.**
For \(n\ge0\),
\(\operatorname{Sh}_H^{-1};\operatorname{res}_K;H^n(\mathcal N_t)
=H^n(c_t,\psi_t);\operatorname{cor}_{J_t}^K\).

Source: derived here.
-/
theorem schreierStabilizerCounitTerm_cohomology_all (A : Rep k G)
    (K : Subgroup G) [H.FiniteIndex] (t : G) (n : ℕ) :
    (coindIso (res H.subtype A) n).inv ≫
        map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) n ≫
          map (MonoidHom.id K) (schreierStabilizerCounitTerm A K t) n =
      map (Subgroup.schreierStabilizerConjHom H K t) (schreierStabilizerCoefficient A K t) n ≫
        cor (Subgroup.schreierStabilizer H K t) (res K.subtype A) n := by
  let J := Subgroup.schreierStabilizer H K t
  let B := res (Subgroup.schreierStabilizerConjHom H K t) (res H.subtype A)
  let C := res J.subtype (res K.subtype A)
  have hcoef : map (MonoidHom.id K) (coindMap J.subtype (schreierStabilizerCoefficient A K t)) n =
      (coindIso B n).hom ≫ map (MonoidHom.id J) (schreierStabilizerCoefficient A K t) n ≫
        (coindIso C n).inv := by
    apply (cancel_mono (coindIso C n).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact coindIso_hom_naturality (schreierStabilizerCoefficient A K t) n
  calc
    _ = (coindIso (res H.subtype A) n).inv ≫
        map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) n ≫
          map (MonoidHom.id K) (schreierCoinducedStabilizerMap (res H.subtype A) K t) n ≫
          (coindIso B n).hom ≫ map (MonoidHom.id J) (schreierStabilizerCoefficient A K t) n ≫
          (coindIso C n).inv ≫
          map (MonoidHom.id K) ((coindResAdjunction k J).counit.app (res K.subtype A)) n := by
      simp only [schreierStabilizerCounitTerm, map_id_comp, Category.assoc]
      rw [hcoef]
      simp only [Category.assoc]
    _ = map (Subgroup.schreierStabilizerConjHom H K t) (𝟙 B) n ≫
        map (MonoidHom.id J) (schreierStabilizerCoefficient A K t) n ≫
          cor J (res K.subtype A) n := by
      rw [schreierStabilizer_inverse_shapiro_all_assoc _ K t n]
      rfl
    _ = _ := by
      rw [← Category.assoc, ← map_comp]
      rfl

/-- **The full original Mackey formula holds in every ordinary degree.**
Choose \(t_\omega\in T\) with \([t_\omega]=\omega\), and right
transversals \(S_\omega\) for \(J_\omega\le K\). For \(n\ge0\),
\(\operatorname{cor}_H^G;\operatorname{res}_K^G
=\sum_\omega H^n(c_\omega,\psi_\omega);\operatorname{cor}_{J_\omega}^K\).

Source: derived here.
-/
theorem schreierMackey_all (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (r : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G) → (T : Set G))
    (hr : ∀ ω, Quotient.mk'' (r ω) = ω)
    (S : ∀ ω, (Subgroup.schreierStabilizer H K (r ω : G)).RightTransversal)
    (n : ℕ) :
    cor H A n ≫ map K.subtype (𝟙 (res K.subtype A)) n =
      ∑ ω, map (Subgroup.schreierStabilizerConjHom H K (r ω : G))
        (schreierStabilizerCoefficient A K (r ω : G)) n ≫
          cor (Subgroup.schreierStabilizer H K (r ω : G)) (res K.subtype A) n := by
  calc
    _ = (coindIso (res H.subtype A) n).inv ≫
        map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) n ≫
          map (MonoidHom.id K) ((resFunctor K.subtype).map
            ((coindResAdjunction k H).counit.app A)) n := by
      rw [cor, Category.assoc, schreierCounit_restriction_naturality]
    _ = (coindIso (res H.subtype A) n).inv ≫
        map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) n ≫
          ∑ ω, map (MonoidHom.id K) (schreierStabilizerCounitTerm A K (r ω : G)) n := by
      rw [← sum_schreierStabilizerCounitTerms A K T r hr S, map_coefficient_sum]
    _ = _ := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      exact schreierStabilizerCounitTerm_cohomology_all A K (r ω : G) n

end groupCohomology
