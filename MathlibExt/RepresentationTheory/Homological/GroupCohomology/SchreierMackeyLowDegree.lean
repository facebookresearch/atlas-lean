/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CoefficientAdditivity
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierStabilizerCounitNorm
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierStabilizerShapiro

/-!
# **The full stabilizer Mackey formula in degrees zero, one and two**

Let \(H\le G\) have finite index, \(K\le G\), and \(A\) be a representation
of \(G\). For representatives \(t_\omega\) of \(H\backslash G/K\), put
\(J_\omega=K\cap t_\omega^{-1}Ht_\omega\), viewed in \(K\), and
\(\psi_\omega=\rho(t_\omega^{-1})\). In degrees \(0,1,2\), the original
maps satisfy
\[
\operatorname{cor}_H^G;\operatorname{res}_K^G
=\sum_\omega H^n(c_\omega,\psi_\omega);\operatorname{cor}_{J_\omega}^K.
\]
The proof uses the stabilizer counit decomposition and its proved
Shapiro comparison. No comparison is supplied as a premise.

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

/-- **The right coset relations have classical decisions.** For every
subgroup \(L\le X\), the relation \(Lx=Ly\) has a decision in classical logic.

Source: derived here.
-/
noncomputable local instance classicalMackeyRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **A stabilizer counit term gives the low-degree Mackey term.**
For \(n\le2\),
\(\operatorname{Sh}_H^{-1};\operatorname{res}_K;H^n(\mathcal N_t)
=H^n(c_t,\psi_t);\operatorname{cor}_{J_t}^K\).

Source: derived here.
-/
theorem schreierStabilizerCounitTerm_cohomology_lowDegree (A : Rep k G)
    (K : Subgroup G) [H.FiniteIndex] (t : G) (n : ℕ) (hn : n ≤ 2) :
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
      rw [schreierStabilizer_inverse_shapiro_lowDegree_assoc _ K t n hn]
      rfl
    _ = _ := by
      rw [← Category.assoc, ← map_comp]
      rfl

/-- **The given coefficient counit commutes with original group restriction.**
The two maps through \(H^n(G,A)\) and
\(H^n(K,(\operatorname{Coind}_H^G A|_H)|_K)\) agree, in every degree.

Source: derived here.
-/
theorem schreierCounit_restriction_naturality (A : Rep k G)
    (K : Subgroup G) [H.FiniteIndex] (n : ℕ) :
    map (MonoidHom.id G) ((coindResAdjunction k H).counit.app A) n ≫
        map K.subtype (𝟙 (res K.subtype A)) n =
      map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) n ≫
        map (MonoidHom.id K) ((resFunctor K.subtype).map
          ((coindResAdjunction k H).counit.app A)) n := by
  rw [← map_comp, ← map_comp]
  rfl

/-- **The full original Mackey formula holds in degrees zero, one and two.**
Choose \(t_\omega\in T\) with \([t_\omega]=\omega\), and right
transversals \(S_\omega\) for \(J_\omega\le K\). For \(n\le2\),
\(\operatorname{cor}_H^G;\operatorname{res}_K^G
=\sum_\omega H^n(c_\omega,\psi_\omega);\operatorname{cor}_{J_\omega}^K\).

Source: derived here.
-/
theorem schreierMackey_lowDegree (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (r : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G) → (T : Set G))
    (hr : ∀ ω, Quotient.mk'' (r ω) = ω)
    (S : ∀ ω, (Subgroup.schreierStabilizer H K (r ω : G)).RightTransversal)
    (n : ℕ) (hn : n ≤ 2) :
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
      exact schreierStabilizerCounitTerm_cohomology_lowDegree A K (r ω : G) n hn

end groupCohomology
