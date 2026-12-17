/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierMackeyLowDegree
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitCohomology

/-!
# **Each original orbit map is its conjugate-stabilizer Mackey term**

For \(t\in T\), the original orbit maps on \(H^1\) and \(H^2\) agree with
restriction along \(c_t:J_t\to H\), the coefficient \(\rho(t^{-1})\), and
corestriction from \(J_t\) to \(K\). The comparison reads the existing
coinduced lifts on the original representatives, then uses the stabilizer counit and Shapiro maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

attribute [local instance] schreierOrbitTransversalFintype
  schreierOrbitQuotientFintype schreierOrbitFintype

/-- **The given right-coset decisions are classical.** For any subgroup
\(L\le X\), the relation \(Lx=Ly\) has a decision in classical logic.

Source: derived here.
-/
noncomputable local instance classicalOrbitComparisonRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The original lifted one-cocycle reads its given factor on the transversal.**
For \(r\in T\), \(\widetilde z(g)(r)=z(a_T(r,g))\).

Source: derived here.
-/
theorem schreierLiftOne_transversal (A : Rep k G) (T : H.RightTransversal)
    (z : cocycles₁ (res H.subtype A)) (g : G) (r : (T : Set G)) :
    ((schreierCoinducedCocycleOne A T z) g).1 r = z (T.schreierFactor r g) := by
  change (schreierCoinducedCochainOne A T z g).1 r = _
  rw [schreierCoinducedCochainOne_apply,
    T.2.equiv_snd_eq_self_of_mem_of_one_mem H.one_mem r.property,
    T.2.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem r.property]
  simp only [Subgroup.coe_one, map_one]
  rfl

/-- **The original lifted two-cocycle retains its consecutive factors.**
For \(r\in T\),
\(\widetilde z(g_1,g_2)(r)=z(a_T(r,g_1),a_T(r_T(r,g_1),g_2))\).

Source: derived here.
-/
theorem schreierLiftTwo_transversal (A : Rep k G) (T : H.RightTransversal)
    (z : cocycles₂ (res H.subtype A)) (g₁ g₂ : G) (r : (T : Set G)) :
    ((schreierCoinducedCocycleTwo A T z) (g₁, g₂)).1 r =
      z (T.schreierFactor r g₁, T.schreierFactor (T.schreierRep r g₁) g₂) := by
  change (schreierCoinducedCochainTwo A T z (g₁, g₂)).1 r = _
  rw [schreierCoinducedCochainTwo_apply,
    T.2.equiv_snd_eq_self_of_mem_of_one_mem H.one_mem r.property,
    T.2.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem r.property]
  simp only [Subgroup.coe_one, map_one]
  rfl

/-- **The original degree-one orbit map is its coinduced counit term.**
For a right transversal \(S\) of \(J_t\le K\),
\(M^1_{[t]}=\operatorname{Sh}_H^{-1};\operatorname{res}_K;H^1(\mathcal N_t)\).

Source: derived here.
-/
theorem schreierOrbitH1_eq_coinducedTerm (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    schreierOrbitH1 A K T (Quotient.mk'' t) =
      (coindIso (res H.subtype A) 1).inv ≫
        map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) 1 ≫
          map (MonoidHom.id K) (schreierStabilizerCounitTerm A K (t : G)) 1 := by
  have hi (z : cocycles₁ (res H.subtype A)) :
      (coindIso (res H.subtype A) 1).inv (H1π (res H.subtype A) z) =
        H1π (coind H.subtype (res H.subtype A)) (schreierCoinducedCocycleOne A T z) := by
    rw [← coindIso_schreierCocycleOne A T z]
    change ((coindIso (res H.subtype A) 1).hom ≫
      (coindIso (res H.subtype A) 1).inv).hom _ = _
    rw [Iso.hom_inv_id]
    rfl
  apply (cancel_epi (H1π (res H.subtype A))).mp
  ext z
  change schreierOrbitH1 A K T (Quotient.mk'' t) (H1π (res H.subtype A) z) =
    map (MonoidHom.id K) (schreierStabilizerCounitTerm A K (t : G)) 1
      (map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) 1
        ((coindIso (res H.subtype A) 1).inv (H1π (res H.subtype A) z)))
  rw [H1π_comp_schreierOrbit_apply, hi, H1π_comp_map_apply, H1π_comp_map_apply]
  apply congrArg (H1π (res K.subtype A))
  apply Subtype.ext
  funext a
  change (ShortComplex.cyclesMap' (schreierOrbitShortComplexH1 A K T (Quotient.mk'' t))
      (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData z : K → A) a =
    (schreierStabilizerCounitTerm A K (t : G)).hom
      ((schreierCoinducedCocycleOne A T z) (a : G))
  rw [schreierOrbitCyclesOne_coe, schreierOrbitCochainOne_apply,
    schreierStabilizerCounitTerm_apply A K T t S]
  apply Finset.sum_congr rfl
  intro r hr
  rw [schreierLiftOne_transversal]

/-- **The original degree-two orbit map is the same coinduced counit construction.**
For \(S\), \(M^2_{[t]}=\operatorname{Sh}_H^{-1};\operatorname{res}_K;
H^2(\mathcal N_t)\), on the original degree-two objects.

Source: derived here.
-/
theorem schreierOrbitH2_eq_coinducedTerm (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    schreierOrbitH2 A K T (Quotient.mk'' t) =
      (coindIso (res H.subtype A) 2).inv ≫
        map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) 2 ≫
          map (MonoidHom.id K) (schreierStabilizerCounitTerm A K (t : G)) 2 := by
  have hi (z : cocycles₂ (res H.subtype A)) :
      (coindIso (res H.subtype A) 2).inv (H2π (res H.subtype A) z) =
        H2π (coind H.subtype (res H.subtype A)) (schreierCoinducedCocycleTwo A T z) := by
    rw [← coindIso_schreierCocycleTwo A T z]
    change ((coindIso (res H.subtype A) 2).hom ≫
      (coindIso (res H.subtype A) 2).inv).hom _ = _
    rw [Iso.hom_inv_id]
    rfl
  apply (cancel_epi (H2π (res H.subtype A))).mp
  ext z
  change schreierOrbitH2 A K T (Quotient.mk'' t) (H2π (res H.subtype A) z) =
    map (MonoidHom.id K) (schreierStabilizerCounitTerm A K (t : G)) 2
      (map K.subtype (𝟙 (res K.subtype (coind H.subtype (res H.subtype A)))) 2
        ((coindIso (res H.subtype A) 2).inv (H2π (res H.subtype A) z)))
  rw [H2π_comp_schreierOrbit_apply, hi, H2π_comp_map_apply, H2π_comp_map_apply]
  apply congrArg (H2π (res K.subtype A))
  apply Subtype.ext
  funext a
  change (ShortComplex.cyclesMap' (schreierOrbitShortComplexH2 A K T (Quotient.mk'' t))
      (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData z : K × K → A) a =
    (schreierStabilizerCounitTerm A K (t : G)).hom
      ((schreierCoinducedCocycleTwo A T z) ((a.1 : G), (a.2 : G)))
  rw [schreierOrbitCyclesTwo_coe, schreierOrbitCochainTwo_apply,
    schreierStabilizerCounitTerm_apply A K T t S]
  apply Finset.sum_congr rfl
  intro r hr
  rw [schreierLiftTwo_transversal]

/-- **Each degree-one orbit is its full conjugate-stabilizer term.**
The equality is \(M^1_{[t]}=H^1(c_t,\rho(t^{-1}));
\operatorname{cor}_{J_t}^K\).

Source: derived here.
-/
theorem schreierOrbitH1_eq_stabilizer (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    schreierOrbitH1 A K T (Quotient.mk'' t) =
      map (Subgroup.schreierStabilizerConjHom H K (t : G))
        (schreierStabilizerCoefficient A K (t : G)) 1 ≫
          cor (Subgroup.schreierStabilizer H K (t : G)) (res K.subtype A) 1 := by
  rw [schreierOrbitH1_eq_coinducedTerm A K T t S,
    schreierStabilizerCounitTerm_cohomology_lowDegree A K (t : G) 1 (by decide)]

/-- **Each degree-two orbit is the same full stabilizer construction.**
The equality is \(M^2_{[t]}=H^2(c_t,\rho(t^{-1}));
\operatorname{cor}_{J_t}^K\).

Source: derived here.
-/
theorem schreierOrbitH2_eq_stabilizer (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    schreierOrbitH2 A K T (Quotient.mk'' t) =
      map (Subgroup.schreierStabilizerConjHom H K (t : G))
        (schreierStabilizerCoefficient A K (t : G)) 2 ≫
          cor (Subgroup.schreierStabilizer H K (t : G)) (res K.subtype A) 2 := by
  rw [schreierOrbitH2_eq_coinducedTerm A K T t S,
    schreierStabilizerCounitTerm_cohomology_lowDegree A K (t : G) 2 (by decide)]

end groupCohomology
