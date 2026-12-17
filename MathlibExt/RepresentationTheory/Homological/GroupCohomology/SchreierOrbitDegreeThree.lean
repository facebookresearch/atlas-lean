/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitDecomposition
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeThree

/-!
# **The third orbit cochain and the degree-two differential**

For \(H\le G\) of finite index, a right transversal \(T\), and a subgroup
\(K\le G\), each orbit \(\omega\in T/K\) retains the three consecutive
Schreier factors. Its third cochain commutes with \(d^2\), so the orbit
one-, two- and three-cochains define a map of the short
complex computing \(H^2\).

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

/-- **Three successive factors of the same orbit.** Write
\(t_1=r_T(t,g_1)\), \(t_2=r_T(t_1,g_2)\). For \(f:H^3\to A\),
\[
L^3_\omega(f)(g_1,g_2,g_3)=\sum_{t\in\omega}\rho(t^{-1})
 f(a_T(t,g_1),a_T(t_1,g_2),a_T(t_2,g_3)).
\]

Source: derived here.
-/
def schreierOrbitCochainThree (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    (H × H × H → A) →ₗ[k] (K × K × K → A) where
  toFun f p := ∑ t : ω.orbit,
    A.ρ ((t : (T : Set G)) : G)⁻¹
      (f (T.schreierFactor t (p.1 : G),
        T.schreierFactor (T.schreierRep t (p.1 : G)) (p.2.1 : G),
        T.schreierFactor (T.schreierRep (T.schreierRep t (p.1 : G)) (p.2.1 : G))
          (p.2.2 : G)))
  map_add' f₁ f₂ := by
    funext p
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext p
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **The third orbit reader keeps both state transitions.** At a triple
\((g_1,g_2,g_3)\in K^3\), the map is the stated finite weighted sum.

Source: derived here.
-/
@[simp]
theorem schreierOrbitCochainThree_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G))
    (f : H × H × H → A) (g₁ g₂ g₃ : K) :
    schreierOrbitCochainThree A K T ω f (g₁, g₂, g₃) = ∑ t : ω.orbit,
      A.ρ ((t : (T : Set G)) : G)⁻¹
        (f (T.schreierFactor t (g₁ : G),
          T.schreierFactor (T.schreierRep t (g₁ : G)) (g₂ : G),
          T.schreierFactor (T.schreierRep (T.schreierRep t (g₁ : G)) (g₂ : G))
            (g₃ : G))) := rfl

/-- **Reindexing the leading binary term stays within the orbit.** For
\(g_1,g_2,g_3\in K\), the leading weighted sum at \(r_T(t,g_1)\)
is exactly \(\rho(g_1)L^2_\omega(f)(g_2,g_3)\).

Source: derived here.
-/
theorem schreierOrbit_sum_rho_mul_rep_inv_twoFactor (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G))
    (f : H × H → A) (g₁ g₂ g₃ : K) :
    (∑ t : ω.orbit, A.ρ ((g₁ : G) * (T.schreierRep t (g₁ : G) : G)⁻¹)
      (f (T.schreierFactor (T.schreierRep t (g₁ : G)) (g₂ : G),
        T.schreierFactor (T.schreierRep (T.schreierRep t (g₁ : G)) (g₂ : G))
          (g₃ : G)))) =
      A.ρ (g₁ : G) (schreierOrbitCochainTwo A K T ω f (g₂, g₃)) := by
  calc
    _ = ∑ t : ω.orbit, A.ρ ((g₁ : G) * ((t : (T : Set G)) : G)⁻¹)
        (f (T.schreierFactor t (g₂ : G),
          T.schreierFactor (T.schreierRep t (g₂ : G)) (g₃ : G))) :=
      (T.schreierOrbitRepEquiv K ω g₁).sum_comp
        (fun t : ω.orbit => A.ρ ((g₁ : G) * ((t : (T : Set G)) : G)⁻¹)
          (f (T.schreierFactor t (g₂ : G),
            T.schreierFactor (T.schreierRep t (g₂ : G)) (g₃ : G))))
    _ = _ := by
      rw [schreierOrbitCochainTwo_apply, map_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [map_mul, mul_apply_eq_comp]

/-- **The third orbit cochain intertwines the differential.** For
\(f:H^2\to A\), \(L^3_\omega d^2_H(f)=d^2_KL^2_\omega(f)\).
The original three-factor term identity supplies every sign.

Source: derived here.
-/
theorem schreierOrbitCochainThree_d₂₃ (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H × H → A) :
    schreierOrbitCochainThree A K T ω ((d₂₃ (res H.subtype A)).hom f) =
      (d₂₃ (res K.subtype A)).hom (schreierOrbitCochainTwo A K T ω f) := by
  funext g
  rcases g with ⟨g₁, g₂, g₃⟩
  rw [schreierOrbitCochainThree_apply]
  simp_rw [corestrictionCochainThree_d₂₃_term]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    schreierOrbit_sum_rho_mul_rep_inv_twoFactor]
  rfl

/-- **Coefficient maps commute with the third orbit term.** For a
representation morphism \(\phi:A\to A'\),
\(\phi L^{3,A}_\omega(f)=L^{3,A'}_\omega(\phi\circ f)\) at every triple.

Source: derived here.
-/
theorem schreierOrbitCochainThree_coefficient {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G))
    (f : H × H × H → A) (g₁ g₂ g₃ : K) :
    φ.hom (schreierOrbitCochainThree A K T ω f (g₁, g₂, g₃)) =
      schreierOrbitCochainThree A' K T ω (fun h => φ.hom (f h)) (g₁, g₂, g₃) := by
  rw [schreierOrbitCochainThree_apply, schreierOrbitCochainThree_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **The third orbit summands recover the original ternary transfer.**
For \(g_1,g_2,g_3\in K\),
\(\sum_\omega L^3_\omega(f)(g_1,g_2,g_3)=L^3_T(f)(g_1,g_2,g_3)\).

Source: derived here.
-/
theorem sum_schreierOrbitCochainThree_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (f : H × H × H → A) (g₁ g₂ g₃ : K) :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitCochainThree A K T ω f (g₁, g₂, g₃)) =
      corestrictionCochainThree A T f ((g₁ : G), (g₂ : G), (g₃ : G)) := by
  simp only [schreierOrbitCochainThree_apply, corestrictionCochainThree_apply]
  exact sum_schreierOrbits K T (fun t => A.ρ (t : G)⁻¹
    (f (T.schreierFactor t (g₁ : G),
      T.schreierFactor (T.schreierRep t (g₁ : G)) (g₂ : G),
      T.schreierFactor (T.schreierRep (T.schreierRep t (g₁ : G)) (g₂ : G)) (g₃ : G))))

end groupCohomology
