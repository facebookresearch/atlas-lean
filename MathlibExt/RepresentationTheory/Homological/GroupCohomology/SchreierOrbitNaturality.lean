/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitCochains
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNaturality

/-!
# **Coefficient naturality of the orbit summands**

For a morphism \(\phi:A\to A'\) of representations of \(G\), the given
orbit formulas commute with \(\phi\) in degrees zero, one and two.
Only the intertwining equation and finite linear sums are used;
\(\phi\) may have a nonzero kernel.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}
variable {A A' A'' : Rep k G}

attribute [local instance] schreierOrbitTransversalFintype
  schreierOrbitQuotientFintype schreierOrbitFintype

/-- **An intertwiner commutes with every orbit norm.** For
\(\phi:A\to A'\) and \(x\in A\),
\(\phi N^A_\omega(x)=N^{A'}_\omega(\phi x)\).

Source: derived here.
-/
theorem schreierOrbitZero_coefficient (φ : A ⟶ A') (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (x : A) :
    φ.hom (schreierOrbitZero A K T ω x) =
      schreierOrbitZero A' K T ω (φ.hom x) := by
  rw [schreierOrbitZero_apply, schreierOrbitZero_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **Coefficient naturality of an orbit one-cochain.** For \(f:H\to A\)
and \(g\in K\),
\(\phi(L^{1,A}_\omega(f)(g))=L^{1,A'}_\omega(\phi\circ f)(g)\).

Source: derived here.
-/
theorem schreierOrbitCochainOne_coefficient (φ : A ⟶ A') (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H → A) (g : K) :
    φ.hom (schreierOrbitCochainOne A K T ω f g) =
      schreierOrbitCochainOne A' K T ω (fun h => φ.hom (f h)) g := by
  rw [schreierOrbitCochainOne_apply, schreierOrbitCochainOne_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **Coefficient naturality preserves both original factors.** For
\(f:H\times H\to A\) and \(g_1,g_2\in K\),
\(\phi L^{2,A}_\omega(f)=L^{2,A'}_\omega(\phi\circ f)\) at that pair.

Source: derived here.
-/
theorem schreierOrbitCochainTwo_coefficient (φ : A ⟶ A') (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H × H → A)
    (g₁ g₂ : K) :
    φ.hom (schreierOrbitCochainTwo A K T ω f (g₁, g₂)) =
      schreierOrbitCochainTwo A' K T ω (fun h => φ.hom (f h)) (g₁, g₂) := by
  rw [schreierOrbitCochainTwo_apply, schreierOrbitCochainTwo_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **Successive coefficients use the same orbit norm.** For
\(A\xrightarrow{\phi}A'\xrightarrow{\psi}A''\),
\(\psi\phi N^A_\omega=N^{A''}_\omega\psi\phi\).
Both routes are the original linear-map composition.

Source: derived here.
-/
theorem schreierOrbitZero_coefficient_comp (φ : A ⟶ A') (ψ : A' ⟶ A'')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (x : A) :
    ψ.hom (φ.hom (schreierOrbitZero A K T ω x)) =
      schreierOrbitZero A'' K T ω (ψ.hom (φ.hom x)) := by
  rw [schreierOrbitZero_coefficient, schreierOrbitZero_coefficient]

/-- **Two coefficient changes commute with the same one-cochain summand.**
For \(f:H\to A\), \(\psi\phi L^{1,A}_\omega(f)
=L^{1,A''}_\omega(\psi\phi\circ f)\) at every \(g\in K\).

Source: derived here.
-/
theorem schreierOrbitCochainOne_coefficient_comp (φ : A ⟶ A') (ψ : A' ⟶ A'')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H → A) (g : K) :
    ψ.hom (φ.hom (schreierOrbitCochainOne A K T ω f g)) =
      schreierOrbitCochainOne A'' K T ω (fun h => ψ.hom (φ.hom (f h))) g := by
  rw [schreierOrbitCochainOne_coefficient, schreierOrbitCochainOne_coefficient]

/-- **Two coefficient changes preserve the binary orbit formula.**
For \(f:H^2\to A\), \(\psi\phi L^{2,A}_\omega(f)
=L^{2,A''}_\omega(\psi\phi\circ f)\) at every pair in \(K^2\).

Source: derived here.
-/
theorem schreierOrbitCochainTwo_coefficient_comp (φ : A ⟶ A') (ψ : A' ⟶ A'')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H × H → A)
    (g₁ g₂ : K) :
    ψ.hom (φ.hom (schreierOrbitCochainTwo A K T ω f (g₁, g₂))) =
      schreierOrbitCochainTwo A'' K T ω (fun h => ψ.hom (φ.hom (f h))) (g₁, g₂) := by
  rw [schreierOrbitCochainTwo_coefficient, schreierOrbitCochainTwo_coefficient]

end groupCohomology
