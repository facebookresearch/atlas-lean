/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitCochains
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# **The finite orbit decomposition of the original transfer formula**

Let \(H\le G\) have finite index, let \(T\) be a right transversal,
and let \(K\le G\). The equivalence
\(T\simeq\coprod_{\omega\in T/K}\omega\) partitions the representatives.
Summing the orbit cochains therefore recovers the original Schreier
cochain transfer restricted from \(G\) to \(K\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u v
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

attribute [local instance] schreierOrbitTransversalFintype
  schreierOrbitQuotientFintype schreierOrbitFintype

/-- **Finite summation over representative orbits.** For an
additive commutative monoid \(B\) and \(f:T\to B\),
\(\sum_{\omega\in T/K}\sum_{t\in\omega}f(t)=\sum_{t\in T}f(t)\).
The proof uses the disjoint-orbit equivalence.

Source: derived here.
-/
theorem sum_schreierOrbits {B : Type v} [AddCommMonoid B] (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (f : (T : Set G) → B) :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      ∑ t : ω.orbit, f t) = ∑ t : (T : Set G), f t := by
  simpa only [Fintype.sum_sigma] using
    (MulAction.selfEquivSigmaOrbits' Kᵐᵒᵖ (T : Set G)).symm.sum_comp f

/-- **Orbit norms sum to the original norm.** For \(x\in A\),
\(\sum_\omega N_\omega(x)=N_T(x)\), independently of \(K\).

Source: derived here.
-/
theorem sum_schreierOrbitZero_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (x : A) :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitZero A K T ω x) = corestrictionZero A T x := by
  simp only [schreierOrbitZero_apply, corestrictionZero_apply]
  exact sum_schreierOrbits K T (fun t => A.ρ (t : G)⁻¹ x)

/-- **The norm decomposition is an equality of the given linear maps.**
The finite sum satisfies \(\sum_\omega N_\omega=N_T\).

Source: derived here.
-/
theorem sum_schreierOrbitZero (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitZero A K T ω) = corestrictionZero A T := by
  ext x
  simpa using sum_schreierOrbitZero_apply A K T x

/-- **Orbit one-cochains recover the restricted original cochain.** For
\(f:H\to A\) and \(g\in K\),
\(\sum_\omega L^1_\omega(f)(g)=L^1_T(f)(g)\).

Source: derived here.
-/
theorem sum_schreierOrbitCochainOne_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (f : H → A) (g : K) :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitCochainOne A K T ω f g) = corestrictionCochainOne A T f (g : G) := by
  simp only [schreierOrbitCochainOne_apply, corestrictionCochainOne_apply]
  exact sum_schreierOrbits K T
    (fun t => A.ρ (t : G)⁻¹ (f (T.schreierFactor t (g : G))))

/-- **The one-cochain decomposition uses coefficient restriction.**
As linear maps, \(\sum_\omega L^1_\omega=\operatorname{res}_K L^1_T\).
The right-hand side is the existing degree-one cochain map.

Source: derived here.
-/
theorem sum_schreierOrbitCochainOne (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitCochainOne A K T ω) =
      (cochainsMap₁ K.subtype (𝟙 (Rep.res K.subtype A))).hom.comp
        (corestrictionCochainOne A T) := by
  ext f g
  simpa using sum_schreierOrbitCochainOne_apply A K T f g

/-- **Orbit two-cochains recover the restricted binary formula.** For
\(f:H\times H\to A\) and \(g_1,g_2\in K\),
\(\sum_\omega L^2_\omega(f)(g_1,g_2)=L^2_T(f)(g_1,g_2)\).

Source: derived here.
-/
theorem sum_schreierOrbitCochainTwo_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (f : H × H → A) (g₁ g₂ : K) :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitCochainTwo A K T ω f (g₁, g₂)) =
      corestrictionCochainTwo A T f ((g₁ : G), (g₂ : G)) := by
  simp only [schreierOrbitCochainTwo_apply, corestrictionCochainTwo_apply]
  exact sum_schreierOrbits K T (fun t => A.ρ (t : G)⁻¹
    (f (T.schreierFactor t (g₁ : G),
      T.schreierFactor (T.schreierRep t (g₁ : G)) (g₂ : G))))

/-- **The binary decomposition is the existing degree-two restriction.**
As linear maps, \(\sum_\omega L^2_\omega=\operatorname{res}_K L^2_T\).

Source: derived here.
-/
theorem sum_schreierOrbitCochainTwo (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitCochainTwo A K T ω) =
      (cochainsMap₂ K.subtype (𝟙 (Rep.res K.subtype A))).hom.comp
        (corestrictionCochainTwo A T) := by
  ext f p
  simpa using sum_schreierOrbitCochainTwo_apply A K T f p.1 p.2

end groupCohomology
