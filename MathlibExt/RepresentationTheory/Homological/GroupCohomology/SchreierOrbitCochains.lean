/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierRepresentativeAction
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeTwo

/-!
# **Orbit summands of the original low-degree Schreier transfer**

Let \(A\) be a representation of \(G\) over a commutative ring \(k\),
let \(H\le G\) have finite index, and let \(T\) be an \(H\)-right transversal.
For a subgroup \(K\le G\), write \(\Omega=T/K\) for the orbit quotient
of the right representative action. Each orbit \(\omega\in\Omega\) supplies
the same weighted Schreier formula, restricted to its representatives.
The degree-zero, one and two targets are the original cochains of \(K\)
with coefficients in \(A|_K\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MulOpposite

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Finite index makes the original representatives finite.**
The transversal has \(|T|=[G:H]<\infty\).

Source: derived here.
-/
noncomputable local instance schreierOrbitTransversalFintype
    (T : H.RightTransversal) [H.FiniteIndex] : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right

/-- **A finite transversal has finitely many subgroup orbits.**
The quotient \(T/K\) is finite for every subgroup \(K\le G\).

Source: derived here.
-/
noncomputable local instance schreierOrbitQuotientFintype
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex] :
    Fintype (MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) := Fintype.ofFinite _

/-- **Each subgroup orbit has finitely many representatives.**
For \(\omega\in T/K\), its subset \(\omega\subseteq T\) is finite.

Source: derived here.
-/
noncomputable local instance schreierOrbitFintype
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) : Fintype ω.orbit :=
  Fintype.ofFinite _

/-- **The norm summand of a orbit.** For \(x\in A\), put
\(N_\omega(x)=\sum_{t\in\omega}\rho(t^{-1})x\).
The orbit is finite because \([G:H]<\infty\).

Source: derived here.
-/
def schreierOrbitZero (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) : A →ₗ[k] A :=
  ∑ t : ω.orbit, A.ρ ((t : (T : Set G)) : G)⁻¹

/-- **The original orbit norm evaluated on a coefficient.** Its value is
the finite sum \(N_\omega(x)=\sum_{t\in\omega}\rho(t^{-1})x\).

Source: derived here.
-/
@[simp]
theorem schreierOrbitZero_apply (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (x : A) :
    schreierOrbitZero A K T ω x =
      ∑ t : ω.orbit, A.ρ ((t : (T : Set G)) : G)⁻¹ x := by
  simp [schreierOrbitZero]

/-- **The one-cochain summand of an orbit.** For \(f:H\to A\) and \(g\in K\),
\(L^1_\omega(f)(g)=\sum_{t\in\omega}\rho(t^{-1})f(a_T(t,g))\),
where \(tg=a_T(t,g)r_T(t,g)\) is the original Schreier decomposition.

Source: derived here.
-/
def schreierOrbitCochainOne (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    (H → A) →ₗ[k] (K → A) where
  toFun f g := ∑ t : ω.orbit,
    A.ρ ((t : (T : Set G)) : G)⁻¹ (f (T.schreierFactor t (g : G)))
  map_add' f₁ f₂ := by
    funext g
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext g
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **Evaluation of the orbit one-cochain.** For \(g\in K\), the linear-map reader is
\(L^1_\omega(f)(g)\) with the displayed original factors.

Source: derived here.
-/
@[simp]
theorem schreierOrbitCochainOne_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H → A) (g : K) :
    schreierOrbitCochainOne A K T ω f g = ∑ t : ω.orbit,
      A.ρ ((t : (T : Set G)) : G)⁻¹ (f (T.schreierFactor t (g : G))) := rfl

/-- **The two-cochain summand retains both consecutive factors.** For
\(f:H\times H\to A\) and \(g_1,g_2\in K\),
\[
L^2_\omega(f)(g_1,g_2)=\sum_{t\in\omega}\rho(t^{-1})
 f(a_T(t,g_1),a_T(r_T(t,g_1),g_2)).
\]

Source: derived here.
-/
def schreierOrbitCochainTwo (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    (H × H → A) →ₗ[k] (K × K → A) where
  toFun f p := ∑ t : ω.orbit,
    A.ρ ((t : (T : Set G)) : G)⁻¹
      (f (T.schreierFactor t (p.1 : G),
        T.schreierFactor (T.schreierRep t (p.1 : G)) (p.2 : G)))
  map_add' f₁ f₂ := by
    funext p
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext p
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **Evaluation of the orbit two-cochain.** The reader uses the same
state transition \(t\mapsto r_T(t,g_1)\) as the original transfer.

Source: derived here.
-/
@[simp]
theorem schreierOrbitCochainTwo_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H × H → A) (g₁ g₂ : K) :
    schreierOrbitCochainTwo A K T ω f (g₁, g₂) = ∑ t : ω.orbit,
      A.ρ ((t : (T : Set G)) : G)⁻¹
        (f (T.schreierFactor t (g₁ : G),
          T.schreierFactor (T.schreierRep t (g₁ : G)) (g₂ : G))) := rfl

/-- **Orbit reindexing of the leading norm term.** For \(g\in K\),
\(\sum_{t\in\omega}\rho(gr_T(t,g)^{-1})x
=\rho(g)\sum_{t\in\omega}\rho(t^{-1})x\).
The representative permutation stays inside \(\omega\).

Source: derived here.
-/
theorem schreierOrbit_sum_rho_mul_rep_inv (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (x : A) (g : K) :
    (∑ t : ω.orbit, A.ρ ((g : G) * (T.schreierRep t (g : G) : G)⁻¹) x) =
      A.ρ (g : G) (∑ t : ω.orbit, A.ρ ((t : (T : Set G)) : G)⁻¹ x) := by
  calc
    _ = ∑ t : ω.orbit, A.ρ ((g : G) * ((t : (T : Set G)) : G)⁻¹) x :=
      (T.schreierOrbitRepEquiv K ω g).sum_comp
        (fun t : ω.orbit => A.ρ ((g : G) * ((t : (T : Set G)) : G)⁻¹) x)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [map_mul, mul_apply_eq_comp]

/-- **Orbit reindexing of the leading one-cochain term.** For \(g_1,g_2\in K\),
\[
\sum_{t\in\omega}\rho(g_1r_T(t,g_1)^{-1})f(a_T(r_T(t,g_1),g_2))
=\rho(g_1)L^1_\omega(f)(g_2).
\]

Source: derived here.
-/
theorem schreierOrbit_sum_rho_mul_rep_inv_factor (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H → A) (g₁ g₂ : K) :
    (∑ t : ω.orbit, A.ρ ((g₁ : G) * (T.schreierRep t (g₁ : G) : G)⁻¹)
      (f (T.schreierFactor (T.schreierRep t (g₁ : G)) (g₂ : G)))) =
      A.ρ (g₁ : G) (schreierOrbitCochainOne A K T ω f g₂) := by
  calc
    _ = ∑ t : ω.orbit, A.ρ ((g₁ : G) * ((t : (T : Set G)) : G)⁻¹)
        (f (T.schreierFactor t (g₂ : G))) :=
      (T.schreierOrbitRepEquiv K ω g₁).sum_comp
        (fun t : ω.orbit => A.ρ ((g₁ : G) * ((t : (T : Set G)) : G)⁻¹)
          (f (T.schreierFactor t (g₂ : G))))
    _ = _ := by
      rw [schreierOrbitCochainOne_apply, map_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [map_mul, mul_apply_eq_comp]

/-- **The orbit norm intertwines the first cochain differential.** With
the original restricted coefficients, \(L^1_\omega d^0_H=d^0_KN_\omega\).
Each orbit is invariant under the representative action of \(K\).

Source: derived here.
-/
theorem schreierOrbitCochainOne_d₀₁ (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (x : A) :
    schreierOrbitCochainOne A K T ω
        ((d₀₁ (Rep.res H.subtype A)).hom x) =
      (d₀₁ (Rep.res K.subtype A)).hom (schreierOrbitZero A K T ω x) := by
  funext g
  rw [schreierOrbitCochainOne_apply]
  simp only [d₀₁_hom_apply, schreierOrbitZero_apply]
  change (∑ t : ω.orbit, A.ρ ((t : (T : Set G)) : G)⁻¹
      ((Rep.res H.subtype A).ρ (T.schreierFactor t (g : G)) x - x)) =
    A.ρ (g : G) (∑ t : ω.orbit, A.ρ ((t : (T : Set G)) : G)⁻¹ x) -
      ∑ t : ω.orbit, A.ρ ((t : (T : Set G)) : G)⁻¹ x
  simp_rw [corestrictionCochainOne_d₀₁_term A T x]
  rw [Finset.sum_sub_distrib, schreierOrbit_sum_rho_mul_rep_inv]

/-- **The orbit one-cochain intertwines the second differential.** With
the original two consecutive Schreier factors,
\(L^2_\omega d^1_H=d^1_KL^1_\omega\).

Source: derived here.
-/
theorem schreierOrbitCochainTwo_d₁₂ (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (f : H → A) :
    schreierOrbitCochainTwo A K T ω ((d₁₂ (Rep.res H.subtype A)).hom f) =
      (d₁₂ (Rep.res K.subtype A)).hom (schreierOrbitCochainOne A K T ω f) := by
  funext p
  rcases p with ⟨g₁, g₂⟩
  rw [schreierOrbitCochainTwo_apply]
  simp_rw [corestrictionCochainTwo_d₁₂_term A T f]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    schreierOrbit_sum_rho_mul_rep_inv_factor]
  simp only [d₁₂_hom_apply, schreierOrbitCochainOne_apply]
  rfl

end groupCohomology
