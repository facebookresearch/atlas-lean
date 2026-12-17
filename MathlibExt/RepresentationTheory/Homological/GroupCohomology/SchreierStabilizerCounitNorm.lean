/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierStabilizerTransversalChart
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedStabilizerEvaluation
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedLowDegree
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitDecomposition

/-!
# **The stabilizer counit reads the original orbit norm**

Let \(H\le G\) have finite index, \(K\le G\), and \(A\) be a representation
of \(G\). For \(t\in T\), the stabilizer coinduction map \(\tau_t\),
the coefficient \(\psi_t=\rho(t^{-1})\), and the existing finite-index
counit give a \(K\)-representation map. Its value on an \(H\)-equivariant
function is the original weighted sum over the orbit of \(t\).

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

/-- **Right-coset equivalence has a decision in classical logic.**
For any subgroup \(L\le X\), the relation \(Lx=Ly\) is decidable
in classical logic, as required by the given finite-index counit.

Source: derived here.
-/
noncomputable local instance classicalStabilizerRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The stabilizer term is the coinduction-counit composite.**
Put \(\mathcal N_t=\tau_t;\operatorname{Coind}_{J_t}^K(\psi_t);
\epsilon_{J_t}^K\), mapping \((\operatorname{Coind}_H^G A|_H)|_K\to A|_K\).

Source: derived here.
-/
def schreierStabilizerCounitTerm (A : Rep k G) (K : Subgroup G)
    [H.FiniteIndex] (t : G) :
    res K.subtype (coind H.subtype (res H.subtype A)) ⟶ res K.subtype A :=
  schreierCoinducedStabilizerMap (res H.subtype A) K t ≫
    coindMap (Subgroup.schreierStabilizer H K t).subtype (schreierStabilizerCoefficient A K t) ≫
      (coindResAdjunction k (Subgroup.schreierStabilizer H K t)).counit.app (res K.subtype A)

/-- **An original decomposition preserves the weighted coinduced value.**
For \(x=hr\), \(r=r_T(x)\), an \(H\)-equivariant function satisfies
\(\rho(x^{-1})f(x)=\rho(r^{-1})f(r)\).

Source: derived here.
-/
theorem schreierCoinducedWeightedRead_rep (A : Rep k G) (T : H.RightTransversal)
    (f : coind H.subtype (res H.subtype A)) (x : G) :
    A.ρ x⁻¹ (f.1 x) = A.ρ ((T.2.equiv x).2 : G)⁻¹ (f.1 (T.2.equiv x).2) := by
  apply coinducedWeightedRead_eq
  apply Quotient.sound
  rw [QuotientGroup.rightRel_apply]
  have hx : ((T.2.equiv x).1 : G) * ((T.2.equiv x).2 : G) = x :=
    T.2.equiv_fst_mul_equiv_snd x
  rw [← hx, mul_inv_rev, mul_inv_cancel_left]
  exact H.inv_mem (T.2.equiv x).1.property

/-- **The stabilizer norm term has the original orbit reader.** For a
\(J_t\)-right transversal \(S\),
\(\mathcal N_t(f)=\sum_{r\in[t].\operatorname{orbit}}\rho(r^{-1})f(r)\).
The stabilizer-transversal chart identifies the two finite sums.

Source: derived here.
-/
theorem schreierStabilizerCounitTerm_apply (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal)
    (f : coind H.subtype (res H.subtype A)) :
    (schreierStabilizerCounitTerm A K (t : G)).hom f =
      ∑ r : (Quotient.mk'' t : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)).orbit,
        A.ρ ((r : (T : Set G)) : G)⁻¹ (f.1 r) := by
  change ((coindResAdjunction k (Subgroup.schreierStabilizer H K (t : G))).counit.app
    (res K.subtype A)).hom
      ((coindMap (Subgroup.schreierStabilizer H K (t : G)).subtype
        (schreierStabilizerCoefficient A K (t : G))).hom
          ((schreierCoinducedStabilizerMap (res H.subtype A) K (t : G)).hom f)) = _
  rw [coindResCounit_apply_rightTransversal (res K.subtype A) S]
  change (∑ s : (S : Set K), A.ρ (((s : K) : G)⁻¹)
    (A.ρ (t : G)⁻¹ (f.1 ((t : G) * ((s : K) : G))))) = _
  have hterms (s : (S : Set K)) :
      A.ρ (((s : K) : G)⁻¹) (A.ρ (t : G)⁻¹ (f.1 ((t : G) * ((s : K) : G)))) =
        A.ρ (T.schreierRep t ((s : K) : G) : G)⁻¹
          (f.1 (T.schreierRep t ((s : K) : G))) := by
    calc
      _ = A.ρ ((t : G) * ((s : K) : G))⁻¹ (f.1 ((t : G) * ((s : K) : G))) := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev]
      _ = _ := schreierCoinducedWeightedRead_rep A T f _
  simp_rw [hterms]
  exact (T.schreierStabilizerTransversalChart K t S).sum_comp
    (fun r => A.ρ ((r : (T : Set G)) : G)⁻¹ (f.1 r))

/-- **All stabilizer counit terms sum to the original restricted counit.**
Choose representatives \(r_\omega\in T\) with \([r_\omega]=\omega\), and
right transversals \(S_\omega\) of their stabilizers. Then
\(\sum_\omega\mathcal N_{r_\omega}=\epsilon_H^G|_K\).

Source: derived here.
-/
theorem sum_schreierStabilizerCounitTerms (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (r : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G) → (T : Set G))
    (hr : ∀ ω, Quotient.mk'' (r ω) = ω)
    (S : ∀ ω, (Subgroup.schreierStabilizer H K (r ω : G)).RightTransversal) :
    (∑ ω, schreierStabilizerCounitTerm A K (r ω : G)) =
      (resFunctor K.subtype).map ((coindResAdjunction k H).counit.app A) := by
  ext f
  let ev : (res K.subtype (coind H.subtype (res H.subtype A)) ⟶ res K.subtype A) →+ A :=
    { toFun := fun m => m.hom f
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : (∑ ω, schreierStabilizerCounitTerm A K (r ω : G)).hom f =
      ∑ ω, (schreierStabilizerCounitTerm A K (r ω : G)).hom f :=
    ev.map_sum (fun ω => schreierStabilizerCounitTerm A K (r ω : G)) Finset.univ
  rw [he]
  have hω (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
      (schreierStabilizerCounitTerm A K (r ω : G)).hom f =
        ∑ s : ω.orbit, A.ρ ((s : (T : Set G)) : G)⁻¹ (f.1 s) := by
    simpa only [hr ω] using schreierStabilizerCounitTerm_apply A K T (r ω) (S ω) f
  change (∑ ω, (schreierStabilizerCounitTerm A K (r ω : G)).hom f) =
    ((coindResAdjunction k H).counit.app A).hom f
  simp_rw [hω]
  rw [coindResCounit_apply_rightTransversal A T]
  exact sum_schreierOrbits K T (fun t => A.ρ (t : G)⁻¹ (f.1 t))

end groupCohomology
