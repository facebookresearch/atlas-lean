/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierTransversalEquiv
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeTwo
public import Mathlib.GroupTheory.Index

/-!
# **Schreier transfer under a group isomorphism and coefficient intertwiner**

Let \(e:G\cong G\prime\), \(H\le G\), and let \(T\) be a finite right
transversal. A \(k\)-linear intertwiner \(\phi:A\to e^*A\prime\) carries
the inverse weight \(t^{-1}\) to \(e(t)^{-1}\). The canonical subgroup
isomorphism \(e_H:H\cong e(H)\) carries each successive Schreier factor.
Thus the degree-zero, one- and two-cochain formulas commute with the
actual transported transversal \(e(T)\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep Subgroup.RightTransversal

namespace groupCohomology

universe u
variable {k G G' : Type u} [CommRing k] [Group G] [Group G']
  {H : Subgroup G} [H.FiniteIndex] {A : Rep k G} {A' : Rep k G'}

local instance mapped_finiteIndex (e : G ≃* G') : (H.map e.toMonoidHom).FiniteIndex :=
  (Subgroup.finiteIndex_iff).2 (by
    rw [Subgroup.index_map_equiv]
    exact Subgroup.index_ne_zero H)

local instance source_transversal_fintype (T : H.RightTransversal) : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right

local instance target_transversal_fintype (e : G ≃* G') (T : H.RightTransversal) :
    Fintype (T.mapMulEquiv e : Set G') :=
  @Fintype.ofFinite (T.mapMulEquiv e : Set G') (T.mapMulEquiv e).2.finite_right

/-- **The norm is natural under group-coordinate transport.** For
\(e:G\cong G\prime\), \(\phi:A\to e^*A\prime\), and \(x\in A\),
\(\phi(N_T^A(x))=N_{e(T)}^{A\prime}(\phi(x))\).

Source: derived here.
-/
theorem corestrictionZero_groupIso (e : G ≃* G')
    (φ : A ⟶ res e.toMonoidHom A') (T : H.RightTransversal) (x : A) :
    φ.hom (corestrictionZero A T x) =
      corestrictionZero A' (T.mapMulEquiv e) (φ.hom x) := by
  classical
  rw [corestrictionZero_apply, corestrictionZero_apply, map_sum]
  apply Fintype.sum_equiv (T.mapMulEquivRepEquiv e) _ _
  intro t
  rw [mapMulEquivRepEquiv_coe_apply, ← map_inv]
  exact hom_comm_apply φ _ _

/-- **One-cochain transfer is natural under the canonical subgroup image.**
Let \(e_H=e|_H:H\cong e(H)\). For \(c:H\to A\) and \(g\in G\),
\[
\phi(L_T^{1,A}(c)(g))=
L_{e(T)}^{1,A\prime}(\phi\circ c\circ e_H^{-1})(e(g)).
\]
The coefficient map need not be invertible.

Source: derived here.
-/
theorem corestrictionCochainOne_groupIso (e : G ≃* G')
    (φ : A ⟶ res e.toMonoidHom A') (T : H.RightTransversal)
    (f : H → A) (g : G) :
    φ.hom (corestrictionCochainOne A T f g) =
      corestrictionCochainOne A' (T.mapMulEquiv e)
        (fun h => φ.hom (f ((e.subgroupMap H).symm h))) (e g) := by
  classical
  rw [corestrictionCochainOne_apply, corestrictionCochainOne_apply, map_sum]
  apply Fintype.sum_equiv (T.mapMulEquivRepEquiv e) _ _
  intro t
  rw [mapMulEquiv_schreierFactor, MulEquiv.symm_apply_apply,
    mapMulEquivRepEquiv_coe_apply, ← map_inv]
  exact hom_comm_apply φ _ _

/-- **Two-cochain transfer preserves the two transported factors.**
For \(z:H\times H\to A\), both factors are relabeled by the same
canonical \(e_H^{-1}\), and
\[
\phi(L_T^{2,A}(z)(g_1,g_2))=
L_{e(T)}^{2,A\prime}(\phi\circ z\circ(e_H^{-1}\times e_H^{-1}))
(e(g_1),e(g_2)).
\]
The second factor uses the transported intermediate representative.

Source: derived here.
-/
theorem corestrictionCochainTwo_groupIso (e : G ≃* G')
    (φ : A ⟶ res e.toMonoidHom A') (T : H.RightTransversal)
    (f : H × H → A) (g₁ g₂ : G) :
    φ.hom (corestrictionCochainTwo A T f (g₁, g₂)) =
      corestrictionCochainTwo A' (T.mapMulEquiv e)
        (fun h => φ.hom (f ((e.subgroupMap H).symm h.1,
          (e.subgroupMap H).symm h.2))) (e g₁, e g₂) := by
  classical
  rw [corestrictionCochainTwo_apply, corestrictionCochainTwo_apply, map_sum]
  apply Fintype.sum_equiv (T.mapMulEquivRepEquiv e) _ _
  intro t
  rw [mapMulEquiv_schreierFactor, mapMulEquiv_schreierRep,
    mapMulEquiv_schreierFactor, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, mapMulEquivRepEquiv_coe_apply, ← map_inv]
  exact hom_comm_apply φ _ _

end groupCohomology
