/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.MackeyCoefficientNaturalTransformation
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Whiskering

/-!
# **Mackey naturality for arbitrary coefficient diagrams**

The actual Mackey natural transformation restricts along any diagram
\(D:I\to\operatorname{Rep}_k(G)\). An arbitrary natural transformation
of coefficient diagrams commutes with it. Its double-coset representative
and finite-sum characteristics hold on the same natural transformations,
in every ordinary cohomological degree.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u v w
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

attribute [local instance] schreierOrbitTransversalFintype
  schreierOrbitQuotientFintype schreierOrbitFintype

/-- **Right-coset decisions in the actual corestriction maps are classical.**
For \(L\le X\), the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance classicalDiagramRightRel {X : Type u} [Group X]
    (L : Subgroup X) : DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The Mackey natural transformation depends only on its double coset.**
For \(HtK=HuK\), the actual coefficient natural transformations
\(\mathcal M_t^n\) and \(\mathcal M_u^n\) are equal.

Source: derived here.
-/
theorem schreierMackeyTermNatTrans_doubleCoset (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] (t u : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal)
    (U : (Subgroup.schreierStabilizer H K (u : G)).RightTransversal)
    (htu : DoubleCoset.mk H K (t : G) = DoubleCoset.mk H K (u : G)) (n : ℕ) :
    schreierMackeyTermNatTrans (H := H) (k := k) K (t : G) n =
      schreierMackeyTermNatTrans K (u : G) n := by
  apply NatTrans.ext'
  funext A
  rw [schreierMackeyTermNatTrans_app, schreierMackeyTermNatTrans_app,
    ← schreierStabilizerCounitTerm_cohomology_all A K (t : G) n,
    ← schreierStabilizerCounitTerm_cohomology_all A K (u : G) n,
    schreierStabilizerCounitTerm_doubleCoset K T t u S U htu]

/-- **The finite natural-transformation sum reads the full Mackey formula.**
For representatives \(r_\omega\) and stabilizer transversals \(S_\omega\),
\((\sum_\omega\mathcal M_{r_\omega}^n)_A
=\operatorname{cor}_H^G;\operatorname{res}_K^G\).

Source: derived here.
-/
theorem sum_schreierMackeyTermNatTrans_app (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (r : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G) → (T : Set G))
    (hr : ∀ ω, Quotient.mk'' (r ω) = ω)
    (S : ∀ ω, (Subgroup.schreierStabilizer H K (r ω : G)).RightTransversal)
    (n : ℕ) (A : Rep.{u} k G) :
    (∑ ω, schreierMackeyTermNatTrans (H := H) (k := k) K (r ω : G) n).app A =
      cor H A n ≫ map K.subtype (𝟙 (res K.subtype A)) n := by
  classical
  letI : Fintype (T : Set G) := @Fintype.ofFinite (T : Set G) T.2.finite_right
  letI : Fintype (MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) := Fintype.ofFinite _
  rw [NatTrans.app_sum]
  simp only [schreierMackeyTermNatTrans_app]
  exact (schreierMackey_all A K T r hr S n).symm

/-- **An arbitrary coefficient-diagram transformation commutes with Mackey.**
For \(\eta:D\to E\), the actual square is
\(H^n_H(\eta);E^*(\mathcal M_t^n)
=D^*(\mathcal M_t^n);H^n_K(\eta)\).

Source: derived here.
-/
theorem schreierMackeyTermNatTrans_diagram {I : Type v} [Category.{w} I]
    {D E : I ⥤ Rep.{u} k G} (η : D ⟶ E) (K : Subgroup G) [H.FiniteIndex]
    (t : G) (n : ℕ) :
    whiskerRight η (resFunctor H.subtype ⋙ functor k H n) ≫
        whiskerLeft E (schreierMackeyTermNatTrans (H := H) K t n) =
      whiskerLeft D (schreierMackeyTermNatTrans K t n) ≫
        whiskerRight η (resFunctor K.subtype ⋙ functor k K n) :=
  (whiskerLeft_comp_whiskerRight η (schreierMackeyTermNatTrans K t n)).symm

/-- **The arbitrary diagram square uses the original coefficient component.**
At \(i\in I\), both routes through \(\eta_i:D_i\to E_i\) are the actual
Mackey coefficient maps at \(D_i,E_i\).

Source: derived here.
-/
theorem schreierMackeyTermNatTrans_diagram_app {I : Type v} [Category.{w} I]
    {D E : I ⥤ Rep.{u} k G} (η : D ⟶ E) (K : Subgroup G) [H.FiniteIndex]
    (t : G) (n : ℕ) (i : I) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map (η.app i)) n ≫
        (schreierMackeyTermNatTrans (H := H) K t n).app (E.obj i) =
      (schreierMackeyTermNatTrans K t n).app (D.obj i) ≫
        map (MonoidHom.id K) ((resFunctor K.subtype).map (η.app i)) n :=
  schreierMackeyTerm_coefficient_naturality (η.app i) K t n

end groupCohomology
