/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingCochain
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Original cochain B readout and the native connecting class

The actual shifted connecting morphism is built from the original
degree-one cocycle. Its component, read through the native degree chart,
is the original graded head-lift differential followed by the original
tail retraction. On quotient cycles, this is the same lift used by the
native connecting map of the earned column short exact sequence.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "A" => S.X₁
local notation "Q" => S.X₃

/-- **Original degree-chart readout of the shifted connecting morphism.**

For original mixed cochains over an Abelian category with countable
products, let $S_p=(A\to M\to Q)$ and let $B:Q\to A[1]$ be the actual
native shifted connecting morphism. Its component satisfies
$e_i B^i=r_{i+1}d_M^is_i$, where $e_i:A[1]^i\cong A^{i+1}$ is the native chart.

Source: derived here. -/
theorem originalConnectingMorphism_component (i : ℤ) :
    B.f i ≫ (A.shiftFunctorObjXIso 1 i (i + 1) (by omega)).hom =
      originalConnectingComponent K p ε hc hs i := by
  have h := Cocycle.equivHomShift.apply_symm_apply (originalConnectingCocycle K p ε hc hs)
  have hv := Cochain.congr_v (congrArg (fun z : Cocycle Q A 1 => (z : Cochain Q A 1)) h)
    i (i + 1) rfl
  simpa only [originalConnectingMorphism, Cocycle.equivHomShift_apply,
    Cochain.rightUnshift_v, Cochain.ofHom_v, originalConnectingCocycle,
    originalConnectingCochain, Cochain.mk_v, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.comp_id] using hv

/-- **Original connecting component on the original quotient lift.**

For the actual completed column sequence $S_p=(A\to M\to Q)$ and
$x:X\to Q^i$, the original connecting component is exactly the original
tail lift: $B_i x=\beta(x)=r_{i+1}d_M^is_i x$.

Source: derived here. -/
theorem originalConnectingComponent_boundaryLift (i : ℤ) {X : C} (x : X ⟶ Q.X i) :
    x ≫ originalConnectingComponent K p ε hc hs i =
      negativeColumnBoundaryLift K p ε hc hs i x := by
  simp only [originalConnectingComponent, negativeColumnBoundaryLift,
    negativeColumnHeadLift, Category.assoc]

/-- **Original cochain B formula on a quotient cycle.**

For the actual completed column sequence $S_p=(A\to M\to Q)$ and
a quotient cycle $x:X\to Q^i$, the shifted morphism $B:Q\to A[1]$
has original degree readout $e_i B^ix=\beta(x)$. The actual connecting
class is therefore represented by the original cochain B component.

Source: derived here. -/
theorem originalConnectingMorphism_boundaryLift (i : ℤ) {X : C} (x : X ⟶ Q.X i) :
    x ≫ B.f i ≫ (A.shiftFunctorObjXIso 1 i (i + 1) (by omega)).hom =
      negativeColumnBoundaryLift K p ε hc hs i x := by
  rw [originalConnectingMorphism_component, originalConnectingComponent_boundaryLift]

/-- **Native connecting class through the actual original cochain B readout.**

For the original sequence $S_p$ and a quotient cycle $x:X\to Q^i$,
let $z(x)$ be its canonical cycle lift. The actual native connecting map
satisfies $\delta[z(x)]=[e_iB^ix]$, with the original shifted B morphism
and its native degree chart, rather than a supplied comparison map.

Source: derived here. -/
theorem originalConnectingMorphism_connectingClass (i : ℤ) {X : C} (x : X ⟶ Q.X i)
    (hx : x ≫ Q.d i (i + 1) = 0) :
    Q.liftCycles x (i + 1) ((ComplexShape.up ℤ).next_eq'
        (ComplexShape.up_mk i (i + 1) rfl)) hx ≫ Q.homologyπ i ≫
        negativeColumnConnecting K p ε hc hs i (i + 1) rfl =
      A.liftCycles
        (x ≫ B.f i ≫ (A.shiftFunctorObjXIso 1 i (i + 1) (by omega)).hom) (i + 2)
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (i + 1) (i + 2) (by omega)))
        (by
          rw [originalConnectingMorphism_boundaryLift]
          exact negativeColumnBoundaryLift_cycle K p ε hc hs i x hx) ≫
        A.homologyπ (i + 1) := by
  simpa only [originalConnectingMorphism_boundaryLift] using
    negativeColumnConnecting_eq_lift K p ε hc hs i x hx

/-- **Actual shifted-B homology reader on original quotient cycles.**

For the original completed column sequence $S_p=(A\to M\to Q)$ and
a quotient cycle $x:X\to Q^i$, the actual shifted B morphism satisfies
$e_H^i H^i(B)[x]=\delta_p^{i,i+1}[x]$, where
$e_H^i:H^i(A[1])\cong H^{i+1}(A)$ is the native homology-shift reader.

Source: derived here. -/
theorem originalConnectingMorphism_homologyClass (i : ℤ) {X : C} (x : X ⟶ Q.X i)
    (hx : x ≫ Q.d i (i + 1) = 0) :
    Q.liftCycles x (i + 1) ((ComplexShape.up ℤ).next_eq'
        (ComplexShape.up_mk i (i + 1) rfl)) hx ≫ Q.homologyπ i ≫
        HomologicalComplex.homologyMap B i ≫
        ((CochainComplex.ShiftSequence.shiftIso C 1 i (i + 1) (by omega)).app A).hom =
      Q.liftCycles x (i + 1) ((ComplexShape.up ℤ).next_eq'
        (ComplexShape.up_mk i (i + 1) rfl)) hx ≫ Q.homologyπ i ≫
        negativeColumnConnecting K p ε hc hs i (i + 1) rfl := by
  let hn : (ComplexShape.up ℤ).next i = i + 1 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk i (i + 1) rfl)
  have hcycle : (x ≫ B.f i) ≫
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj A).d i (i + 1) = 0 := by
    rw [Category.assoc, B.comm, ← Category.assoc, hx, CategoryTheory.Limits.zero_comp]
  have hshift := CochainComplex.liftCycles_shift_homologyπ A
    (x ≫ B.f i) (i + 1) hn hcycle (i + 1) (by omega) (i + 2)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (i + 1) (i + 2) (by omega)))
  have hread := congrArg
    (fun f => f ≫ ((CochainComplex.ShiftSequence.shiftIso C 1 i (i + 1) (by omega)).app A).hom)
    hshift
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  rw [hread]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (originalConnectingMorphism_connectingClass K p ε hc hs i x hx).symm

/-- **Identification of the original shifted-B homology map with native connecting.**

For the actual column sequence $S_p=(A\to M\to Q)$, the original
shifted cochain morphism $B:Q\to A[1]$ satisfies
$e_H^iH^i(B)=\delta_p^{i,i+1}$ in every integer degree. The equality
follows from its original cycle reader and the canonical homology epimorphism.

Source: derived here. -/
theorem originalConnectingMorphism_homologyMap (i : ℤ) :
    HomologicalComplex.homologyMap B i ≫
        ((CochainComplex.ShiftSequence.shiftIso C 1 i (i + 1) (by omega)).app A).hom =
      negativeColumnConnecting K p ε hc hs i (i + 1) rfl := by
  apply (cancel_epi (Q.homologyπ i)).1
  have hcycles : Q.liftCycles (Q.iCycles i) (i + 1)
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk i (i + 1) rfl))
      (Q.iCycles_d i (i + 1)) = 𝟙 _ := by
    apply (cancel_mono (Q.iCycles i)).1
    rw [HomologicalComplex.liftCycles_i, Category.id_comp]
  have h := originalConnectingMorphism_homologyClass K p ε hc hs i (Q.iCycles i)
    (Q.iCycles_d i (i + 1))
  simpa only [hcycles, Category.id_comp] using h

end CochainComplex.NegativeCyclic
