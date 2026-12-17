/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ModuleOriginalCycleBoundaryData
import Mathlib.Tactic

/-!
# Correcting original cycle representatives by lifted boundary primitives

For a cochain map $\varphi:L\to K$ and original cycles $y\in Z^nL$ and
$x\in Z^nK$, suppose the original difference $\varphi^n(y)-x$ is an incoming
boundary $d_K(t)$. If the actual component $\varphi^{n-1}$ lifts that primitive
$t$, choose a lift $v$ and replace $y$ by $y-d_L(v)$. The native cochain square
makes its image exactly $x$. The correction is an original boundary, so the
original homology class of $y$ is unchanged.

Equality of original cycle-quotient classes is equivalent to an explicit
incoming-boundary difference. Thus the input condition is finite-stage
representative data and primitive lifting, not a compatible-family or comparison
isomorphism assumption.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

variable {R : Type*} [Ring R]
  (K L : CochainComplex (ModuleCat R) ℤ) (n : ℤ)

/-- **Original equal classes have an actual incoming-boundary difference.**
For the original cycles $z,x$ of $K$, equality in their native cycle quotient
is equivalent to $z-x=d_K(t)$ for an original degree-$n-1$ term $t$.

Source: derived here. -/
lemma originalCycleClasses_eq_iff_boundaryDifference
    (z x : originalModuleCycles K n) :
    originalModuleCycleHomologyProjection K n z =
        originalModuleCycleHomologyProjection K n x ↔
      ∃ t : K.X ((ComplexShape.up ℤ).prev n), K.dTo n t = z.val - x.val := by
  constructor
  · intro h
    have h0 : originalModuleCycleHomologyProjection K n (z - x) = 0 := by
      rw [map_sub, h, sub_self]
    obtain ⟨t, ht⟩ := (originalModuleCycleHomologyProjection_eq_zero K n (z - x)).1 h0
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    have h0 : originalModuleCycleHomologyProjection K n (z - x) = 0 :=
      (originalModuleCycleHomologyProjection_eq_zero K n (z - x)).2 ⟨t, ht⟩
    exact sub_eq_zero.mp (by simpa only [map_sub] using h0)

/-- **Lifted original boundary primitives correct representatives.** Let
$\varphi:L\to K$ be the actual cochain map. An incoming primitive for
$\varphi^n(y)-x$ lifts through its actual degree-$n-1$ component; subtracting
the lifted differential gives an original cycle $y'$ with $\varphi^n(y')=x$
and exactly the same original cycle-quotient class as $y$.

Source: derived here. -/
lemma originalCycleRepresentative_correct_of_primitiveLift
    (φ : L ⟶ K) (x : originalModuleCycles K n) (y : originalModuleCycles L n)
    (t : K.X ((ComplexShape.up ℤ).prev n))
    (hboundary : (φ.f n) y.val - x.val = K.dTo n t)
    (hlift : Function.Surjective (φ.f ((ComplexShape.up ℤ).prev n))) :
    ∃ y' : originalModuleCycles L n,
      (φ.f n) y'.val = x.val ∧
        originalModuleCycleHomologyProjection L n y' =
          originalModuleCycleHomologyProjection L n y := by
  obtain ⟨v, hv⟩ := hlift t
  let dv : originalModuleCycles L n := (L.sc n).moduleCatToCycles v
  have hdv : originalModuleCycleHomologyProjection L n dv = 0 :=
    (originalModuleCycleHomologyProjection_eq_zero L n dv).2 ⟨v, rfl⟩
  have hmap : (φ.f n) (L.dTo n v) = K.dTo n t := by
    have h := congrArg
      (fun f : L.X ((ComplexShape.up ℤ).prev n) ⟶ K.X n => f.hom v)
      (φ.comm ((ComplexShape.up ℤ).prev n) n)
    change K.dTo n ((φ.f ((ComplexShape.up ℤ).prev n)) v) =
      (φ.f n) (L.dTo n v) at h
    rw [hv] at h
    exact h.symm
  refine ⟨y - dv, ?_, ?_⟩
  · change (φ.f n) (y.val - L.dTo n v) = x.val
    rw [map_sub, hmap, ← hboundary]
    abel
  · change originalModuleCycleHomologyProjection L n (y - dv) =
      originalModuleCycleHomologyProjection L n y
    rw [map_sub, hdv, sub_zero]

/-- **An explicit original boundary difference gives an exact representative.**
If a finite-stage cycle difference belongs to the original incoming boundary
submodule and the original incoming-term component is surjective, one can
correct the larger cycle without changing its original homology class.

Source: derived here. -/
lemma originalCycleRepresentative_correct_of_boundaryDifference
    (φ : L ⟶ K) (x : originalModuleCycles K n) (y : originalModuleCycles L n)
    (hboundary : (φ.f n) y.val - x.val ∈ originalModuleBoundaries K n)
    (hlift : Function.Surjective (φ.f ((ComplexShape.up ℤ).prev n))) :
    ∃ y' : originalModuleCycles L n,
      (φ.f n) y'.val = x.val ∧
        originalModuleCycleHomologyProjection L n y' =
          originalModuleCycleHomologyProjection L n y := by
  obtain ⟨t, ht⟩ := hboundary
  exact originalCycleRepresentative_correct_of_primitiveLift K L n φ x y t ht.symm hlift

end HomologicalComplex
