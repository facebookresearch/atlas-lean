/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleOriginalCycleBoundaryData

/-!
# Original module-cycle maps and quotient naturality

An actual cochain map sends the kernel of the original outgoing differential
to the corresponding kernel in its target. The restriction retains the actual
term map. Identities, composition, boundaries and the original homology quotient
are computed from those same components. No replacement cycles or expected
homology comparison is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    {K L M : CochainComplex (ModuleCat.{u} R) ℤ} (n : ℤ)

/-- **Actual map on the original cycle kernels.**

For \(f:K\to L\), restrict the actual component \(f^n\) to
\(\ker d_K^n\to\ker d_L^n\), using its original cochain square.

Source: derived here.
-/
def originalModuleCycleMap (f : K ⟶ L) :
    originalModuleCycles K n →ₗ[R] originalModuleCycles L n :=
  ((f.f n).hom.comp (originalModuleCycles K n).subtype).codRestrict _ (by
    intro z
    rw [LinearMap.mem_ker]
    have h := congrArg
      (fun a : K.X n ⟶ L.X ((ComplexShape.up ℤ).next n) => a.hom z.val)
      (f.comm n ((ComplexShape.up ℤ).next n))
    change L.dFrom n (f.f n z.val) = f.f ((ComplexShape.up ℤ).next n) (K.dFrom n z.val) at h
    rw [h, z.property]
    simp)

/-- **Original cycle map retains the actual component value.**

For \(z\in\ker d_K^n\), the underlying value is exactly \(f^n(z)\).

Source: derived here.
-/
@[simp]
theorem originalModuleCycleMap_val (f : K ⟶ L) (z : originalModuleCycles K n) :
    (originalModuleCycleMap n f z : L.X n) = f.f n z.val := rfl

/-- **Original cycle maps preserve identity.**

The restriction of \(1_K^n\) is the identity of the original cycle module.

Source: derived here.
-/
theorem originalModuleCycleMap_id :
    originalModuleCycleMap n (𝟙 K) = LinearMap.id := by
  ext z
  rfl

/-- **Original cycle maps preserve diagram-order composition.**

For actual \(f:K\to L\), \(g:L\to M\),
\(Z^n(f\,;\,g)=Z^n(g)\circ Z^n(f)\).

Source: derived here.
-/
theorem originalModuleCycleMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    originalModuleCycleMap n (f ≫ g) =
      (originalModuleCycleMap n g).comp (originalModuleCycleMap n f) := by
  ext z
  rfl

/-- **Equal original cochain maps have equal cycle restrictions.**

An equality \(f=g\) of actual cochain maps gives \(Z^n(f)=Z^n(g)\).

Source: derived here.
-/
theorem originalModuleCycleMap_congr {f g : K ⟶ L} (h : f = g) :
    originalModuleCycleMap n f = originalModuleCycleMap n g := by rw [h]

/-- **Original cochain maps carry original boundary classes to boundaries.**

For the actual boundary submodules, \(Z^n(f)(B^nK)\subseteq B^nL\).

Source: derived here.
-/
theorem originalModuleCycleMap_boundary (f : K ⟶ L) :
    originalModuleBoundaryClasses K n ≤
      (originalModuleBoundaryClasses L n).comap (originalModuleCycleMap n f) := by
  intro z hz
  change (z : K.X n) ∈ LinearMap.range (K.dTo n).hom at hz
  obtain ⟨y, hy⟩ := hz
  change (originalModuleCycleMap n f z : L.X n) ∈ LinearMap.range (L.dTo n).hom
  refine ⟨f.f ((ComplexShape.up ℤ).prev n) y, ?_⟩
  have h := congrArg
    (fun a : K.X ((ComplexShape.up ℤ).prev n) ⟶ L.X n => a.hom y)
    (f.comm ((ComplexShape.up ℤ).prev n) n)
  change L.dTo n (f.f ((ComplexShape.up ℤ).prev n) y) = f.f n (K.dTo n y) at h
  exact h.trans (congrArg (fun x => f.f n x) hy)

/-- **Actual map of original cycle-boundary quotients.**

Use the native quotient map induced by the actual cycle restriction
\(Z^n(f):Z^nK\to Z^nL\).

Source: derived here.
-/
def originalModuleCycleHomologyMap (f : K ⟶ L) :
    originalModuleCycleHomology K n →ₗ[R] originalModuleCycleHomology L n :=
  Submodule.mapQ (originalModuleBoundaryClasses K n) (originalModuleBoundaryClasses L n)
    (originalModuleCycleMap n f) (originalModuleCycleMap_boundary n f)

/-- **Original quotient map retains the actual cycle representative.**

The class \([z]\) is sent to the class \([f^n(z)]\) of the original target cycle.

Source: derived here.
-/
@[simp]
theorem originalModuleCycleHomologyMap_mk (f : K ⟶ L) (z : originalModuleCycles K n) :
    originalModuleCycleHomologyMap n f (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (originalModuleCycleMap n f z) := rfl

/-- **Original cycle-quotient maps preserve identity.**

The actual quotient map induced by \(1_K\) is the original homology identity.

Source: derived here.
-/
theorem originalModuleCycleHomologyMap_id :
    originalModuleCycleHomologyMap n (𝟙 K) = LinearMap.id := by
  ext z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective z
  rfl

/-- **Original cycle-quotient maps preserve diagram-order composition.**

The actual maps satisfy \(H_Z^n(f\,;\,g)=H_Z^n(g)\circ H_Z^n(f)\).

Source: derived here.
-/
theorem originalModuleCycleHomologyMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    originalModuleCycleHomologyMap n (f ≫ g) =
      (originalModuleCycleHomologyMap n g).comp (originalModuleCycleHomologyMap n f) := by
  ext z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective z
  rfl

end HomologicalComplex
