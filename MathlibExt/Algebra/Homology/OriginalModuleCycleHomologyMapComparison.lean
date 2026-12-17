/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalModuleCycleMapNaturality

/-!
# Native homology agrees with actual original cycle-quotient maps

The original module-cycle map is the restriction of an actual cochain component.
Native cycle coordinates and original differential kernels commute with that
same map, by their actual inclusions into the original term. The original
cycle-boundary quotient map is therefore the native homology map conjugated by
the earned native module homology comparisons. No desired comparison square is
assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (n : ℤ)

/-- **Actual cycle coordinate square for an original cochain map.**

For \(f:K\to L\), native cycle coordinates satisfy
\(Z^n_{\mathrm{native}}(f)\,;\,e_L=e_K\,;\,Z^n(f)\),
where \(e_K,e_L\) are the actual native differential-kernel comparisons.

Source: derived here.
-/
theorem originalModuleCycleMap_native_cycles (f : K ⟶ L) :
    cyclesMap f n ≫ (L.sc n).moduleCatCyclesIso.hom =
      (K.sc n).moduleCatCyclesIso.hom ≫ ModuleCat.ofHom (originalModuleCycleMap n f) := by
  apply (cancel_mono (ModuleCat.ofHom (originalModuleCycles L n).subtype)).1
  rw [Category.assoc, (L.sc n).moduleCatCyclesIso_hom_i,
    cyclesMap_i, Category.assoc]
  have h : ModuleCat.ofHom (originalModuleCycleMap n f) ≫
      ModuleCat.ofHom (originalModuleCycles L n).subtype =
        ModuleCat.ofHom (originalModuleCycles K n).subtype ≫ f.f n := by
    apply ModuleCat.hom_ext
    ext z
    rfl
  rw [h, ← Category.assoc, (K.sc n).moduleCatCyclesIso_hom_i]

/-- **Actual native homology map agrees with the original cycle-boundary map.**

For the actual cochain arrow \(f\),
\(H^n(f)\,;\,h_L=h_K\,;\,H_Z^n(f)\),
with the native original cycle-boundary comparisons \(h_K,h_L\).

Source: derived here.
-/
theorem originalModuleCycleHomologyMap_native (f : K ⟶ L) :
    homologyMap f n ≫ (originalModuleCycleHomologyIso L n).hom =
      (originalModuleCycleHomologyIso K n).hom ≫
        ModuleCat.ofHom (originalModuleCycleHomologyMap n f) := by
  apply (cancel_epi (K.homologyπ n)).1
  rw [← Category.assoc, homologyπ_naturality, Category.assoc,
    originalModuleCycleHomologyIso_projection, ← Category.assoc,
    originalModuleCycleMap_native_cycles, Category.assoc]
  have h : ModuleCat.ofHom (originalModuleCycleMap n f) ≫
      ModuleCat.ofHom (originalModuleCycleHomologyProjection L n) =
        ModuleCat.ofHom (originalModuleCycleHomologyProjection K n) ≫
          ModuleCat.ofHom (originalModuleCycleHomologyMap n f) := by
    apply ModuleCat.hom_ext
    ext z
    rfl
  rw [h, ← Category.assoc, ← originalModuleCycleHomologyIso_projection]

/-- **Native homology map is the original quotient map in actual coordinates.**

The original cochain map satisfies
\(H^n(f)=h_K\,;\,H_Z^n(f)\,;\,h_L^{-1}\).

Source: derived here.
-/
theorem homologyMap_originalModuleCycleHomologyMap (f : K ⟶ L) :
    homologyMap f n = (originalModuleCycleHomologyIso K n).hom ≫
      ModuleCat.ofHom (originalModuleCycleHomologyMap n f) ≫
        (originalModuleCycleHomologyIso L n).inv := by
  apply (cancel_mono (originalModuleCycleHomologyIso L n).hom).1
  conv_rhs => rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact originalModuleCycleHomologyMap_native n f

end HomologicalComplex
