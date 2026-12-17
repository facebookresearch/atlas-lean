/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalCycleHomologyImageFiltration
public import MathlibExt.Algebra.Homology.OriginalWindowSystemComposition

/-!
# Original window-boundary quotients and coefficient-natural cut squares

The original projection and bond cochain maps induce the actual cycle-boundary
quotient maps. An actual morphism of window systems makes these original
homology cuts natural, first on cycle representatives and then on the actual
quotients. Each statement follows from the original cochain square and the
computed original quotient-map composition law. No limiting or graded target is
assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    {T T' : CochainComplex (ModuleCat.{u} R) ℤ}
    {W W' : ℕ → CochainComplex (ModuleCat.{u} R) ℤ}
    (q : ∀ r, T ⟶ W r) (q' : ∀ r, T' ⟶ W' r)
    (bond : ∀ r, W (r + 1) ⟶ W r) (bond' : ∀ r, W' (r + 1) ⟶ W' r)
    (n : ℤ)

/-- **Original homology cut of a supplied window projection.**

The actual map is \(H_Z^n(q_r)\), induced by the original total-to-window
cochain projection and its original cycle/boundary values.

Source: derived here.
-/
abbrev originalWindowCycleHomologyCut (r : ℕ) :
    originalModuleCycleHomology T n →ₗ[R] originalModuleCycleHomology (W r) n :=
  originalModuleCycleHomologyMap n (q r)

/-- **Original homology bond of a supplied window restriction.**

The actual map is \(H_Z^n(b_r)\) on original finite-window cycle-boundary quotients.

Source: derived here.
-/
abbrev originalWindowCycleHomologyBond (r : ℕ) :
    originalModuleCycleHomology (W (r + 1)) n →ₗ[R] originalModuleCycleHomology (W r) n :=
  originalModuleCycleHomologyMap n (bond r)

/-- **Actual original quotient-cut naturality square.**

For an actual system morphism, the original cycle-boundary maps satisfy
\(H_Z^n(g_r)H_Z^n(q_r)=H_Z^n(q'_r)H_Z^n(f)\), in linear-map order.

Source: derived here.
-/
theorem originalWindowCycleHomologyCut_naturality
    (f : OriginalWindowSystemHom q q' bond bond') (r : ℕ) :
    (originalModuleCycleHomologyMap n (f.window r)).comp (originalWindowCycleHomologyCut q n r) =
      (originalWindowCycleHomologyCut q' n r).comp (originalModuleCycleHomologyMap n f.total) := by
  rw [← originalModuleCycleHomologyMap_comp, ← originalModuleCycleHomologyMap_comp,
    f.projection_comm]

/-- **Actual original quotient-bond naturality square.**

The actual original cycle-boundary maps satisfy
\(H_Z^n(g_r)H_Z^n(b_r)=H_Z^n(b'_r)H_Z^n(g_{r+1})\).

Source: derived here.
-/
theorem originalWindowCycleHomologyBond_naturality
    (f : OriginalWindowSystemHom q q' bond bond') (r : ℕ) :
    (originalModuleCycleHomologyMap n (f.window r)).comp
      (originalWindowCycleHomologyBond bond n r) =
        (originalWindowCycleHomologyBond bond' n r).comp
          (originalModuleCycleHomologyMap n (f.window (r + 1))) := by
  rw [← originalModuleCycleHomologyMap_comp, ← originalModuleCycleHomologyMap_comp, f.bond_comm]

/-- **Actual original quotient cut agrees with native homology.**

For each supplied original projection, native \(H^n(q_r)\) and the actual
cycle-boundary quotient cut commute with the earned original homology charts.

Source: derived here.
-/
theorem originalWindowCycleHomologyCut_native (r : ℕ) :
    homologyMap (q r) n ≫ (originalModuleCycleHomologyIso (W r) n).hom =
      (originalModuleCycleHomologyIso T n).hom ≫
        ModuleCat.ofHom (originalWindowCycleHomologyCut q n r) :=
  originalModuleCycleHomologyMap_native n (q r)

/-- **Compatible original quotient families map through actual system morphisms.**

A compatible original homology family \(x_r\) maps to the compatible target
family \(H_Z^n(g_r)x_r\), retaining all original quotient cuts.

Source: derived here.
-/
theorem originalWindowCycleHomologyFamily_naturality
    (f : OriginalWindowSystemHom q q' bond bond')
    (x : ∀ r, originalModuleCycleHomology (W r) n)
    (hx : ∀ r, originalWindowCycleHomologyBond bond n r (x (r + 1)) = x r) :
    ∀ r, originalWindowCycleHomologyBond bond' n r
      (originalModuleCycleHomologyMap n (f.window (r + 1)) (x (r + 1))) =
        originalModuleCycleHomologyMap n (f.window r) (x r) := by
  intro r
  have h := congrArg (fun a => a (x (r + 1)))
    (originalWindowCycleHomologyBond_naturality q q' bond bond' n f r)
  change originalModuleCycleHomologyMap n (f.window r)
    (originalWindowCycleHomologyBond bond n r (x (r + 1))) = _ at h
  rw [hx r] at h
  exact h.symm

end HomologicalComplex
