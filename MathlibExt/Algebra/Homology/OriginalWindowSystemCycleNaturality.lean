/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalModuleCycleMapNaturality

/-!
# Morphisms of original cochain window systems and actual cycle cuts

All total complexes, window complexes, projections and bonding maps are supplied
as actual ordinary cochain data. A system morphism has an actual total cochain
map, actual window cochain maps and the two commuting squares. Restricting those
same maps to original cycle kernels gives natural cut and bonding diagrams.
No assembly, cycle lift or target isomorphism is assumed by this construction.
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

/-- **Actual morphism of original cochain window systems.**

The data \(f:T\to T'\), \(g_r:W_r\to W'_r\) satisfy the actual
projection square \(q_r\,;\,g_r=f\,;\,q'_r\) and bonding square
\(b_r\,;\,g_r=g_{r+1}\,;\,b'_r\).

Source: derived here.
-/
structure OriginalWindowSystemHom where
  total : T ⟶ T'
  window : ∀ r, W r ⟶ W' r
  projection_comm : ∀ r, q r ≫ window r = total ≫ q' r
  bond_comm : ∀ r, bond r ≫ window r = window (r + 1) ≫ bond' r

variable (n : ℤ)

/-- **Actual original cycle cut of a supplied projection.**

The cut is the original cycle restriction \(Z^n(q_r)\), with actual
underlying value \(q_r^n(z)\).

Source: derived here.
-/
abbrev originalWindowCycleCut (r : ℕ) :
    originalModuleCycles T n →ₗ[R] originalModuleCycles (W r) n :=
  originalModuleCycleMap n (q r)

/-- **Actual original window-cycle bonding map.**

The bond is the original cycle restriction \(Z^n(b_r)\).

Source: derived here.
-/
abbrev originalWindowCycleBondMap (r : ℕ) :
    originalModuleCycles (W (r + 1)) n →ₗ[R] originalModuleCycles (W r) n :=
  originalModuleCycleMap n (bond r)

/-- **Original total-cycle cut square.**

For an actual system morphism, the original cycle maps satisfy
\(Z^n(g_r)Z^n(q_r)=Z^n(q'_r)Z^n(f)\), in linear-map composition order.

Source: derived here.
-/
theorem originalWindowSystemHom_cycleCut_naturality
    (f : OriginalWindowSystemHom q q' bond bond') (r : ℕ) :
    (originalModuleCycleMap n (f.window r)).comp (originalWindowCycleCut q n r) =
      (originalWindowCycleCut q' n r).comp (originalModuleCycleMap n f.total) := by
  rw [← originalModuleCycleMap_comp, ← originalModuleCycleMap_comp, f.projection_comm]

/-- **Original window-cycle bond square.**

The original restrictions satisfy
\(Z^n(g_r)Z^n(b_r)=Z^n(b'_r)Z^n(g_{r+1})\).

Source: derived here.
-/
theorem originalWindowSystemHom_cycleBond_naturality
    (f : OriginalWindowSystemHom q q' bond bond') (r : ℕ) :
    (originalModuleCycleMap n (f.window r)).comp (originalWindowCycleBondMap bond n r) =
      (originalWindowCycleBondMap bond' n r).comp
        (originalModuleCycleMap n (f.window (r + 1))) := by
  rw [← originalModuleCycleMap_comp, ← originalModuleCycleMap_comp, f.bond_comm]

/-- **Compatible original cycle families map to compatible original cycle families.**

For \(b_rw_{r+1}=w_r\), the actual family \(Z^n(g_r)(w_r)\) satisfies
\(b'_rZ^n(g_{r+1})(w_{r+1})=Z^n(g_r)(w_r)\).

Source: derived here.
-/
theorem originalWindowSystemHom_compatible_cycles
    (f : OriginalWindowSystemHom q q' bond bond')
    (w : ∀ r, originalModuleCycles (W r) n)
    (hw : ∀ r, originalWindowCycleBondMap bond n r (w (r + 1)) = w r) :
    ∀ r, originalWindowCycleBondMap bond' n r
      (originalModuleCycleMap n (f.window (r + 1)) (w (r + 1))) =
        originalModuleCycleMap n (f.window r) (w r) := by
  intro r
  have h := congrArg (fun a => a (w (r + 1)))
    (originalWindowSystemHom_cycleBond_naturality q q' bond bond' n f r)
  change originalModuleCycleMap n (f.window r)
    (originalWindowCycleBondMap bond n r (w (r + 1))) = _ at h
  rw [hw r] at h
  exact h.symm

/-- **An actual original cycle lift maps to the actual target lift.**

If \(q_r(z)=w_r\) in the original cycle kernels, then
\(q'_r(Z^n(f)z)=Z^n(g_r)w_r\) for every actual window.

Source: derived here.
-/
theorem originalWindowSystemHom_maps_cycle_lift
    (f : OriginalWindowSystemHom q q' bond bond')
    (z : originalModuleCycles T n) (w : ∀ r, originalModuleCycles (W r) n)
    (hz : ∀ r, originalWindowCycleCut q n r z = w r) :
    ∀ r, originalWindowCycleCut q' n r (originalModuleCycleMap n f.total z) =
      originalModuleCycleMap n (f.window r) (w r) := by
  intro r
  have h := congrArg (fun a => a z)
    (originalWindowSystemHom_cycleCut_naturality q q' bond bond' n f r)
  change originalModuleCycleMap n (f.window r) (originalWindowCycleCut q n r z) = _ at h
  rw [hz r] at h
  exact h.symm

end HomologicalComplex
