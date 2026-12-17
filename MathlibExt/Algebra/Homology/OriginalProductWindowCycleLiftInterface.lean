/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ModuleOriginalCycleBoundaryData
public import MathlibExt.Algebra.Homology.ProductTotalTailWindowHomologyComparison

/-!
# Actual original product-window cycles and total projections

Use the original integer double complex $M$ with negative resolution support,
its actual product total, the native original tail at $p$, and the existing
finite windows $[p,p+r+1)$. On module coefficients their cycle modules are the
kernels of the original differentials. The existing tail-to-window cochain maps
restrict to actual maps on those cycle kernels. These are the concrete cut maps
appearing in a representative-lifting condition; no lift or infinity comparison
is assumed by their construction.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace HomologicalComplex₂

variable {R : Type*} [Ring R]
  (M : HomologicalComplex₂ (ModuleCat R)ᵒᵖ (.down ℤ) (.down ℤ))
  [M.HasTotal (.down ℤ)]
  (hneg : ∀ i q : ℤ, q < 0 → IsZero ((M.X i).X q))
  (p : ℕ) (n : ℤ)

local notation "T" => (productTotalNativeTailFunctor M hneg).obj (p : ℤ)
local notation "W" r => (productTotalWindowComplexFunctor M hneg p).obj (r : OrderDual ℕ)
local notation "Z" => HomologicalComplex.originalModuleCycles T n

/-- **Actual finite-window cycle module.** In depth $r$, use the kernel of the
actual original window differential at degree $n$.

Source: derived here. -/
abbrev originalWindowModuleCycles (r : ℕ) :=
  HomologicalComplex.originalModuleCycles (W r) n

/-- **Actual total-to-window cycle projection.** The original cochain projection
sends original total cycles to original finite-window cycles, by its native
commutation equation with the actual differentials.

Source: derived here. -/
def originalTailToWindowCycleCut (r : ℕ) : Z →ₗ[R] originalWindowModuleCycles M hneg p n r :=
  (((productTotalTailWindowProjection M hneg p (r : OrderDual ℕ)).f n).hom.comp
    Z.subtype).codRestrict
    (HomologicalComplex.originalModuleCycles (W r) n) (by
      intro z
      rw [LinearMap.mem_ker]
      let φ := productTotalTailWindowProjection M hneg p (r : OrderDual ℕ)
      have h := congrArg (fun f : T.X n ⟶ (W r).X ((ComplexShape.up ℤ).next n) => f.hom z.val)
        (φ.comm n ((ComplexShape.up ℤ).next n))
      change (W r).dFrom n (φ.f n z.val) = 0
      change (W r).dFrom n (φ.f n z.val) = φ.f ((ComplexShape.up ℤ).next n) (T.dFrom n z.val) at h
      rw [h, z.property]
      simp)

/-- **The cut map retains the actual original cochain coordinate.** On an
original total cycle $z$, the underlying finite-window value is the degree-$n$
component of the existing original tail-to-window projection.

Source: derived here. -/
@[simp]
lemma originalTailToWindowCycleCut_val (r : ℕ) (z : Z) :
    (originalTailToWindowCycleCut M hneg p n r z : (W r).X n) =
      (productTotalTailWindowProjection M hneg p (r : OrderDual ℕ)).f n z.val := rfl

/-- **Actual original tail boundaries.** These are the range of the original
preceding differential inside the tail cycle module, obtained from the same
native cochain complex.

Source: derived here. -/
abbrev originalTailModuleBoundaryClasses : Submodule R Z :=
  HomologicalComplex.originalModuleBoundaryClasses T n

/-- **The actual original tail homology quotient.** The native cycle/boundary
construction retains the original cochain tail and its actual quotient maps.

Source: derived here. -/
abbrev originalTailCycleHomology := HomologicalComplex.originalModuleCycleHomology T n

/-- **Identification with the actual native tail homology.** The existing
module homology adapter compares the concrete original cycle quotient with
native homology of the same original tail complex.

Source: derived here. -/
def originalTailCycleHomologyIso :
    T.homology n ≅ ModuleCat.of R (originalTailCycleHomology M hneg p n) :=
  HomologicalComplex.originalModuleCycleHomologyIso T n

/-- **Actual finite-window cycle bonding map.** The original interval map from
window depth $r+1$ to depth $r$ preserves cycles by its native cochain commutation
square. It retains the original finite-window objects and differentials.

Source: derived here. -/
def originalWindowCycleBond (r : ℕ) :
    originalWindowModuleCycles M hneg p n (r + 1) →ₗ[R] originalWindowModuleCycles M hneg p n r :=
      by
  let f : (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ) := homOfLE (by omega)
  let φ := (productTotalWindowComplexFunctor M hneg p).map f
  exact (φ.f n).hom.comp (HomologicalComplex.originalModuleCycles (W (r + 1)) n).subtype
    |>.codRestrict
    (HomologicalComplex.originalModuleCycles (W r) n) (by
      intro z
      rw [LinearMap.mem_ker]
      have h := congrArg
        (fun h : (W (r + 1)).X n ⟶ (W r).X ((ComplexShape.up ℤ).next n) => h.hom z.val)
        (φ.comm n ((ComplexShape.up ℤ).next n))
      change (W r).dFrom n (φ.f n z.val) = 0
      change (W r).dFrom n (φ.f n z.val) =
        φ.f ((ComplexShape.up ℤ).next n) ((W (r + 1)).dFrom n z.val) at h
      rw [h, z.property]
      simp)

/-- **Actual leading cycle projection.** The original finite window projects to
its original leading one-column band. Its component sends original window cycles
to leading cycles by the same native cochain commutation equation.

Source: derived here. -/
def originalWindowLeadingCycleMap (r : ℕ) :
    originalWindowModuleCycles M hneg p n r →ₗ[R]
      HomologicalComplex.originalModuleCycles (productTotalOneBand M hneg p) n := by
  let φ := (productTotalWindowLeadingComplexProjection M hneg p).app (r : OrderDual ℕ)
  exact (φ.f n).hom.comp (HomologicalComplex.originalModuleCycles (W r) n).subtype |>.codRestrict
    (HomologicalComplex.originalModuleCycles (productTotalOneBand M hneg p) n) (by
      intro z
      rw [LinearMap.mem_ker]
      have h := congrArg
        (fun h : (W r).X n ⟶ (productTotalOneBand M hneg p).X ((ComplexShape.up ℤ).next n) =>
          h.hom z.val) (φ.comm n ((ComplexShape.up ℤ).next n))
      change (productTotalOneBand M hneg p).dFrom n (φ.f n z.val) = 0
      change (productTotalOneBand M hneg p).dFrom n (φ.f n z.val) =
        φ.f ((ComplexShape.up ℤ).next n) ((W r).dFrom n z.val) at h
      rw [h, z.property]
      simp)

/-- **Explicit original-window representative lifting condition.** Every
compatible family of original window cycles, satisfying their actual bonding
maps, is realized by the actual tail-to-window cycle cuts of one original tail
cycle. This is a concrete representative condition, not a graded-isomorphism or
convergence premise; it is not asserted for arbitrary original given-Q data.

Source: derived here. -/
def HasOriginalWindowCycleRepresentativeLifts : Prop :=
  ∀ w : ∀ r, originalWindowModuleCycles M hneg p n r,
    (∀ r, originalWindowCycleBond M hneg p n r (w (r + 1)) = w r) →
      ∃ z : Z, ∀ r, originalTailToWindowCycleCut M hneg p n r z = w r

/-- **Original total cycles provide their actual finite cuts.** The property
is stated using the actual tail cycle module, actual window cycle modules and
actual original cochain projections, so a later given-Q proof must supply
representatives in these same objects.

Source: derived here. -/
lemma originalWindowCycleRepresentativeLifts_apply
    (hlift : HasOriginalWindowCycleRepresentativeLifts M hneg p n)
    (w : ∀ r, originalWindowModuleCycles M hneg p n r)
    (hw : ∀ r, originalWindowCycleBond M hneg p n r (w (r + 1)) = w r) :
    ∃ z : Z, ∀ r, originalTailToWindowCycleCut M hneg p n r z = w r := hlift w hw

end HomologicalComplex₂
