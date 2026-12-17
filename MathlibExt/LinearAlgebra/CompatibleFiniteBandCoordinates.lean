/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
import Mathlib.Tactic

/-!
# Original finite-window coordinates at a fixed tail cutoff

The original band $[p,p+r+1)$ has native indices
$\{i\in\mathrm{Fin}(p+r+1)\mid p\le i\}$. A compatible family of its original
module tuples determines a unique product tuple on the original coordinates
$i\ge p$. Coordinate $i$ is read at window depth $i-p$; all original finite bands
are retained. Band projections jointly detect zero in that actual tail product.
These statements concern term coordinates, not a homology or infinity comparison.

Source: derived here.
-/

@[expose] public noncomputable section

namespace LinearMap

variable {R : Type*} [Ring R] (X : ℕ → Type*)
  [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] (p : ℕ)

/-- **Original tail coordinates.** The actual tail product retains the original
absolute natural coordinate $i\ge p$, rather than a renumbered family.

Source: derived here. -/
abbrev OriginalTailCoordinates := ∀ i : {i : ℕ // p ≤ i}, X i.val

/-- **Actual original band projection.** Restrict the original tail tuple to
native finite-window indices in $[p,p+r+1)$.

Source: derived here. -/
def actualFiniteBandProjection (r : ℕ) :
    OriginalTailCoordinates X p →ₗ[R] (∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r +
      1), X i.val.val) where
  toFun x i := x ⟨i.val.val, i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Actual consecutive original band restriction.** The map from depth $r+1$
to depth $r$ retains every original absolute coordinate and its native proof of
membership in the band.

Source: derived here. -/
def actualFiniteBandRestriction (r : ℕ) :
    (∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + (r + 1) + 1), X i.val.val) →ₗ[R]
      (∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r + 1), X i.val.val) where
  toFun x i := x ⟨⟨i.val.val, by omega⟩, i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Compatible actual original band coordinates.** Every consecutive band
restriction agrees with the original smaller window tuple.

Source: derived here. -/
def CompatibleActualBands
    (x : ∀ r, ∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r + 1), X i.val.val) : Prop :=
  ∀ r, actualFiniteBandRestriction X p r (x (r + 1)) = x r

/-- **Compatibility through every deeper actual band.** Consecutive compatible
restrictions retain the original coordinate at every larger window depth.

Source: derived here. -/
lemma compatibleActualBands_coordinate
    (x : ∀ r, ∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r + 1), X i.val.val)
    (hx : CompatibleActualBands X p x) {r s : ℕ} (hrs : r ≤ s)
    (i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r + 1)) :
    x s ⟨⟨i.val.val, by omega⟩, i.property⟩ = x r i := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
    have h := congrFun (hx s) ⟨⟨i.val.val, by omega⟩, i.property⟩
    exact h.trans ih

/-- **Assemble the actual original tail product.** Read absolute coordinate
$i\ge p$ from the original window of depth $i-p$, where that coordinate first
appears.

Source: derived here. -/
def assembleActualBands
    (x : ∀ r, ∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r + 1), X i.val.val) :
    OriginalTailCoordinates X p :=
  fun i => x (i.val - p) ⟨⟨i.val, by omega⟩, i.property⟩

/-- **All actual original finite windows are retained.** Compatibility makes
projection of the assembled tail tuple to depth $r$ equal the original tuple.

Source: derived here. -/
lemma assembleActualBands_projection
    (x : ∀ r, ∀ i : CategoryTheory.Limits.Pi.finiteBandIndex p (p + r + 1), X i.val.val)
    (hx : CompatibleActualBands X p x) (r : ℕ) :
    actualFiniteBandProjection X p r (assembleActualBands X p x) = x r := by
  funext i
  exact (compatibleActualBands_coordinate X p x hx
    (show i.val.val - p ≤ r by omega) ⟨⟨i.val.val, by omega⟩, i.property⟩).symm

/-- **Actual original finite bands jointly detect zero.** Every absolute tail
coordinate occurs in its depth-$i-p$ original window, so zero in all original
band projections forces the actual product tuple to be zero.

Source: derived here. -/
lemma actualFiniteBands_jointly_zero (x : OriginalTailCoordinates X p)
    (hx : ∀ r, actualFiniteBandProjection X p r x = 0) : x = 0 := by
  funext i
  exact congrFun (hx (i.val - p)) ⟨⟨i.val, by omega⟩, i.property⟩

end LinearMap
