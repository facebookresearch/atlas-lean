/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.Isometry

/-!
# Tests for the isometry group of hyperbolic space
-/

open MathlibExt.Hyperbolic

-- An isometry of the hyperboloid into itself is automatically surjective.
example {n : ℕ} {f : Hyperboloid n → Hyperboloid n} (hf : Isometry f) (y : Hyperboloid n) :
    ∃ x, f x = y :=
  (Hyperboloid.bijective_of_isometry hf).2 y

-- Homogeneity: every point can be moved to the base point by an isometry, which preserves the
-- distances to all other points.
example {n : ℕ} (x y : Hyperboloid n) :
    ∃ f : Hyperboloid n ≃ᵢ Hyperboloid n,
      f x = Hyperboloid.origin n ∧ dist (Hyperboloid.origin n) (f y) = dist x y := by
  obtain ⟨f, hf⟩ := Hyperboloid.exists_isometryEquiv_apply_eq x (Hyperboloid.origin n)
  exact ⟨f, hf, by rw [← hf, f.dist_eq]⟩

-- The identification with the positive Lorentz group is multiplicative: composing isometries
-- corresponds to composing Lorentz transformations.
example {n : ℕ} (f g : Hyperboloid n ≃ᵢ Hyperboloid n) :
    (Hyperboloid.positiveLorentzGroupEquiv n).symm (f * g) =
      (Hyperboloid.positiveLorentzGroupEquiv n).symm f *
        (Hyperboloid.positiveLorentzGroupEquiv n).symm g :=
  map_mul _ f g

-- The Lorentz transformation of an isometry maps the base point `(1, 0)` to the image of the
-- base point, and so has positive time coordinate there.
example {n : ℕ} (f : Hyperboloid n ≃ᵢ Hyperboloid n) :
    0 < (((Hyperboloid.positiveLorentzGroupEquiv n).symm f : Minkowski n ≃ₗ[ℝ] Minkowski n)
      (1, 0)).1 := by
  rw [← Hyperboloid.coe_origin, Hyperboloid.positiveLorentzGroupEquiv_symm_apply_coe]
  exact Hyperboloid.fst_pos _

-- A positive Lorentz map that fixes every point of the hyperboloid is the identity.
example {n : ℕ} {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f)
    (h : ∀ x : Hyperboloid n, f x = x) : f = id :=
  hf.1.eq_of_eqOn_hyperboloid (fun _ _ => rfl) h

-- A positive Lorentz transformation sends a future-pointing timelike vector to the time axis.
example {n : ℕ} {v : Minkowski n} (hv : IsFutureTimelike v) :
    ∃ g ∈ positiveLorentzGroup n, (g v).2 = 0 := by
  obtain ⟨g, hg, h⟩ := exists_mem_positiveLorentzGroup_apply_eq_timeNorm hv
  exact ⟨g, hg, by rw [h]⟩
