/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.InversePageTower

/-!
# Projections from a stable inverse-page coordinate

The inverse stable-stage comparison recovers every earlier projection by the
actual transition map of the same inverse page tower.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CategoryTheory.SpectralSequence

universe u v w

variable {D : Type u} [Category.{v} D] [Abelian D]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Projection to an earlier page in the actual stable-page coordinate. -/
@[reassoc]
theorem inversePageInfinityIsoAt_inv_π
    (S : SpectralSequence D c r₀) (a : ℤ) (ha : r₀ ≤ a) (i : κ)
    (hin : ∀ k : ℕ, ((S.page (a + k) (by omega)).sc i).f = 0)
    (N : ℕ) (hout : ∀ k : ℕ, N ≤ k → ((S.page (a + k) (by omega)).sc i).g = 0)
    (k : ℕ) (hk : k ≤ N) :
    letI := S.inversePageTower_hasLimit a ha i hin N hout
    (S.inversePageInfinityIsoAt a ha i hin N hout).inv ≫
        limit.π (S.inversePageTower a ha i hin) (op k) =
      (S.inversePageTower a ha i hin).map (homOfLE hk).op := by
  let _ := S.inversePageTower_hasLimit a ha i hin N hout
  let e := S.inversePageInfinityIsoAt a ha i hin N hout
  have hN : e.hom = limit.π (S.inversePageTower a ha i hin) (op N) :=
    S.inversePageInfinityIsoAt_hom a ha i hin N hout
  change e.inv ≫ limit.π (S.inversePageTower a ha i hin) (op k) = _
  rw [← limit.w (S.inversePageTower a ha i hin) (homOfLE hk).op,
    ← hN]
  exact e.inv_hom_id_assoc ((S.inversePageTower a ha i hin).map (homOfLE hk).op)

end CategoryTheory.SpectralSequence
