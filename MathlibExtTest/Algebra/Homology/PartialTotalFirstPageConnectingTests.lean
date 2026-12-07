/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.PartialTotalFirstPageConnecting

/-!
# Native first-page differential clients

The input is an actual bicomplex and its native partial-total sequence.
The row differential retains the original mapping-cone connecting map
and the actual horizontal homology map. No spectral sequence or
first-page comparison is supplied as an extra premise.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (m q : ℕ)

example :
    B.partialTotalE₁RowDifferential m q = B.partialTotalE₁ConnectingDifferential m q :=
  B.partialTotalE₁RowDifferential_eq_connecting m q

example :
    B.partialTotalE₁RowDifferential m q = B.partialTotalHorizontalRowHomology m q := by
  rw [B.partialTotalE₁RowDifferential_eq_connecting]
  exact B.partialTotalE₁ConnectingDifferential_eq_horizontalRowHomology m q

/-- The differential is that of this bicomplex's actual native first page. -/
example :
    ((B.partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 1).d
        (m + 1, q) (m, q) =
      (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).hom ≫
        B.partialTotalE₁ConnectingDifferential m q ≫
          (B.partialTotalSpectralSequenceFirstPageRowIso m q).inv := by
  rw [B.partialTotalSpectralSequenceFirstPage_d_eq,
    B.partialTotalE₁RowDifferential_eq_connecting]
