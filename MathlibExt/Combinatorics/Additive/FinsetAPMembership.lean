/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic

/-! # Finite arithmetic progressions as images of ranges -/

namespace Finset

/-- **Arithmetic progressions from a finite range.** A finset with `n` elements that is the image
of `range n` under `i ↦ a + i • d` is an arithmetic progression of length `n`, with first term
`a` and difference `d`. -/
public theorem isAPOfLengthWith_of_eq_image_range {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {n : ℕ} (hA : A.card = n) {a d : G}
    (h : A = (range n).image (fun i => a + i • d)) : (A : Set G).IsAPOfLengthWith n a d := by
  refine ⟨by simp [hA], ?_⟩
  rw [h]
  ext x
  simp

end Finset
