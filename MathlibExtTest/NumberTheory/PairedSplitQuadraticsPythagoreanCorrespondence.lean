/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairedSplitQuadraticsPythagoreanCorrespondence

open MetaMathlibExt Polynomial

example : ∃ u v : ℤ, X^2 + C (29:ℤ)*X + C 210 = (X+C u)*(X+C v) := by
  obtain ⟨e,h⟩ := paired_split_quadratics_pythagorean_correspondence
  let t : {z : ℤ × ℤ × ℤ // 0 < z.1 ∧ z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧
      z.1^2+z.2.1^2=z.2.2^2} := ⟨(20,21,29),by decide⟩
  have H := (e t).property.2.2.1; rw [h] at H; exact H
