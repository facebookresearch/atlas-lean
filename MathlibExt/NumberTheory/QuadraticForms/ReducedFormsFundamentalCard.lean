/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
public import MathlibExt.NumberTheory.QuadraticForms.Genera

/-!
# The reduced forms of a fundamental discriminant number its class number

For a fundamental discriminant `D < 0`, every integral form of discriminant `D` is primitive, so the
Gauss-reduced forms of discriminant `D` are exactly the primitive ones, and there are
`gaussClassNumber D` of them.
-/

@[expose] public section

namespace MetaMathlibExt

open BinaryQuadraticForm

/-- **The reduced forms of a fundamental discriminant number its class number.** For every
fundamental discriminant `D < 0`, the set of Gauss-reduced integral forms `ax² + bxy + cy²` with
`b² - 4ac = D` has exactly `h(D)` elements, where `h(D)` is the Gauss class number: every such form
is primitive (`BinaryQuadraticForm.gcd_eq_one_of_isFundamentalDiscriminant`), and the primitive
reduced forms of discriminant `D` number `h(D)` (`MetaMathlibExt.card_primitiveReducedForms`).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312), the cardinality of
`Q_d^{réd}`. -/
theorem card_reducedFormsOfDiscriminant_of_isFundamental {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    (reducedFormsOfDiscriminant D).card = gaussClassNumber D := by
  rw [← card_primitiveReducedForms]
  congr 1
  ext q
  rw [mem_primitiveReducedForms, GaussClassNumberTotient.mem_reducedForms]
  refine ⟨fun ⟨hr, hd⟩ => ⟨hr, hd, ?_⟩, fun ⟨hr, hd, _⟩ => ⟨hr, hd⟩⟩
  have hf := hD.2
  rw [← hd] at hf
  have := gcd_eq_one_of_isFundamentalDiscriminant hf
  exact_mod_cast this

end MetaMathlibExt
