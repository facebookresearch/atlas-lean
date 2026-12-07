/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber

namespace MetaMathlibExt

/-- **The reduced forms of a fundamental discriminant number its class number.**
Let $D < 0$ be a fundamental discriminant. Then the set of Gauss-reduced integral
binary quadratic forms $ax^2 + bxy + cy^2$ of discriminant $D$ has exactly $h(D)$
elements, where $h(D)$ is the Gauss class number. The hypothesis bundles $D < 0$
with fundamentality.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323,
§1.2 (p. 311) and §1.3 (p. 312),
https://www.numdam.org/item/SB_1983-1984__26__309_0/ -/
theorem_wanted card_reducedFormsOfDiscriminant_of_isFundamentalImaginaryQuadraticDiscriminant
    {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    (reducedFormsOfDiscriminant D).card = gaussClassNumber D

end MetaMathlibExt
