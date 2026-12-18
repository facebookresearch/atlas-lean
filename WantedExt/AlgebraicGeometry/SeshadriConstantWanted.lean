/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.AlgebraicGeometry.SeshadriConstant
public import MathlibExt.AlgebraicGeometry.SeshadriConstantSubmaximalUpperBoundWanted

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

open MathlibExt.AlgebraicGeometry.SeshadriConstant

/-!
# Catalogue bounds for the ten-point Seshadri constant

The frozen catalogue bounds for `C₇₄` as proof requests against
`seshadriConstant10`, except the upper bound `submaximalUpperBound_wanted`,
which is proved in
`MathlibExt.AlgebraicGeometry.SeshadriConstantSubmaximalUpperBoundWanted`.
The Lean constant is the supremum over injective
affine ten-point configurations of the infimum of degree over summed
multiplicities. Harbourne--Roé define the generic constant by this
supremum and identify it with the value at very general points; the
projective chart identification is not formalized here.
-/

/-- **Nagata's conjecture for ten points.** The proposition that the generic ten-point
Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, equals $1/\sqrt{10}$.

It is recorded as a proposition only and is not asserted. -/
def nagataConjecture10 : Prop :=
  seshadriConstant10 = 1 / Real.sqrt 10

/-- **Eckl's 2008 lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$4/13$.

Source: Eckl (2008), asymptotic Dumnicki method, catalogue lower bound `4/13`. -/
theorem_wanted eckl2008LowerBound_wanted :
    (4 / 13 : ℝ) ≤ seshadriConstant10

/-- **Harbourne–Roé lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$177/560$.

Source: Harbourne--Roé (2009), nef divisor bound `177/560`. -/
theorem_wanted harbourneRoe2009LowerBound_wanted :
    (177 / 560 : ℝ) ≤ seshadriConstant10

/-- **Ciliberto–Miranda lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$55/174$.

Source: Ciliberto--Miranda (2011), degeneration bound `55/174`. -/
theorem_wanted cilibertoMiranda2011LowerBound_wanted :
    (55 / 174 : ℝ) ≤ seshadriConstant10

/-- **Eckl's 2011 lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$117/370$.

Source: Eckl (2011), improved catalogue lower bound `117/370`. -/
theorem_wanted eckl2011LowerBound_wanted :
    (117 / 370 : ℝ) ≤ seshadriConstant10

/-- **Nagata's conjecture for the ten-point Seshadri constant on $\mathbb{P}^2$.** The generic
ten-point Seshadri constant $\varepsilon_{10}$ of $\mathcal{O}_{\mathbb{P}^2}(1)$,
formalized in the affine-chart supremum model as `seshadriConstant10`, equals $1 / \sqrt{10}$
(`nagataConjecture10`).

The upper bound `seshadriConstant10 ≤ 1 / Real.sqrt 10` is proved in
`MathlibExt.AlgebraicGeometry.SeshadriConstantSubmaximalUpperBoundWanted`. As of 13 December 2026,
*Optimization Constants in Mathematics* (constant 74a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the refereed range
$117/370 \le C_{74} \le 1/\sqrt{10}$ (with the lower bound $117/370$ from Eckl 2011 and
general context in Harbourne and Roé 2009 and Galindo et al. 2025) and notes an unrefereed
preprint with a Lean formalization claiming Nagata's conjecture for all $r \ge 10$ (OpenAI,
23 September 2026), pending independent verification. This `theorem_wanted` target neither proves
nor assumes the conjecture.

Source: B. Harbourne and J. Roé, *Computing multi-point Seshadri constants on $\mathbb{P}^2$*,
Bull. Belg. Math. Soc. Simon Stevin **16**(5) (2009), 887–906,
https://doi.org/10.36045/bbms/1260369405; T. Eckl, *Ciliberto–Miranda degenerations of
$\mathbb{CP}^2$ blown up in 10 points*, J. Pure Appl. Algebra **215**(4) (2011), 672–696,
https://doi.org/10.1016/j.jpaa.2010.06.016; C. Galindo, F. Monserrat, C.-J. Moreno-Ávila and
J.-J. Moyano-Fernández, *On the valuative Nagata conjecture*, Res. Math. Sci. **12** (2025),
Article 18, https://doi.org/10.1007/s40687-025-00500-2; OpenAI, *Nagata's conjecture for plane
curves* (unrefereed preprint, 23 September 2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 74a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/74a.md. -/
public theorem_wanted nagataConjecture10_holds : nagataConjecture10

end MathlibExt.AlgebraicGeometry.SeshadriConstantWanted
