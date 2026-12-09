/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace MetaMathlibExt.OesterleFundamentalIdentity

open scoped BigOperators

/-- **The partial Euler product on the path Δ.** Let `-d` be a fundamental imaginary quadratic
discriminant, `d > 4`, `h = h(-d)` the Gauss class number, `U > 1`, and `V = (d / 4)^(1 / h) > 1`.
Let `P(d)` consist of the prime divisors of `d` other than the largest, and let `P_U(d)` consist
of its members below `U`. Assume (C2): each of the four coefficients of `eulerFactor` has norm
at most `√p` at every prime. For `p ∈ P_U(d)`, assume
`G_p(s) = (1 + α_p p^(-s))(1 + β_p p^(-s))`. Outside `P_U(d)`, at most one prime below `U` has
a factor that is not identically one, and every such prime is at least `V`. Factor identities
are required on `Re s > 1/2`, where (C2) makes their denominators nonzero.

With `α₄ = (1 + V^(-1/2))² / (1 - V^(-1/4))⁴`, for every `Re s ≥ 3/4`,
`‖G(U, s)‖ ≤ α₄ (∏ p ∈ P_U(d), (1 - p^(-1/4))^(-2)) ‖G(U, 1)‖`.
For `0 < η ≤ 1/4`, the same constant bounds the supremum of
`‖G(U, s)‖ / ‖G(U, 1)‖` over any nonempty set `Δ` with `Re s ≥ 1 - η`.
Thus the path is represented by its nonempty set of points; no further contour data are needed.
The supremum is the real supremum of the image of this ratio. Its image is bounded above by
the first estimate, and (C2) implies `G(U, 1) ≠ 0`; neither is an extra hypothesis.
The finite product uses `P_U(d)`, whereas Oesterlé prints `P(d)` in (3.5.4).

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, pp. 318–319,
equation (3.5.4), <https://www.numdam.org/item/SB_1983-1984__26__309_0/>. -/
theorem_wanted norm_partialEuler_le_of_three_quarters_le_and_path_sup
    (d : ℕ) (hd : 4 < d)
    (hfund : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
      (-(d : ℤ)))
    (α β α' β' : ℕ → ℂ)
    (hC2 : ∀ p : ℕ, p.Prime →
      ‖α p‖ ≤ Real.sqrt p ∧ ‖β p‖ ≤ Real.sqrt p ∧
        ‖α' p‖ ≤ Real.sqrt p ∧ ‖β' p‖ ≤ Real.sqrt p)
    (U : ℝ) (hU : 1 < U) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 4)
    (Δ : Set ℂ) (hΔ : Δ.Nonempty) (hΔ_re : ∀ s ∈ Δ, 1 - η ≤ s.re) :
    let h := gaussClassNumber (-(d : ℤ))
    let V : ℝ := ((d : ℝ) / 4) ^ (1 / (h : ℝ))
    let P := d.primeFactors.erase (d.primeFactors.sup id)
    let PU : Finset ℕ := P.filter fun (p : ℕ) => (p : ℝ) < U
    let E : Set ℕ := {p | p.Prime ∧ (p : ℝ) < U ∧ p ∉ PU ∧
      ¬ ∀ s : ℂ, 1 / 2 < s.re → eulerFactor α β α' β' p s = 1}
    let α₄ : ℝ := (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4
    let B : ℝ := α₄ * ∏ p ∈ PU, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ (-2 : ℤ)
    ∀ (hV : 1 < V)
      (hpoly : ∀ p ∈ PU, ∀ s : ℂ, 1 / 2 < s.re →
        eulerFactor α β α' β' p s =
          (1 + α p * (p : ℂ) ^ (-s)) * (1 + β p * (p : ℂ) ^ (-s)))
      (hlarge : ∀ p ∈ E, V ≤ (p : ℝ)) (hunique : E.Subsingleton),
      (∀ s : ℂ, 3 / 4 ≤ s.re → ‖partialEuler α β α' β' U s‖ ≤
        B * ‖partialEuler α β α' β' U 1‖) ∧
      sSup ((fun s : ℂ => ‖partialEuler α β α' β' U s‖ /
        ‖partialEuler α β α' β' U 1‖) '' Δ) ≤ B

end MetaMathlibExt.OesterleFundamentalIdentity

end
