/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.StormerVerlet
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Wanted: the Störmer–Verlet method and its equivalent formulations
-/

@[expose] public section

namespace WantedExt.Analysis.StormerVerletWanted

open MathlibExt.Analysis.Numerical
open scoped Matrix

/-- **Störmer–Verlet method.** For `q'' = f(q)` on `ℝᵈ`, equivalently `q' = v` and
`v' = f(q)`, and any real step `h`, the explicit one-step map first computes
`vHalf = v + (h / 2) • f q`, then `qNext = q + h • vHalf`, and finally
`vNext = vHalf + (h / 2) • f qNext`.

Every numerical trajectory satisfies `q(n+1) - 2 • q(n) + q(n-1) = h² • f(q(n))`
for `n ≥ 1`, written below with indices `n`, `n+1`, `n+2`. Concatenating the half kicks
at a common position gives the staggered leapfrog update
`wNext = w + h • f q`, `qNext = q + h • wNext`, where `w` is the incoming half velocity.

For the Hamiltonian `H(p,q) = (1/2) * pᵀ M⁻¹ p + U(q)` with symmetric positive definite
mass `M`, set `p = M *ᵥ v` and `f(q) = -(M⁻¹ *ᵥ ∇U(q))`. The same step is
`pHalf = p - (h/2) • ∇U(q)`, `qNext = q + h • (M⁻¹ *ᵥ pHalf)`, and
`pNext = pHalf - (h/2) • ∇U(qNext)`: a half kick, drift, and half kick.
Here `ℝᵈ` is `Fin d → ℝ`, and the gradient's `i`th coordinate is the derivative of `U`
applied to the standard coordinate vector `Pi.single i 1`. Differentiability of `U`
is explicit so that this derivative represents the potential gradient; `M.PosDef`
includes symmetry over `ℝ`. No positivity or nonzero condition on `h` is needed.

Source: E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated
by the Störmer–Verlet method*, Acta Numerica 12 (2003), 399–450, author version
HAL hal-04957214v1, §1.1 (1.2), §1.2 (1.5), variant (A), and (1.7), §1.3 for the names,
and §2.2 (2.8) and the reduction of (2.10) with `p = Mv`.
https://hal.science/hal-04957214. -/
theorem_wanted stormerVerlet_specification (d : ℕ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (h : ℝ) :
    (∀ q v : Fin d → ℝ,
      verletHalfVelocity f h q v = v + (h / 2) • f q ∧
        (let vHalf := verletHalfVelocity f h q v
         let qNext := q + h • vHalf
         stormerVerlet f h (q, v) = (qNext, vHalf + (h / 2) • f qNext))) ∧
    (∀ z : ℕ → (Fin d → ℝ) × (Fin d → ℝ),
      (∀ n, z (n + 1) = stormerVerlet f h (z n)) →
      ∀ n : ℕ, (z (n + 2)).1 - (2 : ℝ) • (z (n + 1)).1 + (z n).1 =
        h ^ 2 • f (z (n + 1)).1) ∧
    (∀ q w : Fin d → ℝ,
      staggeredLeapfrog f h (q, w) = (q + h • (w + h • f q), w + h • f q)) ∧
    (∀ z : (Fin d → ℝ) × (Fin d → ℝ),
      let z₁ := stormerVerlet f h z
      staggeredLeapfrog f h (z₁.1, verletHalfVelocity f h z.1 z.2) =
        ((stormerVerlet f h z₁).1, verletHalfVelocity f h z₁.1 z₁.2)) ∧
    (∀ (M : Matrix (Fin d) (Fin d) ℝ) (U : (Fin d → ℝ) → ℝ),
      M.PosDef → Differentiable ℝ U →
      let gradU := fun (q : Fin d → ℝ) (i : Fin d) ↦
        fderiv ℝ U q (Pi.single i 1)
      (∀ q p : Fin d → ℝ,
        let pHalf := p - (h / 2) • gradU q
        let qNext := q + h • (M⁻¹ *ᵥ pHalf)
        stormerVerletMomentum M gradU h (q, p) =
          (qNext, pHalf - (h / 2) • gradU qNext)) ∧
      (∀ q v : Fin d → ℝ,
        let z := stormerVerlet (fun x ↦ -(M⁻¹ *ᵥ gradU x)) h (q, v)
        stormerVerletMomentum M gradU h (q, M *ᵥ v) = (z.1, M *ᵥ z.2)))

end WantedExt.Analysis.StormerVerletWanted
