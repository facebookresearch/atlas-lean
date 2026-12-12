/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.Basic

/-!
# Derivative of the inverse of a complex-differentiable bijection

The derivative of the inverse of a bijection between open subsets of `ℂ`, at a point where the
inverse is continuous and the derivative of the map is nonzero, deduced from Mathlib's
`HasDerivAt.of_local_left_inverse`.

## References

* Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex
  Analysis*, edition 1.6 (August 2025), open textbook,
  <https://matthbeck.github.io/papers/complex.pdf>, §2.2, Definition 2.2.7 and
  Proposition 2.2.8, pp. 28–29.
-/

public section

namespace MathlibExt.Analysis.Complex.InverseDerivative

/-- **Derivative of the inverse of a complex-differentiable bijection.** Let
$G, H \subseteq \mathbb C$ be open, let $f$ map $G$ into $H$ and $g$ map $H$ into $G$ with
$f(g(w)) = w$ for every
$w \in H$ and $g(f(z)) = z$ for every $z \in G$, so that $f : G \to H$ is a bijection with
inverse $g$. Let $w_0 \in H$. If $f$ is complex differentiable at $g(w_0)$ with
$f'(g(w_0)) \neq 0$ and $g$ is continuous at $w_0$, then $g$ is complex differentiable at
$w_0$ and $g'(w_0) = 1 / f'(g(w_0))$.

Here $f$ and $g$ are functions on all of $\mathbb C$; their values off $G$ and $H$ play no role.
The proof uses only that $H$ is open and $f(g(w)) = w$ on $H$; the openness of $G$, the two
mapping conditions and the identity $g(f(z)) = z$ complete the bijection setting of the source
and are kept, named with a leading underscore, so that the statement is the source's.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in
Complex Analysis*, edition 1.6 (2025), §2.2, Definition 2.2.7 and Proposition 2.2.8,
pp. 28–29. -/
theorem differentiableAt_and_deriv_of_inverse {G H : Set ℂ} (_hG : IsOpen G) (hH : IsOpen H)
    {f g : ℂ → ℂ} (_hf : Set.MapsTo f G H) (_hg : Set.MapsTo g H G)
    (hfg : ∀ w ∈ H, f (g w) = w) (_hgf : ∀ z ∈ G, g (f z) = z) {w₀ : ℂ} (hw₀ : w₀ ∈ H)
    (hfd : DifferentiableAt ℂ f (g w₀)) (hf' : deriv f (g w₀) ≠ 0)
    (hgc : ContinuousAt g w₀) :
    DifferentiableAt ℂ g w₀ ∧ deriv g w₀ = 1 / deriv f (g w₀) := by
  have hev : ∀ᶠ y in nhds w₀, f (g y) = y := Filter.eventually_of_mem (hH.mem_nhds hw₀) hfg
  have h := HasDerivAt.of_local_left_inverse hgc hfd.hasDerivAt hf' hev
  exact ⟨h.differentiableAt, by rw [h.deriv, one_div]⟩

end MathlibExt.Analysis.Complex.InverseDerivative
