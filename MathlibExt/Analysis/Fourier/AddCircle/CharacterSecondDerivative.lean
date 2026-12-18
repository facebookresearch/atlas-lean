/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Second derivative of a circle Fourier character

For a real number $P$ and an integer $n$, the $n$-th character of period $P$, read on the real line,
is $X_n(x) = \exp(2\pi i n x / P)$; in Mathlib it is `fourier n (x : AddCircle P)`, and
`fourier_coe_apply` gives the exponential form. Its second derivative is $-(2\pi n / P)^2 X_n$, and
$X_n$ and $X_n'$ take the same values at $0$ and at $P$. So $X_n$ solves $X'' + \lambda X = 0$ for
$\lambda = (2\pi n / P)^2$, with the periodic conditions $X(0) = X(P)$ and $X'(0) = X'(P)$.

## Main statements

* `AddCircle.hasDerivAt_deriv_fourier`: the second derivative of $X_n$ at every real point, and the
  values of $X_n$ and $X_n'$ at $0$ and at $P$.

## Implementation notes

The statement takes every real $P$ and every real $x$. The source works with a period $l > 0$ and
states the differential equation on $0 < x < l$. For $P = 0$, where Lean's division gives
$x / P = 0$, the character is the constant $1$ and every claim holds trivially.

The first derivative is Mathlib's `hasDerivAt_fourier`; the second follows by differentiating it
once more, and the endpoint values follow from $P = 0$ in `AddCircle P`.

## References

* [V. Ivrii, *Partial Differential Equations* (§4.2.1, Example 4.2.4, p. 133)][ivrii2021pde]
-/

@[expose] public section

open Complex Real

namespace AddCircle

/-- **Second derivative of a circle Fourier character.** Let $P$ be a real number, $n$ an
integer, and $X_n(x) = \exp(2\pi i n x / P)$ for real $x$, the $n$-th character of period $P$
(`fourier n (x : AddCircle P)`). Then $X_n'$ is differentiable, and for every real $x$
$$X_n''(x) = -\left(\frac{2\pi n}{P}\right)^2 X_n(x);$$
moreover $X_n(0) = X_n(P)$ and $X_n'(0) = X_n'(P)$.

Source: [V. Ivrii, *Partial Differential Equations* (§4.2.1, Example 4.2.4, p. 133)][ivrii2021pde],
for $l > 0$: the functions $\exp(2\pi i n x / l)$, $n \in \mathbb{Z}$, are eigenfunctions of
$X'' + \lambda X = 0$ on $0 < x < l$ with $X(0) = X(l)$ and $X'(0) = X'(l)$, with eigenvalues
$(2\pi n / l)^2$. -/
theorem hasDerivAt_deriv_fourier (P : ℝ) (n : ℤ) :
    let X : ℝ → ℂ := fun x => fourier n (x : AddCircle P)
    (∀ x : ℝ, HasDerivAt (deriv X) (-(2 * π * n / P) ^ 2 * X x) x) ∧ X 0 = X P ∧
      deriv X 0 = deriv X P := by
  intro X
  have hX : ∀ x, HasDerivAt X (2 * π * I * n / P * X x) x := fun x => hasDerivAt_fourier P n x
  have hd : deriv X = fun x => 2 * π * I * n / P * X x := funext fun x => (hX x).deriv
  have hP : X P = X 0 := by
    change fourier n (P : AddCircle P) = fourier n ((0 : ℝ) : AddCircle P)
    rw [coe_period, coe_zero]
  refine ⟨fun x => ?_, hP.symm, ?_⟩
  · rw [hd]
    convert (hX x).const_mul (2 * π * I * n / P) using 1
    ring_nf
    rw [I_sq]
    ring
  · rw [hd]
    simp only [hP]

end AddCircle
