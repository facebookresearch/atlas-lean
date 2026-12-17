# The Wirtinger chain rule through several complex coordinates

Let $U\subseteq\mathbb C^n$ and $V\subseteq\mathbb C^m$ be open. Suppose $f=(f_1,\ldots,f_m):U\to V$ and $g:V\to\mathbb C$ are differentiable as maps of real vector spaces. For $z\in U$ put $w=f(z)$. Write $\partial_{z_\ell}=\tfrac12(\partial_{x_\ell}-i\partial_{y_\ell})$ and $\partial_{\bar z_\ell}=\tfrac12(\partial_{x_\ell}+i\partial_{y_\ell})$ for $z_\ell=x_\ell+i y_\ell$, and use the same convention in the $w$ coordinates. Then, for every $1\le\ell\le n$,

$$\partial_{z_\ell}(g\circ f)(z)=\sum_{k=1}^m\left[(\partial_{w_k}g)(w)(\partial_{z_\ell}f_k)(z)+(\partial_{\bar w_k}g)(w)(\partial_{z_\ell}\overline{f_k})(z)\right],$$

$$\partial_{\bar z_\ell}(g\circ f)(z)=\sum_{k=1}^m\left[(\partial_{w_k}g)(w)(\partial_{\bar z_\ell}f_k)(z)+(\partial_{\bar w_k}g)(w)(\partial_{\bar z_\ell}\overline{f_k})(z)\right].$$

Here $\overline{f_k}$ denotes the function obtained by conjugating its value, not its argument. The two outer coefficients are the same in both formulas; the direction of differentiation of the inner factors changes. Neither map is required to be holomorphic.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the derivative over the real field on the underlying open Euclidean sets.
- [Bar Deriv Along](bar-deriv-along.md): along the coordinate vector this is the barred Wirtinger derivative. The unbarred operator has the opposite sign on the imaginary-direction term.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the real chain rule to the real and imaginary coordinates of $f$ and $g$. Form the indicated half-sum or half-difference of the two real input derivatives. Replacing the two real output-coordinate derivatives of $g$ by their Wirtinger combinations regroups the summands into the derivatives of $f_k$ and $\overline{f_k}$.
- [Jacobian entries at a point of differentiability](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-apply-of-differentiable.md): the row and column entries of each real Jacobian are the component derivatives in the required coordinate directions.

## Related topics

- [Bar Deriv Along comp clm](bar-deriv-along-comp-clm.md): the one-term barred rule assumes that the inner change of variables is complex linear; it does not give the two terms for a general real-differentiable inner map.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=28), v4.5 (December 9, 2026), §1.3, Proposition 1.3.1, (1.4) and proof, pp. 28–29.
- Pinned Mathlib, [real Fréchet chain rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L165-L170 "fderiv_comp"). Pinned Physlib supplies the [two coordinate operators](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Mathematics/Calculus/Wirtinger/Coordinate.lean#L176-L196), and proves both the [unbarred](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Mathematics/Calculus/Wirtinger/Coordinate.lean#L565-L576) and [barred](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Mathematics/Calculus/Wirtinger/Coordinate.lean#L601-L613) chain rules when the intermediate value is one complex scalar. Those statements have $m=1$, rather than the general sum over $m$ intermediate coordinates.
