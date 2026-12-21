# The complex Jacobian matrix of a composition

Let $U\subseteq\mathbb C^n$ and $V\subseteq\mathbb C^m$ be open, and let $f:U\to V$ and $g:V\to\mathbb C^q$ be holomorphic. For any such map $h$, let $J_h$ be the matrix whose row $i$ consists of the complex coordinate derivatives of the component $h_i$, in input-coordinate order. At each $p\in U$,

$$J_{g\circ f}(p)=J_g(f(p))\,J_f(p).$$

The left factor is $q\times m$ and the right factor is $m\times n$. Thus the $(i,j)$ entry is the sum over $k$ of $(\partial g_i/\partial w_k)(f(p))\,(\partial f_k/\partial z_j)(p)$, where $w$ denotes the coordinates on $V$ and $z$ those on $U$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability at each point of the open set. Its first-order approximation is a continuous complex-linear map.
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): a complex coordinate derivative is the one-variable derivative obtained by varying that coordinate with the others fixed.

## Proof depends on

- [Iterated Deriv comp line](../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): in order one, the derivative along the coordinate line in the direction of the standard vector $e_j$ is the value of the complex differential on $e_j$. Its output components form column $j$.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the real chain rule on the underlying real coordinate spaces, of dimensions $2n$, $2m$ and $2q$. At a holomorphic point the complex-linear first-order approximation is also the real first-order approximation: the remainder estimate is the same. Hence the composite has as its differential the composition of these two complex-linear maps.
- [Jacobian entries at a point of differentiability](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-apply-of-differentiable.md): apply the composite differential to the real-direction vector $e_j$ and group its real and imaginary output coordinates back into complex components. The inner differential sends $e_j$ to $\sum_k (J_f(p))_{kj}e_k$. Complex linearity of the outer differential lets each complex coefficient pass through it. The $i$th component of the result is the displayed sum, with no conjugations.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=31), v4.5 (December 9, 2026), §1.3, Theorem 1.3.5, pp. 29–30, the component formula and Jacobian convention on [p. 30](https://www.jirka.org/scv/scv.pdf#page=30), and Proposition 1.3.6, p. 31. The matrix identity follows the component formula; its proof is posed as an exercise in Exercise 1.3.4, p. 31.
- Pinned Mathlib: [the Fréchet chain rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L165-L170) and [the standard-basis matrix of a composite of linear maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L470-L475). The first states an equality of continuous linear maps, the second an equality of matrices of linear maps.
