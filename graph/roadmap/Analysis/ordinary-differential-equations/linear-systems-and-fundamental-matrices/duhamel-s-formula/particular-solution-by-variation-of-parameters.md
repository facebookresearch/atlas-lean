# Variation of parameters for a second-order linear equation

Let $I\subseteq\mathbb R$ be an open interval and let $p,q,g:I\to\mathbb R$. Suppose $h_1,h_2:I\to\mathbb R$ are twice differentiable solutions of

$$
h''+p(t)h'+q(t)h=0.
$$

Assume they are linearly independent over $\mathbb R$ and every solution of this homogeneous equation on $I$ is a constant linear combination of them.

Let $u,v:I\to\mathbb R$ be differentiable functions satisfying, at every $t\in I$,

$$
\begin{aligned}
u'h_1+v'h_2 &= 0,\\
u'h_1'+v'h_2' &= g.
\end{aligned}
$$

Then $y=uh_1+vh_2$ is twice differentiable on $I$ and is a particular solution of

$$
y''+p(t)y'+q(t)y=g(t).
$$

## Depends on

- [Scalar linear ordinary differential equation](scalar-linear-ordinary-differential-equation.md): the equation has order two and leading coefficient one.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence is in the real vector space of functions on $I$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes denote derivatives with respect to $t$, the one-variable real instance.

## Proof depends on

- [Fréchet derivative of a sum](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md): the real one-variable instance applies to $uh_1+vh_2$ and to $uh_1'+vh_2'$.
- [Derivative of a product in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): use the real scalar instance on each term of both sums.

## Remarks

The source's claims beyond the statement above.

- For $a(t)y''+b(t)y'+c(t)y=f(t)$ with real coefficient functions and forcing on $I$ and $a$ nowhere zero there, take $p=b/a$, $q=c/a$ and $g=f/a$ (Lebl, §2.1, p. 79, (2.1)).
- If $p$ and $q$ are continuous on $I$, linear independence of the two homogeneous solutions already implies the spanning condition (Lebl, §2.1, Theorem 2.1.3, p. 81).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), [§2.5.3, pp. 108–109](https://www.jirka.org/diffyqs/diffyqs.pdf#page=108) (differentiation on p. 108 and the general construction in the last paragraph of p. 109); [§2.1, (2.1)–(2.2), p. 79](https://www.jirka.org/diffyqs/diffyqs.pdf#page=79) and [Theorem 2.1.3, p. 81](https://www.jirka.org/diffyqs/diffyqs.pdf#page=81).
- Mathlib, [one-variable derivatives as Fréchet derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L198-L200), [the one-variable sum rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Add.lean#L59-L61) and [the product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254-L257).

## Related topics

- [Variation of parameters for tangent forcing](variation-of-parameters-for-tangent-forcing.md)
- [Homogeneous second-order solutions with interval-relative derivatives](../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/is-linear-odesolution-on.md)
- [Variation of constants for time-varying linear systems](../variation-of-parameters-time-varying.md)
