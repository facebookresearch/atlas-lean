# A dominant harmonic with a small weighted tail has exactly m nondegenerate maxima and m nondegenerate minima

Let $m\ge1$ be an integer. For $j>m$ let $c_j\ge0$ and $\varphi_j\in\mathbb R$, with

$$
\sum_{j>m}j^2c_j<m^2 .
$$

Put $f(y)=\cos(my)+\sum_{j>m}c_j\cos(jy+\varphi_j)$, a $2\pi$-periodic twice continuously differentiable function whose first two derivatives are the termwise series. Then on one period $f$ has exactly $2m$ critical points. Exactly $m$ of them are strict local maxima with $f''<0$ and $m$ are strict local minima with $f''>0$; in particular every critical point is nondegenerate. One maximum lies within distance less than $\pi/(2m)$ of each $2k\pi/m$, and one minimum within distance less than $\pi/(2m)$ of each $(2k+1)\pi/m$, $0\le k<m$. The case of a finite tail ($c_j=0$ for large $j$) is included.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Complex cosine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)

## Proof depends on

- [A summable bound on the derivatives](../../../calculus-in-normed-spaces/smooth-maps/termwise-differentiation-of-series/a-summable-bound-on-the-derivatives.md): differentiates the tail twice termwise, with the summable bounds $jc_j$ and $j^2c_j$.
- [Complex derivative of cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md): the derivatives of $\cos(jy+\varphi_j)$, read on the real axis.
- [Complex derivative of sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md): the derivative of $\sin$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for the inner affine maps $y\mapsto jy+\varphi_j$.
- [Sum of squares of complex sine and cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md): $\sin^2+\cos^2=1$, used at each critical point.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality for the Euclidean norm on $\mathbb R^2$, applied to the vectors $c_j(mj\sin\theta_j,j^2\cos\theta_j)$ and their convergent sum.
- [Inverting sine on its increasing half-period](../../../special-functions/elementary-transcendental-functions/principal-real-arcsine/inverting-sine-on-its-increasing-half-period.md): $\alpha=\arcsin s_1\in(0,\pi/2)$ for the arcs.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a zero of $f'$ in each of the $2m$ arcs $\{|my-k\pi|<\alpha\}$ taken modulo $2\pi$ (the arc around $0$ wraps around).
- [A continuous function whose zeros are all downward crossings has at most one zero on an interval](../../../real-functions/differential-calculus/a-function-crossing-zero-only-downward-has-at-most-one-zero.md): at most one zero of $f'$ in each arc.
- [Strict second-derivative test, maximum version](../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-max-of-deriv-deriv-neg.md): $f''<0$ gives a strict local maximum.
- [Strict second-derivative test, minimum version](../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md): $f''>0$ gives a strict local minimum.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
