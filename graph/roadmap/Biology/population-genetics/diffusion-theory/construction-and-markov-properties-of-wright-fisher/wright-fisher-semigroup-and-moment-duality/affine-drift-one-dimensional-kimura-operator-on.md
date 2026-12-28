# Kimura operators with affine drift are twice the mutation generator

Let $b(x) = b_0 + b_1 x$ with $b(0) = b_0 \ge 0 \ge b(1) = b_0 + b_1$, and let $K_b f = x(1 - x) f'' + b f'$ act on real polynomials. Then

$$K_b x^n = n(n - 1 + b_0)\, x^{n-1} - n(n - 1 - b_1)\, x^n ,$$

so $K_b$ maps the polynomials of degree at most $n$ into themselves and is triangular in the monomial basis. With $\theta_1 = b(0)$ and $\theta_2 = -b(1)$,
both nonnegative exactly under the inward condition above, $K_b = 2L$ on polynomials, where $L$ is the [canonical generator](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md) with zero selection,
$Lf = \frac12 x(1 - x) f'' + \frac12(\theta_1 - \theta x) f'$, $\theta = \theta_1 + \theta_2$. The degree-$n$ diagonal entry is $-n(n - 1 + \theta) = -2\lambda_n$, matching, when $\theta_1, \theta_2 > 0$, the [monomial identity](../../wright-fisher-diffusion-with-mutation/mutation-generator-on-monomials.md) of $L$; for
$b = 0$, $K_0 = 2L_0$. On each finite-dimensional space of polynomials of degree at most $n$, the matrix exponentials satisfy $e^{tK_b} = e^{2tL}$ for all $t\ge0$.

## Depends on

- [Generator of the Wright–Fisher diffusion with selection and mutation](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)
- [Wright–Fisher generator with two-way mutation](../../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Neutral Wright–Fisher generator $L_0$ on polynomials](poly-generator.md)
- [Upper triangularity as block triangularity with singleton blocks in index order](../../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/block-upper-triangular-matrices/zeros-across-strictly-lower-block-labels.md)
- [Operator exponential on a real Banach space](../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)

## Proof depends on

- [Equality of the zero-selection generator and the mutation generator](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-zero-left.md)
- [Monomial action and triangularity of the mutation generator for $\theta_1,\theta_2>0$](../../wright-fisher-diffusion-with-mutation/mutation-generator-on-monomials.md)
- [Equality of the mutation generator at zero rates and the neutral generator](../../wright-fisher-diffusion-with-mutation/mutation-generator-zero-zero.md)
- [Agreement of the polynomial and function versions of the neutral generator](eval-poly-generator.md)
- [Action of the neutral generator on monomials](../wright-fisher-diffusion/generator-pow.md)
- [Derivative of a polynomial function as the evaluation of its formal derivative](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Coefficients of the formal derivative](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)

## Expansion

- The monomial coefficients and upper triangular restriction of $L$ to each space of polynomials of degree at most $n$ when one or both mutation rates vanish.
- The identity $K_b=2L$ on each invariant space for every inward affine drift, the monomial identity for $K_b$ and the resulting matrix-exponential identity $e^{tK_b}=e^{2tL}$.

The statement is algebraic; relating $e^{tL}$ to the transition semigroup of the diffusion is a separate result.

## Sources

- R. C. Griffiths and D. Spanò, "Diffusion processes and coalescent trees", arXiv:1003.4650 (2010) (context only). The coefficient identity is computed above.
