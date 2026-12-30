# Monodromy of the logarithm around zero

Let $c,a\in\mathbb C$ with $r=|a|>0$ and $|c|\ne r$. Let $g$ be a holomorphic germ at $z_0=c+a$ satisfying $\exp(g(z))=z$ near $z_0$. For any $k\in\mathbb Z$, the germ admits analytic continuation in $\mathbb C\setminus\{0\}$ along the loop

$$
\gamma(t)=c+a\exp(2\pi i k t),\qquad 0\le t\le 1.
$$

The returning germ at $z_0$ is $g+2\pi i k$ if $|c|<r$ and $g$ if $|c|>r$. This includes clockwise turns for $k<0$ and the constant loop for $k=0$.

## Depends on

- [Holomorphic Germs At](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)
- [Analytic continuation along a curve](../analytic-function-spaces/analytic-continuation-and-monodromy/analytic-continuation-along-a-curve.md)
- [Branch of the complex logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md)
- [Complex exponential in real coordinates](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Modulus of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Addition law for the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Fibres of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md)
- [Uniqueness of analytic continuation along a fixed curve](../analytic-function-spaces/analytic-continuation-and-monodromy/uniqueness-along-a-fixed-curve.md)
- [A chain of discs realizing a continuous logarithm](../analytic-function-spaces/analytic-continuation-and-monodromy/a-chain-of-discs-realizing-a-continuous-logarithm.md): realize the continuous logarithm along the circle by branches on overlapping discs.
- [The complex logarithm on the universal cover of the punctured plane](../riemann-sphere-and-multivalued-logarithm/logarithm-on-universal-cover.md): item 5: identify the initial and returning germs from their values on a common small disc.
- [Holomorphic functions are continuous](../cauchy-theory/cauchy-riemann-equations/holomorphic-implies-continuous.md): the principal logarithm is continuous on the slit plane and the exponential is continuous everywhere.
- [Multiplication in polar form](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): normalize the smaller term by the larger of $|a|$ and $|c|$.
- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): the normalized factors have distance less than one from $1$, hence positive real part.
- [Exponential of the principal logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/exponential-of-the-principal-logarithm.md): exponentiate the principal logarithms of the normalized factors.
- [Reciprocal of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md): exponentiate a difference by taking a quotient.
- [Value of the complex exponential at zero](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md): evaluate the starting phase.
- [Equality of complex exponential values](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md): the phase $2\pi i k$ has exponential one for every integer $k$.

## Expansion

Formalize the circular lift in the two regions $|c|<r$ and $|c|>r$, including
negative winding and the constant loop.

## Sources

- Mathlib, [`Complex.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L30-L31) and [`Complex.exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62-L63), for the definitions only. The monodromy formula is derived here.
