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

## Expansion

Logarithm branches on overlapping discs along a circular arc.

## Sources

- Mathlib, [`Complex.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L30-L31) and [`Complex.exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62-L63), for the definitions only. The monodromy formula is derived here.
