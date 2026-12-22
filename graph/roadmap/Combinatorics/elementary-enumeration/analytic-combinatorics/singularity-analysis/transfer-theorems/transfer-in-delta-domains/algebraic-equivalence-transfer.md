# Transfer of an algebraic asymptotic equivalent

Let $F$ be holomorphic on a Delta domain $D$ at $1$ and take $a\in\mathbb R\setminus\{0,-1,-2,\ldots\}$. Use the algebraic model $(1-w)^{-a}$ with its branch equal to $1$ at $0$. Suppose

$$
 \frac{F(w)}{(1-w)^{-a}}\longrightarrow 1\qquad(w\longrightarrow1,\ w\in D).
$$

Then its ordinary Taylor coefficients satisfy

$$
 [w^n]F(w)\sim \frac{n^{a-1}}{\Gamma(a)}\qquad(n\longrightarrow\infty),
$$

where equivalence means that the ratio tends to $1$, and $n^{a-1}$ uses real $\log n$.

## Depends on

- [Delta domains](delta-domain.md)
- [Algebraic and logarithmic model functions](../algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [The complex gamma function has no zeros away from its poles](../../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Coefficient expansion of an algebraic power](../algebraic-power-coefficients.md)
- [Little-o transfer in a Delta domain](little-o-transfer-in-a-delta-domain.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, Corollary VI.1, p. 392](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, entry numbered p. 390, restricting the exponent in Corollary VI.1 to be real](https://ac.cs.princeton.edu/errata).
