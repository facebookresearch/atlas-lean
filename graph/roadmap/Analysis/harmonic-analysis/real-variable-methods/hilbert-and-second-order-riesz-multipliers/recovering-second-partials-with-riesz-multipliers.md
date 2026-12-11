# Recovering second partial derivatives from the Laplacian by Riesz multipliers

Fix coordinate indices $1\le p,q\le n$ on $\mathbb R^n$. The second-order Riesz operator $R_{pq}$ acts on $L^2(\mathbb R^n)$ by the Fourier symbol

$$ m_{pq}(k)=\frac{k_pk_q}{|k|^2}\quad(k\ne0). $$

The value at zero may be omitted since the symbol is used almost everywhere. Because $|m_{pq}|\le1$, $R_{pq}$ is bounded on $L^2$. For a differentiable $L^2$ function whose indicated second derivatives exist in the $L^2$ sense, it recovers the mixed derivative by

$$\partial_p\partial_q f=R_{pq}(\Delta f),\qquad \Delta f=\sum_{j=1}^n\partial_j^2 f,$$

as an equality of square-integrable functions (up to almost-everywhere equality).

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md)
- [Multiplication operator on $L^2$](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md)
- [Mixed Partial](../../../distributions/spaces-of-test-functions/mixed-partial.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the Euclidean metric and the positive sum of second derivatives, not its negative.

## Proof depends on

- [Bounded Fourier symbols give translation-invariant operators on Euclidean L²](bounded-fourier-symbols-on-euclidean-l2.md): multiplication by the bounded symbol acts on square-integrable functions.
- [Norm bound for multiplication operators on L²](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md): the multiplier bound uses $|k_p k_q|\le |k|^2$.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): equality of the Fourier transforms gives equality in $L^2$; the Laplacian and the mixed derivative have symbols $-|k|^2$ and $-k_pk_q$, respectively.

## Expansion

Attach the Fourier rule for the two derivatives and for their sum in the stated square-integrable setting, as used in Examples 11.39 and 11.44, pp. 314 and 316.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=30), §11.9, Example 11.44, p. 316; Example 11.39, p. 314, gives the polynomial symbol rule, following the derivative formula (11.20) in Proposition 11.25, pp. 301–302.
