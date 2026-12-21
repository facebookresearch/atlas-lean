# Recovering second partial derivatives from the Laplacian by Riesz multipliers

Fix coordinate indices $1\le p,q\le n$ on $\mathbb R^n$. The second-order Riesz operator $R_{pq}$ acts on $L^2(\mathbb R^n)$ by the Fourier symbol

$$ m_{pq}(k)=\frac{k_pk_q}{|k|^2}\quad(k\ne0). $$

The value at zero may be omitted since the symbol is used almost everywhere. Because $|m_{pq}|\le1$, $R_{pq}$ is bounded on $L^2$. For $f\in H^2(\mathbb R^n)$, with all derivatives of order at most two taken weakly in $L^2$, it recovers the mixed derivative by

$$\partial_p\partial_q f=R_{pq}(\Delta f),\qquad \Delta f=\sum_{j=1}^n\partial_j^2 f,$$

as an equality of square-integrable functions (up to almost-everywhere equality).

## Depends on

- [Fourier multiplier on its maximal $L^2$ domain](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md)
- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Weak derivative of order `m` on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Weak Laplacian on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Bounded Fourier symbols give translation-invariant operators on Euclidean L²](bounded-fourier-symbols-on-euclidean-l2.md): multiplication by the bounded symbol acts on square-integrable functions.
- [Norm bound for multiplication operators on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md): the multiplier bound uses $|k_p k_q|\le |k|^2$.
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): equality of the Fourier transforms gives equality in $L^2$; the Laplacian and the mixed derivative have symbols $-|k|^2$ and $-k_pk_q$, respectively.

## Expansion

Attach the square-integrable derivative criterion preceding Definition 11.38, p. 313, and the constant-coefficient symbol rule in Example 11.39, p. 314, for the application in Example 11.44.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §11.9, Example 11.44, p. 316](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=30), states the Riesz symbol, its bound and recovery identity. For its $L^2$ derivative interpretation see [the paragraph before Definition 11.38, p. 313, and Example 11.39, p. 314](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=27); Proposition 11.25(b), (11.20), pp. 301–302, gives the derivative rule on Schwartz tests.
