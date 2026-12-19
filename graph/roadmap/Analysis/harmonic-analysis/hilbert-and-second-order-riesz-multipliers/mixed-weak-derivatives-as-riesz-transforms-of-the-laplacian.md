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
- [Angular-frequency Fourier transform in square mean](../modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md): use the unitary angular convention with phase $e^{-ik\cdot x}$.
- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): here $H^2=W^{2,2}$ in the weak derivative sense.
- [Weak derivative of order `m` on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Weak Laplacian on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the weak $H^2$ hypothesis gives $|k|^2\widehat f\in L^2$ and $\widehat{\Delta f}=-|k|^2\widehat f$.
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/weighted-fourier-realization.md): the condition $|k|^2\widehat f\in L^2$ places $f$ in the Fourier Sobolev space of order two.
- [Fourier formula for weak derivatives in $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/fourier-formula-for-weak-sobolev-derivatives.md): for $\alpha=e_p+e_q$ the symbol is $-k_pk_q$, including $-k_p^2$ when $p=q$.
- [Bounded Fourier symbols give translation-invariant operators on Euclidean L²](bounded-fourier-symbols-on-euclidean-l2.md): extend the symbol by zero at the origin to obtain a bounded measurable symbol.
- [Norm bound for multiplication operators on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md): use $|k_p k_q|\le |k|^2$ for the multiplication operator.
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): injectivity gives equality in $L^2$ from equality of the transforms. Rescale the cycle frequency $\xi$ to $k=2\pi\xi$ for the angular convention.
- [Haar measure of a dilate](../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md): dilating $\{0\}$ by zero leaves it unchanged and multiplies its volume by $0^n=0$, since $n\ge1$.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific, 2001, [§11.9, Example 11.44, p. 316](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=30) for the multiplier, bound and recovery formula. For the square-integrable interpretation see [the paragraph before Definition 11.38, p. 313](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=27) and [Example 11.39, p. 314](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=28) for the constant-coefficient symbol. See also [§11.5, (11.18) and Proposition 11.25(b), (11.20), pp. 301–302](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=15) for the normalization and differentiation on Schwartz tests, and [Theorem 11.37, p. 312](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=26) for Plancherel.
- Mathlib, [`MeasureTheory.Measure.IsAddHaarMeasure.nullSingletonClass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Measure.lean#L938-L953) (additive instance) and [`MeasureTheory.measure_singleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean#L28-L31) for the singleton at zero.
