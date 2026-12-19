# Termwise differentiation of a real Fourier series

Let $L>0$ and let $f$ be a continuous real function of period $2L$. Suppose $f$ and its derivative on the smooth pieces are piecewise smooth: on one period take a finite subdivision on whose open pieces $f$ is twice continuously differentiable, with finite one-sided limits of $f'$ and $f''$ at the ends of each piece. Write $q_n=n\pi/L$ and write the real Fourier series of $f$ as

$$\frac{a_0}{2}+\sum_{n=1}^{\infty}\bigl(a_n\cos(q_nt)+b_n\sin(q_nt)\bigr).$$

At every point $t$ where $f'$ exists and is continuous, differentiating the modes gives the pointwise sum

$$f'(t)=\sum_{n=1}^{\infty}q_n\bigl(b_n\cos(q_nt)-a_n\sin(q_nt)\bigr).$$

Continuity of $f$ itself is a hypothesis: corners are allowed, jumps of $f$ are not. The equality with $f'(t)$ does not assign a classical derivative to a corner.

The coefficients are $a_n=L^{-1}\int_{-L}^L f(t)\cos(n\pi t/L)\,dt$ for $n\ge0$ and $b_n=L^{-1}\int_{-L}^L f(t)\sin(n\pi t/L)\,dt$ for $n\ge1$ (Lebl, p. 208).

## Depends on

- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the extra derivatives are taken on the open pieces of the period.
- [Is Piecewise Continuous](../../../../../../Biology/systems-biology/cell-and-tissue-dynamics/cellular-and-biochemical-dynamics/optimal-enzyme-allocation-in-metabolic-pathways/is-piecewise-continuous.md): use the finite-partition, one-sided-limit condition in one scalar component, after translating the period interval.
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the time variable is real.
- [Symmetric Fourier partial sums](../../../convergence-of-fourier-series/fourier-partial-sum.md): in the real series, each nonzero frequency and its negative form one sine–cosine pair, with the argument rescaled for period $2L$.
- [Convergence of a series in order](../../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): sum those pairs in increasing $n$.

## Proof depends on

- [Derivative function of a sealed-end mode](../../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/deriv-cos-mode.md): the derivative of the cosine term has multiplier $-q_n$ and a sine factor.
- [Pointwise derivative of a Dirichlet sine eigenfunction](../../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-has-deriv-at.md): rescaling the argument by $1/L$ and removing the normalization gives the factor $q_n\cos(q_nt)$.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../convergence-of-fourier-series/dirichlet-pointwise-convergence.md): the pointwise convergence input for the differentiated series; the steps connecting it to Lebl's hypotheses are in the Expansion.

## Expansion

The [cubic-decay sine series](derivative-of-the-cubic-decay-sine-series.md) illustrates the sine-to-cosine multiplier in a case where the derivative is continuous everywhere. The general argument still needs to identify the derivative’s Fourier coefficients across the finitely many joins, including the zero mode, and verify that the piecewise derivative has bounded variation before applying Dirichlet–Jordan.

## Related topics

- [Coefficient identity for a $C^1$ periodic function](../../../absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md): this identifies individual complex coefficients for an everywhere differentiable function, not the pointwise sum of the differentiated real series.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.3.3, Theorem 4.3.2 and its continuity qualification, p. 212; §4.3.2, Theorem 4.3.1 and the definition of piecewise smoothness, p. 211; §4.3.1, p. 208, for the real coefficient convention.
