# For a locally finite measure on the line, the squared sinc kernel at scale $T$ has row integrals at most six times the supremum of the masses of intervals of length $1/T$

Let $\mu$ be a locally finite positive Borel measure on $\mathbb R$, $T>0$, and $M_T=\sup_{a\in\mathbb R}\mu([a,a+1/T])\in[0,\infty]$. Let $s(u)=\sin^2(Tu)/(Tu)^2$ for $u\ne0$ and $s(0)=1$.

**Lemma.** For every $x\in\mathbb R$,

$$
\int s(x-y)\,d\mu(y)\le\Bigl(2+2\sum_{k\ge1}k^{-2}\Bigr)M_T\le6M_T .
$$

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for summing integrals over a countable partition of the line into intervals.
- $0\le s\le1$, $s(u)\le(T|u|)^{-2}$ for $u\ne0$, and $\sum_{m\ge1}m^{-2}\le2$ (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
