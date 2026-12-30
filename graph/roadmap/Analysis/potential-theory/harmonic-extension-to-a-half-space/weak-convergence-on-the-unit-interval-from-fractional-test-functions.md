# Finite positive measures on the unit interval with bounded masses converge against all continuous functions once they converge against every function $q\mapsto1/(1+hq)$ with $h>-1$

Let $(\tau_j)$ be finite positive Borel measures on $[0,1]$ indexed along a filter, such that some finite $M$ satisfies $\tau_j([0,1])\le M$ eventually along the filter, and let $\tau$ be a finite positive Borel measure on $[0,1]$.

**Lemma.** If

$$
\int_{[0,1]}\frac{d\tau_j(q)}{1+hq}\longrightarrow\int_{[0,1]}\frac{d\tau(q)}{1+hq}\qquad\text{for every real }h>-1,
$$

then $\int f\,d\tau_j\to\int f\,d\tau$ for every continuous $f:[0,1]\to\mathbb R$. The test $h=0$ is the constant $1$, so the convergence of the tests already gives such an eventual bound $M$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), with real scalars, for uniform density of a real separating subalgebra containing the constants.
- For distinct $a,b$, $\frac{1}{(1+aq)(1+bq)}=\frac{1}{a-b}\Bigl(\frac{a}{1+aq}-\frac{b}{1+bq}\Bigr)$, and the test functions depend continuously on $h$ in the uniform norm (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
