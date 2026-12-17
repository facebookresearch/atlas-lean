# Uniform coefficient transfer for power remainders

Let $(f_u)_{u\in U}$ be a family of functions holomorphic on a common [Delta domain](../../singularity-analysis/transfer-theorems/delta-domain.md) $\Delta$ at $1$, indexed by a set $U$, and use the principal power $(1-z)^{-\alpha}$ on $\Delta$. Suppose that

$$
|f_u(z)|\le K(u)\left|(1-z)^{-\alpha(u)}\right|,\qquad z\in\Delta,\ u\in U,
$$

where $0\le K(u)\le K$ and $|\alpha(u)|\le A$ for all $u\in U$, and let $B$ be a real number with $\operatorname{Re}\alpha(u)\le-B$ for all $u\in U$. Then there is a constant $\lambda$, computable from $A$, $B$ and $\Delta$, such that for all $u\in U$ and all sufficiently large $n$, the Taylor coefficients at $0$ satisfy

$$
\left|[z^n]f_u(z)\right|\le\lambda K n^{-B-1}.
$$

## Expansion

- A good expansion adds a page, from a source that settles it, for the step that turns the bound of [A complex power of $1-z$ is bounded by its real-exponent power on the transfer contour](algebraic-power-bound-on-the-transfer-contour.md) on the transfer contour, whose real exponent $-\operatorname{Re}\alpha(u)$ varies with $u$ in a bounded interval, into a bound for the coefficient integral with a constant uniform in that exponent, as the majorisations in the proof of [Big-O transfer in a Delta domain](../../singularity-analysis/transfer-theorems/big-o-transfer.md) do for a fixed exponent.

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [A complex power of $1-z$ is bounded by its real-exponent power on the transfer contour](algebraic-power-bound-on-the-transfer-contour.md)
- [Local contour bounds for Delta transfer](../../singularity-analysis/transfer-theorems/local-transfer-contour-bound.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../../../../Analysis/complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Lemma IX.2, Eqs. (52)–(55) and the concluding contour bound, printed pp. 668–669; §VI.3, Theorem VI.3 and its proof, printed pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf). The source's statement prints the bound as $\lambda K n^{B-1}$; its proof, which reaches (55) with $-\sigma(u)\ge B$ and then applies the majorisations of the proof of Theorem VI.3 (pp. 668–669), gives the exponent $-B-1$ stated here.
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), entries for p. 668 (the contour pieces and the constant factor $K$ in the final inequality) and p. 391.
