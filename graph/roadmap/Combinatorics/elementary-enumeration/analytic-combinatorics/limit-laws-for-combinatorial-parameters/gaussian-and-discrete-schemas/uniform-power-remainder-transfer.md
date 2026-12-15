# Uniform coefficient transfer for power remainders

Fix one domain $\Delta=\{|z|<R,\ z\ne1,\ |\arg(z-1)|>\phi\}$ with $R>1$ and $0<\phi<\pi/2$. Suppose all $F_u$ are holomorphic on $\Delta$, with the bounds

$$|F_u(z)|\le K(u)|(1-z)^{-a(u)}|,\qquad 0\le K(u)\le K,\quad |a(u)|\le A,\quad \Re a(u)\le b.$$

Here $K,A,b$ are common bounds and the power uses the principal logarithm of $1-z$. Then, uniformly in $u$, $|[z^n]F_u(z)|\le CK n^{b-1}$ for all sufficiently large $n$, with $C$ depending only on $A,b$ and $\Delta$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../../../../Analysis/complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Local contour bounds for Delta transfer](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/local-contour-bound-for-delta-transfer.md)
- [Uniform comparison of complex powers with real powers in a Delta domain](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/uniform-complex-power-comparison.md)

## Sources

The power of $n$ here follows the real-exponent transfer bound in the proof of Theorem VI.3. The sign of the exponent bound as printed in Lemma IX.2 does not match its displayed coefficient estimate; the cited p. 668 errata address other parts of that proof.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Lemma IX.2, Eqs. (52)–(55) and the concluding contour bound, pp. 668–669 (exponent taken from the proof); §VI.3, Theorem VI.3 and relevant contour estimates, pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), pp. 391 and 668, scaled side-integral factor and exponent, contour description and missing factor $K$.
