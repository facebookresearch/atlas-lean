# Compactly supported measures from resolvent samples at infinity

Let $\mu$ be a finite complex Borel measure supported on $[-R,R]$, with $R>0$. Let $m_j=\int x^j\,d\mu(x)$ for $j\ge0$, $M=|\mu|(\mathbb R)$, and use the resolvent convention $F(z)=\int (x-z)^{-1}\,d\mu(x)$ for $|z|>R$. These integrals are taken over $[-R,R]$, which carries $\mu$; there the integrands are bounded and continuous. Exact values of $F$ on any sequence $z_k\in\mathbb C$ with $|z_k|>R$ and $|z_k|\to\infty$ determine $\mu$ among finite complex Borel measures supported on $[-R,R]$. No angular or spacing condition on the samples is required.

More precisely, after $m_0,\ldots,m_{n-1}$ have been recovered, define

$$
 A_n(z)=-z^{n+1}\left(F(z)+\sum_{j=0}^{n-1}\frac{m_j}{z^{j+1}}\right),\qquad n\ge0,
$$

with an empty sum when $n=0$. Then, for $|z|>R$ and with the limit taken along the samples,

$$
 |A_n(z)-m_n|\le\frac{M R^{n+1}}{|z|-R},\qquad m_n=\lim_{k\to\infty}A_n(z_k).
$$

In particular two compactly supported finite complex Borel measures are equal if the differences of their transforms at the points $z_k$, for all large $k$ where both transforms are defined, are $o(|z_k|^{-N})$ as $k\to\infty$, for every positive integer $N$; here the transform of a measure supported on $[-R',R']$ is given by the formula for $F$, read over $[-R',R']$, for $|z|>R'$.

## Depends on

- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md): the total variation $|\mu|$ in $M$.
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): the integrals defining $m_j$ and $F$.

## Proof depends on

- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md)
- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md)

## Expansion

A good expansion links:

- a page stating the remainder identity $A_n(z)=m_n+\int x^{n+1}(z-x)^{-1}\,d\mu(x)$ for $|z|>R$, with the integral over $[-R,R]$;
- a page stating that a finite complex Borel measure supported on $[-R,R]$ whose moments all vanish is zero;
- a page stating that the transform and the moments of a compactly supported finite complex measure do not depend on the interval $[-R',R']$ carrying it over which they are computed;
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md);
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md);
- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md);
- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md);
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.62), printed p. 112, for the Borel transform convention, and §3.4, Problem 3.29, printed p. 128, for that transform on complex measures.

- B. Simon, *The classical moment problem as a self-adjoint finite difference operator*, Adv. Math. 137 (1998), 82–203; arXiv:math-ph/9906008v1, §4, Proposition 4.13 and (4.29), p. 42. For a probability measure these give the expansion on the imaginary axis, the finite geometric remainder identity and recovery of successive moments.

The explicit uniform bound away from the carrying interval, arbitrary sample sequences tending to infinity, extension to complex measures and the little-o uniqueness test along such a sequence are derived here.
