# Height bound for points of a Belyi curve above small rational numbers

For a nonzero rational number $a=p/q$ with coprime integers $p,q$ and $q>0$, put $h_{\mathrm{naive}}(a)=\log\max(\lvert p\rvert,q)$. Let $Y$ be a smooth projective connected curve over $\overline{\mathbb Q}$ of genus $g\ge 1$. Let $\pi:Y\to\mathbb P^1_{\overline{\mathbb Q}}$ be a finite morphism of degree $d$ unramified outside $\{0,1,\infty\}$.

For every rational number $0<a\le 2/3$ and every $b\in Y(\overline{\mathbb Q})$ with $\pi(b)=a$, Javanpeykar's Theorem 4.5.1 states the following bound for the Arakelov height of $b$:

$$
h(b)\le 3\,h_{\mathrm{naive}}(a)\,d^2 + 6378031\,\frac{d^5}{g}.
$$

## Depends on

- [Belyi map](../is-belyi-map.md)
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md), for the height of a point

## Proof depends on

- [Models of covers of the projective line with small vertical branch locus](../belyi-covers-and-their-models/wild-models-of-covers.md)
- [Point height on a regular model of the same curve](point-height-on-a-regular-model.md)
- [Finite contribution on the resolved Belyi model](finite-contribution-on-the-belyi-model.md)
- [Archimedean estimate in the Belyi height argument](archimedean-estimate-in-the-belyi-height-argument.md)
- [`g ≤ deg π` for a map ramified above three points](../belyi-covers-and-their-models/genus-le-degree-of-riemann-hurwitz.md)

## Expansion

The decomposition of the normalized section pairing into its finite and archimedean contributions, the full-range estimate missing for the archimedean term, and the Riemann–Hurwitz hypotheses for the three marked fibres.

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf), *Algebra & Number Theory* 8 (2014), 89–140, §4.5, definition of the logarithmic height and Theorem 4.5.1 with proof, pp. 120–122. The comparison on the resolution is on p. 121; the auxiliary estimates are Proposition 4.2.4 and Lemma 4.4.1.
