# Point height on a regular model of the same curve

Let $K$ be a number field with a fixed embedding into $\overline{\mathbb Q}$, let $S=\operatorname{Spec}\mathcal O_K$, and let $X_K$ be a smooth projective geometrically connected curve over $K$ of genus at least one. Suppose $X_K$ has a semistable minimal regular model $\mathcal X$ over $S$.

Let $\mathcal Y$ be any arithmetic surface over $S$ with the same generic fibre $X_K$. Thus $\mathcal Y$ is integral and regular, flat and projective over $S$ of relative dimension one, with geometrically connected fibres. Let $b$ be a point of $X_K$ rational over $K$, with sections $P$ of $\mathcal X$ and $Q$ of $\mathcal Y$ induced by $b$.

For each model $\mathcal Z$, write $\omega_{\mathcal Z/S}$ for its relative dualizing sheaf with the Arakelov metric at every complex embedding of $K$. Write $(R,\omega_{\mathcal Z/S})$ for the Arakelov intersection with a section $R$, equivalently the arithmetic degree of $R^*\omega_{\mathcal Z/S}$ with the pulled-back metric. Then the point height satisfies

$$
h(b)=\frac{(P,\omega_{\mathcal X/S})}{[K:\mathbb Q]}
\le \frac{(Q,\omega_{\mathcal Y/S})}{[K:\mathbb Q]}.
$$

## Depends on

- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md), for the minimal model and the normalization of $h(b)$
- [Arakelov metrics](../../arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-metrics.md)
- [Admissible Hermitian line bundles and Arakelov divisors on an arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Arakelov intersection pairing on an arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md)

## Proof depends on

- [Factorization over the minimal regular model](factorization-over-the-minimal-regular-model.md)
- [Section pairing under one blow-up of an arithmetic surface](section-pairing-under-one-blow-up.md)

## Expansion

Compatibility of the sections induced by one generic point throughout a finite factorization, and the comparison of the endpoint pairings with the common field-degree normalization.

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf), *Algebra & Number Theory* 8 (2014), 89–140, §2.2, pp. 95–97 (arithmetic surfaces and the pairing with a section), §2.3, pp. 97–98 (minimal model and point height), and Lemma 2.3.1 and its proof, p. 99 (comparison).
