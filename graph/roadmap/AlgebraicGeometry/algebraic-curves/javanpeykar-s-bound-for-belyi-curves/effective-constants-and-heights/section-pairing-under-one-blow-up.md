# Section pairing under one blow-up of an arithmetic surface

Let $K$ be a number field, $S=\operatorname{Spec}\mathcal O_K$, and $f:\mathcal V\to\mathcal U$ the blow-up of a regular arithmetic surface over $S$ at a closed point, with exceptional divisor $E$. Assume the smooth geometrically connected generic fibre has genus at least one. Write $Q$ and $P=f\circ Q$ for the sections of $\mathcal V$ and $\mathcal U$ induced by the same $K$-rational point. Give the relative dualizing sheaves their Arakelov metrics and give $\mathcal O(E)$ the metric for which its canonical section has norm one on the complex fibres.

There is an isometry

$$
\omega_{\mathcal V/S}\simeq f^*\omega_{\mathcal U/S}\otimes\mathcal O(E).
$$

For the Arakelov pairing of a section with a metrized line bundle and the finite intersection with $E$ one has

$$
(Q,\omega_{\mathcal V/S})=(P,\omega_{\mathcal U/S})+(Q,E)_{\mathrm{fin}}\ge (P,\omega_{\mathcal U/S}).
$$

## Depends on

- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- [Arakelov metrics](../../arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-metrics.md)
- [Admissible Hermitian line bundles and Arakelov divisors on an arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Arakelov intersection pairing on an arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md)

## Proof depends on

- [Invariance of the Arakelov pairing under linear equivalence](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [Relative dualizing discrepancy at a closed point](relative-dualizing-discrepancy-at-a-closed-point.md)
- [Exceptional intersection of a section at a closed point](exceptional-intersection-of-a-section-at-a-closed-point.md)
- The Arakelov metric on the canonical bundle of a compact Riemann surface is preserved by biholomorphisms, by invariance of the normalized Green function.

## Expansion

Check the normalization of the section pairing against the source. The rational dualizing identification has divisor $E$, so it gives the line bundle isomorphism sending the canonical section of $\mathcal O(E)$ to that identification in the quotient of the two dualizing bundles. Over each complex embedding the blow-up identifies the two curves. The identification preserves the canonical metrics, and the exceptional section has norm one, giving an isometry. Apply the section formula to $\omega_{\mathcal U/S}$: the increase is zero or the logarithm of the norm of the prime below the centre.

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf), *Algebra & Number Theory* 8 (2014), 89–140, proof of Lemma 2.3.1, p. 99, the admissible line bundle identity and the comparison for successive sections.
