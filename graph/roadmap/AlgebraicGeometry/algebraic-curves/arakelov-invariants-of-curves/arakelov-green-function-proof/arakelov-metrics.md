# Arakelov metrics

Let $X$ be a compact connected Riemann surface of positive genus, with Arakelov–Green function $G$
([Arakelov's theorem](arakelov-s-theorem.md)) and Arakelov form $\mu$.

- For a point $P$ of $X$, the metric on $\mathcal{O}_X(P)$ with $\lVert s \rVert(Q) = G(P, Q)$ for
  the canonical section $s$ is smooth, with curvature form $\mu$.
- The metric on $\mathcal{O}_{X \times X}(\Delta_X)$ with $\lVert s \rVert(P, Q) = G(P, Q)$ for the
  canonical section, restricted to the diagonal through the adjunction isomorphism
  $\mathcal{O}_{X \times X}(-\Delta_X)|_{\Delta_X} \cong \Omega^1_X$, gives a metric $\lVert \cdot
  \rVert_{\mathrm{Ar}}$ on $\Omega^1_X$, the Arakelov metric. It is smooth, and its curvature form
  is a multiple of $\mu$.
- In a local coordinate $z$ at a point $a$, $-\log \lVert dz \rVert_{\mathrm{Ar}}(a) = \lim_{b \to
  a} \bigl( \mathrm{gr}_X(a, b) - \log \lvert z(a) - z(b) \rvert \bigr)$, with $\mathrm{gr}_X = \log
  G$ ([two normalizations](green-function-normalizations.md)).

## Depends on

- [Arakelov's theorem on the Green function](arakelov-s-theorem.md)
- [Two normalizations of the Arakelov–Green function](green-function-normalizations.md), for
  $\mathrm{gr}_X$

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

- Prove that for every divisor $D$ on $X$ the metric on $\mathcal{O}_X(D)$ with $\log \lVert 1 \rVert(Q) = \mathrm{gr}_X(D, Q)$ away from the support of $D$ has curvature form a multiple of $\mu$ (stated without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Define the Arakelov metric $\lVert \cdot \rVert_{\mathrm{Ar}}$ on $\Omega^1_X$ as the metric that makes the adjunction isomorphism $\mathcal{O}_{X \times X}(-\Delta_X)|_{\Delta_X} \cong \Omega^1_X$ an isometry, for the metric $\lVert 1_{\Delta_X} \rVert(P, Q) = G(P, Q)$ on $\mathcal{O}_{X \times X}(\Delta_X)$ (de Jong, 2004, arXiv:math/0312357v2, Section 2).
- Prove that the curvature form of $\lVert \cdot \rVert_{\mathrm{Ar}}$ is a multiple of $\mu$ (used without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1, citing S. Ju. Arakelov, *An intersection theory for divisors on an arithmetic surface*, 1974).
- Prove that the metric $\lVert \cdot \rVert_{\mathrm{Ar}}$ on $\Omega^1_X$ is smooth (not covered in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that for a local coordinate $z$ at a point $a$ of $X$, $-\log \lVert dz \rVert_{\mathrm{Ar}}(a) = \lim_{b \to a} \bigl( \mathrm{gr}_X(a, b) - \log \lvert z(a) - z(b) \rvert \bigr)$ (stated without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that the metric on $\mathcal{O}_X(P)$ with $\lVert s \rVert(Q) = G(P, Q)$ for the canonical section $s$ is smooth (not covered in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that the curvature form of the metric on $\mathcal{O}_X(P)$ is exactly $\mu$ (not covered in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).

## Sources

- R. de Jong, *Arakelov invariants of Riemann surfaces*, Doc. Math. 10 (2005), 311–329, <https://doi.org/10.4171/dm/190>, §1, p. 312.
- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §2.1, p. 94 (the formula for $\lVert dz \rVert_{\mathrm{Ar}}$).
- arXiv:math/0312357v2 (2004), read; published as R. de Jong, *Arakelov invariants of Riemann surfaces*, Doc. Math. 10 (2005), 311–329. arXiv:1403.6404v1 (2014), read; published as A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140. The step locators follow these arXiv versions.
