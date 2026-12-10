# Morse lemma (stability of quasi-geodesics)

In any $\delta$-hyperbolic geodesic metric space, every $(\lambda, \varepsilon)$-quasi-geodesic segment stays within a uniform Hausdorff distance $R(\delta, \lambda, \varepsilon)$ of every geodesic segment sharing its endpoints, independent of the segment's length.

**Theorem (Morse Lemma / Stability of Quasi-Geodesics).** For every $\delta \ge 0$, $\lambda \ge 1$, and $\varepsilon \ge 0$, there exists a constant $R = R(\delta, \lambda, \varepsilon) \ge 0$ such that for every $\delta$-hyperbolic geodesic metric space $(X, d)$, every $(\lambda, \varepsilon)$-quasi-geodesic segment $\gamma : [a, b] \to X$, and every geodesic segment $[\gamma(a), \gamma(b)]$ joining its endpoints, the Hausdorff distance satisfies

$$
d_{\mathrm{Haus}}\bigl(\gamma([a, b]),\, [\gamma(a), \gamma(b)]\bigr) \le R.
$$

That is, every point on $\gamma([a, b])$ lies within distance $R$ of $[\gamma(a), \gamma(b)]$, and every point on $[\gamma(a), \gamma(b)]$ lies within distance $R$ of $\gamma([a, b])$.

**Proof outline.** Increasing $\delta$ to $\delta' = \max(\delta, 1) > 0$ without loss of generality, first replace $\gamma$ by a tame continuous $(\lambda, \varepsilon')$-quasi-geodesic $\tilde{\gamma}$ with the same endpoints whose subpath lengths are linearly bounded by chord lengths (Bridson–Haefliger, Lemma III.H.1.11). By Bridson–Haefliger Proposition III.H.1.6, for any continuous path $c$ of length $L$ joining the endpoints of a geodesic $[p, q]$ in a $\delta'$-slim space, every point on $[p, q]$ lies within distance $\delta' \log_2 L + 1$ of $c$. Taking a maximal subsegment of $[\gamma(a), \gamma(b)]$ at distance $\ge D$ from $\tilde{\gamma}$, connecting its endpoints to $\tilde{\gamma}$ by shortest segments of length $D$, and comparing the exponential lower bound $2^{(D - 1)/\delta'}$ on the length of the bypassing subpath of $\tilde{\gamma}$ against the tame linear upper bound yields a uniform bound $D \le D_0(\delta, \lambda, \varepsilon)$ for the distance from $[\gamma(a), \gamma(b)]$ to $\tilde{\gamma}$. Any maximal excursion of $\tilde{\gamma}$ outside the $D_0$-neighborhood of $[\gamma(a), \gamma(b)]$ then has endpoints within distance $2 D_0 + 1$ along $[\gamma(a), \gamma(b)]$, bounding its length and hence its distance from $[\gamma(a), \gamma(b)]$ uniformly in $(\delta, \lambda, \varepsilon)$.

## Background

- [Word-hyperbolicity is a quasi-isometry invariant](../hyperbolicity-is-a-quasi-isometry-invariant.md): primary application of the Morse lemma to quasi-isometries between Cayley graphs.

## Depends on

- [Quasi-geodesics in metric spaces](quasi-geodesics-in-metric-spaces.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)

## Proof depends on

- [Quasi-geodesics in metric spaces](quasi-geodesics-in-metric-spaces.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Proposition III.H.1.6, Theorem III.H.1.7, and Lemma III.H.1.11.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 7.2.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 7 (Section 7.3).
