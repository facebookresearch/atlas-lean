# Freedman-He-Wang Mobius Energy Theorem

The Mobius energy of a closed space curve is at least $4$, with equality exactly for round circles; it is invariant under Mobius transformations, controls the average crossing number, and every prime knot type contains an energy-minimizing curve.

Let $\gamma : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$ be a closed rectifiable curve that is absolutely continuous with $|\gamma'| > 0$ almost everywhere, of length $\ell > 0$. For $s, t \in \mathbb{R}/\mathbb{Z}$ let $D(s,t)$ be the length of the shorter arc of $\gamma$ between $\gamma(s)$ and $\gamma(t)$. The Mobius energy is

$$
E(\gamma) = \int_{\mathbb{R}/\mathbb{Z}} \int_{\mathbb{R}/\mathbb{Z}} \left( \frac{1}{|\gamma(s) - \gamma(t)|^2} - \frac{1}{D(s,t)^2} \right) |\gamma'(s)|\, |\gamma'(t)|\, ds\, dt \in [0, \infty],
$$

which is independent of the parametrization. If $E(\gamma) < \infty$ then $\gamma$ is injective, so it represents a knot type. The average crossing number $\bar c(\gamma)$ is the mean, over directions $\nu \in S^2$ with the normalized area measure, of the number of crossings of the projection of $\gamma$ along $\nu$.

**Theorem.** (a) $E(\gamma) \ge 4$ for every such curve, with equality if and only if $\gamma$ parametrizes a round circle. (b) If $T$ is a Mobius transformation of $\mathbb{R}^3 \cup \{\infty\}$ with $\infty \notin T(\gamma)$, then $E(T \circ \gamma) = E(\gamma)$. (c) $\bar c(\gamma) \le \frac{11}{12\pi} E(\gamma) + \frac{1}{\pi}$. (d) For each $M < \infty$ only finitely many knot types contain a curve with $E(\gamma) \le M$, and if $E(\gamma) < 6\pi + 4$ then $\gamma$ is unknotted. (e) For every prime knot type $K$ there is a curve $\gamma$ of type $K$ with $E(\gamma) = \inf \{ E(\eta) : \eta \text{ of type } K \}$.

## Context

Knot energies model the self-repulsion of charged or excluded-volume polymer rings and define canonical ideal shapes of molecular knots. Mobius invariance makes this energy the natural conformally invariant measure of knot complexity.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (b) follows by checking that the integrand measure is invariant under inversions, using the identity $|T x - T y| = |x - y| / (|x|\,|y|)$ for inversion in the unit sphere and the conformal change of arc-length; the energy is exactly invariant when the image stays bounded and drops by exactly $4$ when the image passes through infinity, which is the source of the constant in (a). Part (a) uses (b) to send a point of $\gamma$ to infinity and reduces the inequality to a positivity statement for the energy of an open curve, with equality forcing a straight line, which pulls back to a circle. Part (c) compares the Gauss-type integral counting crossings over directions with the energy density, and (d) combines (c) with the fact that finitely many knot types have bounded crossing number and that nontrivial knots have crossing number at least $3$. Part (e) is the direct method: energy-bounded curves have bi-Lipschitz control after reparametrization, minimizing sequences converge, and for prime types small knotted pieces cannot escape to a point because pulling them tight by Mobius rescaling would split off a nontrivial summand. Prerequisites are the inversion identity, the open-curve positivity estimate, the crossing integral bound, compactness of energy-bounded curves, and lower semicontinuity of $E$.

## Sources

- [M. H. Freedman, Z.-X. He, Z. Wang, Mobius energy of knots and unknots, Annals of Mathematics 139 (1994) 1-50](https://doi.org/10.2307/2946626)
