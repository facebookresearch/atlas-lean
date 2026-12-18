# Bounds for the norm of the theta function

Let $g \ge 1$. Let $\mathfrak{S}_g$ be the Siegel upper half space, the symmetric $g \times g$
complex matrices $\tau$ whose imaginary part $Y = \operatorname{Im} \tau$ is positive definite, and
$\mathfrak{F}_g \subseteq \mathfrak{S}_g$ Siegel's fundamental domain, the points of $\mathfrak{S}_g$
satisfying Pazuki's conditions S. 1–S. 3 (§2.1, p. 25). For $\tau \in \mathfrak{S}_g$ and $z \in \mathbb{C}^g$
with $y = \operatorname{Im} z$, let

$$\lVert \theta \rVert(\tau, z) = \det(Y)^{1/4} \exp\bigl( -\pi \, {}^t y \, Y^{-1} y \bigr) \,
|\vartheta(z; \tau)|$$

be the norm of the
[Riemann theta function](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md)
$\vartheta(z; \tau)$ (Pazuki's $\theta(\tau, z)$). Then for every $\tau \in \mathfrak{F}_g$ and every
$z \in \mathbb{C}^g$,

$$\lVert \theta \rVert^2(\tau, z) \le c(g) \bigl( \det(\operatorname{Im} \tau) \bigr)^{1/2},
\qquad c(g) = \Bigl( 2 + \frac{2}{3^{1/4}} \, 2^{g^3/4} \Bigr)^g.$$

In particular, for every even integer $r > 0$ and every $\tau \in \mathfrak{F}_g$, with
$\mathcal{Z}_r(\tau) = \frac{1}{r}(\mathbb{Z}^g + \tau \mathbb{Z}^g) / (\mathbb{Z}^g + \tau
\mathbb{Z}^g)$,

$$\frac{g}{4} \log 2 \le \frac{1}{2} \log \Bigl( 2^{g/2} \sum_{e \in \mathcal{Z}_r(\tau)} \lVert
\theta \rVert^2(\tau, e) \Bigr) - \frac{1}{4} \log \det(\operatorname{Im} \tau) \le \frac{1}{2} \log
c(g) + \frac{g}{4} \log 2 + g \log r,$$

the upper bound from the bound above applied to the $r^{2g}$ terms, and the lower bound from
Pazuki's Proposition 5.5 (i): for every $\tau \in \mathfrak{S}_g$, $\max_{e \in \mathcal{Z}_r(\tau)}
\lVert \theta \rVert^2(\tau, e) \ge (\det(\operatorname{Im} \tau))^{1/2}$, which is
`Siegel.det_rpow_le_sup'_thetaNorm_sq`, with the maximum taken over the $r^{2g}$ points
$\frac{1}{r}(\tau a + b)$, $a, b \in \{0, \dots, r - 1\}^g$. The bound above is Pazuki's
Proposition 5.5 (ii), with his constant $c(g)$, for every $g \ge 1$.

## Expansion

For the pointwise upper bound, state and link Lemma 3.4 of S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160. Derive the displayed $c(g)$ in Pazuki’s normalization by combining equations (14), p. 101, and (17), p. 103, of P. Graftieaux, *Formal groups and the isogeny theorem*, Duke Math. J. 106 (2001), 81–121, as indicated in the proof of Proposition 5.5(ii).

## Depends on


- [Riemann Theta](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md),
  for the Riemann theta function in $\lVert \theta \rVert$
- [Siegel’s fundamental domain in Pazuki’s normalization](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md)
- [The norm of the theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/theta-norm.md)
- [The norm of the theta function is invariant under the lattice $\mathbb Z^g + \tau \mathbb Z^g$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/theta-norm-add-lattice.md)

## Proof depends on

- [The sum of the squared theta norms at the points $e(a, b)$ is at least $(\det \operatorname{Im} \tau)^{1/2}$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/det-rpow-le-sum-theta-norm-sq.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §2.1, pp. 24–25 ($\mathfrak{S}_g$, $\mathfrak{F}_g$ and the
  norm $\lVert \theta \rVert$); Proposition 5.5, p. 41, with its proof, pp. 41–42; the numbering
  agrees with arXiv:0907.1458v2. (not read; unverified)
