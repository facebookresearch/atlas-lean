# Bounds for the norm of the theta function

Let $g \ge 1$ and $r > 0$ an even integer, and for $\tau$ in the
[Siegel upper half space](../siegel-upper-half-space.md) $\mathfrak{S}_g$ let
$\mathcal{Z}_r(\tau) = \frac{1}{r}(\mathbb{Z}^g + \tau \mathbb{Z}^g) / (\mathbb{Z}^g + \tau
\mathbb{Z}^g)$. With the norm $\lVert \theta \rVert$ of the
[Riemann theta function](../riemann-theta-functions.md):

1. for every $\tau \in \mathfrak{S}_g$,

    $$\max_{e \in \mathcal{Z}_r(\tau)} \lVert \theta \rVert^2(\tau, e) \ge \bigl(
    \det(\operatorname{Im} \tau) \bigr)^{1/2};$$

2. for every $\tau$ in Siegel's fundamental domain $\mathfrak{F}_g$ and every $z \in \mathbb{C}^g$,

    $$\lVert \theta \rVert^2(\tau, z) \le c(g) \bigl( \det(\operatorname{Im} \tau) \bigr)^{1/2},
    \qquad c(g) = \Bigl( 2 + \frac{2}{3^{1/4}} \, 2^{g^3/4} \Bigr)^g.$$

In particular, for every $\tau \in \mathfrak{F}_g$,

$$\frac{g}{4} \log 2 \le \frac{1}{2} \log \Bigl( 2^{g/2} \sum_{e \in \mathcal{Z}_r(\tau)} \lVert
\theta \rVert^2(\tau, e) \Bigr) - \frac{1}{4} \log \det(\operatorname{Im} \tau) \le \frac{1}{2} \log
c(g) + \frac{g}{4} \log 2 + g \log r,$$

the lower bound from item 1 and the upper bound from item 2 applied to the $r^{2g}$ terms.

## Expansion

This node is still to be broken down. A good expansion states and links:

- for item 1, its reformulation as $F(\tau) = \max_{(m_1, m_2) \in \{0, \frac{1}{2}\}^{2g}}
  |\theta_{(m_1, m_2)}(\tau, 0)| \ge 1$ for every $\tau \in \mathfrak{S}_g$, which uses that $r$ is
  even; the duplication formula, which gives $F(\tau) \ge F(2\tau)$; and the limit
  $\lim_{n \to \infty} \theta(2^n \tau, 0) = 1$ (compare S. David, *Fonctions thêta et points de
  torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, §3.3 to §3.5, as cited by
  Pazuki, p. 42);
- for item 2, David's Lemma 3.4 (*Fonctions thêta et points de torsion*), with the explicit constant
  obtained from P. Graftieaux, *Formal groups and the isogeny theorem*, Duke Math. J. 106 (2001),
  81–121, equation (14), p. 101, and equation (17), p. 103 (as cited by Pazuki, p. 42).

## Depends on

- [Siegel upper half space and Siegel's fundamental domain](../siegel-upper-half-space.md), for
  $\mathfrak{S}_g$ and $\mathfrak{F}_g$
- [Riemann theta functions with characteristics](../riemann-theta-functions.md), for $\lVert \theta
  \rVert$ and the theta constants

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Proposition 5.5, p. 41, with its proof, pp. 41–42; the
  numbering agrees with arXiv:0907.1458v2.
