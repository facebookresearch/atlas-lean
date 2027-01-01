# Masser's matrix lemma for a single period matrix

For each integer $g \ge 1$ there is a real constant $c_{44}(g) > 0$ with the following property.
Let $H \ge 1$ be real, let $\delta > 1$ be an integer and let $k \subset \mathbb{C}$ be a number
field with $[k : \mathbb{Q}] \le \delta$. Take $\tau$ in Siegel's fundamental domain
$\mathfrak{F}_g$ and put $Y = \operatorname{Im}\tau$.

Write $A(\tau)$ for the image of $\mathbb{C}^g/(\mathbb{Z}^g + \tau\mathbb{Z}^g)$ under the
embedding given, for $z \in \mathbb{C}^g$, by

$$[z] \longmapsto \Theta_\tau(z) =
\bigl[\theta_{(a,b)}(\tau,2z)\bigr]_{a,b\in\{0,1/2\}^g}
\in \mathbb{P}^{4^g-1}(\mathbb{C}),$$

where $\theta_{(a,b)}$ is the theta function with characteristic $(a,b)$. Suppose that the
abelian variety $A(\tau)$ is defined over $k$ and that $\Theta_\tau(0)$ is an algebraic projective
point of absolute logarithmic Weil height at most $H$. This height uses the maximum of the absolute
values of the homogeneous coordinates at each place, including the archimedean places. Then

$$\max_{1\le i,j\le g}|Y_{ij}| \le c_{44}(g)\,\delta H.$$

## Expansion

David's proof of Lemma 6.3 refers to Masser's argument and to Proposition 4.9. State and link the
bounds of Proposition 4.9 on the degree and height of a value of a Siegel modular form normalized
by a power of a nonzero theta constant. The other step to supply is the estimate for the entries
of $Y$ using these bounds.

## Depends on

- [Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md)
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for the complex torus
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [Theta Nullwerte of the theta embedding](../theta-embeddings/theta-nullwerte.md), at level $2$
- [Absolute logarithmic height of a tuple](../../../../NumberTheory/heights-mahler-measure/root-height-bound/abs-log-height.md), applied to algebraic homogeneous coordinates of $\Theta_\tau(0)$

## Proof depends on

- [Lower bound for the theta constants with half-integral characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md), for a nonzero denominator in Proposition 4.9

## Sources

- S. David, [*Fonctions thêta et points de torsion des variétés abéliennes*](https://www.numdam.org/item/CM_1991__78_2_121_0/),
  Compositio Math. 78 (1991), 121–160: §2, equation (1) and Definition 2.1, pp. 122–123
  (embedding and height); §3.1, p. 124 (constants and norm); Proposition 4.9, p. 142;
  §6, pp. 157–158 (fundamental domain, Lemma 6.3 and its proof). The dependence on $\delta$ is
  David's formulation of Masser's lemma.
