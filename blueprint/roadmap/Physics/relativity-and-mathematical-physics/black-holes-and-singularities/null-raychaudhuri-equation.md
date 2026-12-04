# Null Raychaudhuri equation

**Theorem.** Along an affinely parametrized null generator of a smooth null hypersurface, the expansion satisfies $\theta' = -\operatorname{Ric}(\eta', \eta') - \sigma^2 - \theta^2/(n-2)$.

Let $(M, g, T)$ be a [spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md) of dimension $n \ge 3$, $N \subseteq M$ a smooth null hypersurface and $\eta \colon I \to M$ an affinely parametrized future-directed null generator of $N$. For $s \in I$ let $b(s)$ be the [null Weingarten map](null-weingarten-map-expansion-and-shear.md) of $N$ at $\eta(s)$ with respect to $K = \eta'(s)$, $\theta(s) = \operatorname{tr} b(s)$ and $\sigma(s)$ the shear scalar. Then $s \mapsto b(s)$ satisfies the Riccati equation

$$
b' + b^2 + \mathcal{R} = 0, \qquad \mathcal{R}(\bar X) = \overline{R(X, \eta') \eta'},
$$

with $R$ the Riemann curvature of the [Levi-Civita connection](../lorentzian-geometry-and-causal-structure/levi-civita-connection-of-a-lorentzian-metric.md) and $b'$ the covariant derivative of $b$ along $\eta$, and its trace is

$$
\theta' = -\operatorname{Ric}(\eta', \eta') - \sigma^2 - \frac{\theta^2}{n-2},
$$

with $\operatorname{Ric}$ the Ricci tensor of the [null convergence condition page](../lorentzian-geometry-and-causal-structure/null-convergence-condition.md).

## Depends on

- [Geodesics and future null geodesic completeness](../lorentzian-geometry-and-causal-structure/geodesics-and-future-null-geodesic-completeness.md)
- [Null Weingarten map, expansion and shear](null-weingarten-map-expansion-and-shear.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence-condition.md)

## Proof depends on

None.

## Remarks

Under the [null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence-condition.md), $\theta' \le -\theta^2/(n-2)$, the inequality that [focusing](null-congruence-focusing.md) integrates. The covariant derivative of a vector field modulo $K$ along $\eta$ is that of any representative tangent to $N$, and $b'(\bar X) = (b(\bar X))' - b(\bar X')$.

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Section 6, eqs. (6.16)–(6.17), Proposition 6.3 (the Riccati equation (6.18)) and eq. (6.19) (the Raychaudhuri equation for an irrotational null geodesic congruence, written there for a spacetime of dimension $n + 1$ with $1/(n-1)$). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.4, eq. (5.11) (the null Raychaudhuri equation in $D$ dimensions for the null normals of a codimension-two surface). https://doi.org/10.1103/RevModPhys.92.045004
