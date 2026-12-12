# Asymptotic stability of the herd-immunity equilibrium set

Let $\bar{\mathcal R} > 0$ and consider the uncontrolled normalized SIR model

$$\dot S = -\bar{\mathcal R} S I, \qquad \dot I = \bar{\mathcal R} S I - I$$

on

$$\mathcal X = \{(S,I) : S \ge 0,\ I \ge 0,\ S + I \le 1\}.$$

Set $S^* = \min\{1, 1 / \bar{\mathcal R}\}$ and define

$$\mathcal X_s^{\mathrm{st}} = \{(\bar S, 0) : 0 \le \bar S \le S^*\}, \qquad
  \mathcal X_s^{\mathrm{un}} = \{(\bar S, 0) : S^* < \bar S \le 1\}.$$

A solution is a pair of functions $S,I : \mathbb R \to \mathbb R$ that are continuous on
$[0,\infty)$ and satisfy the integral equations

$$S(\tau)=S(0)-\int_0^\tau \bar{\mathcal R}S(s)I(s)\,ds,$$

$$I(\tau)=I(0)+\int_0^\tau\big(\bar{\mathcal R}S(s)I(s)-I(s)\big)\,ds$$

for every $\tau\geq 0$, with the incidence interval-integrable on every $[0,\tau]$.
Then $\mathcal X_s^{\mathrm{st}}$ has both of the following properties:

- **Stability.** For every $\varepsilon>0$ there is a $\delta>0$ such that every solution
  starting in $\mathcal X$ within $\delta$ of $\mathcal X_s^{\mathrm{st}}$ stays within
  $\varepsilon$ of it for every $\tau\geq 0$.
- **Attraction.** Every solution starting in
  $\mathcal X\setminus\mathcal X_s^{\mathrm{un}}$ has distance to
  $\mathcal X_s^{\mathrm{st}}$ tending to zero as $\tau\to\infty$.

Here distance on $\mathbb R^2$ is the maximum of the two coordinate distances. In the source's
sense, “asymptotically stable with domain of attraction
$\mathcal X\setminus\mathcal X_s^{\mathrm{un}}$” means precisely the conjunction of these
stability and attraction properties (arXiv v1, Appendix 1, Definition 5.4). When
$\bar{\mathcal R}>1$, that domain is not a neighbourhood of
$\mathcal X_s^{\mathrm{st}}$: the equilibria $(\bar S,0)$ with
$S^*<\bar S\leq 1$ can be arbitrarily close to the set and never move.

## Remarks

The source's claims beyond the statement above. They are represented by existing pages:

- The final susceptible fraction has a [Lambert-W form](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-eq-lambert-w.md) and satisfies a [strict herd-immunity bound for infected states](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-lt-herd-immunity.md).
- The infectious peak and its time (the source's Section 2.1, Eq. (2)): [SIR peak prevalence and peak time](../global-behaviour-of-the-sir-model/peak-prevalence-of-the-sir-epidemic/sir-peak-prevalence-and-peak-time.md).
- The two state-space cases of the source's Lemma 2.1 are the [interior maximum under a prevalence floor](../../behavior-and-control/optimal-control-of-epidemics/is-max-on-final-susceptible-of-add-le.md) and the [boundary maximum](../../behavior-and-control/optimal-control-of-epidemics/is-max-on-final-susceptible-of-lt-add.md); [continuity of the final susceptible fraction](../../behavior-and-control/optimal-control-of-epidemics/continuous-on-final-susceptible.md) gives its limiting claim.
- The source's Corollary 2.1 is represented by [uniqueness of the asymptotically stable equilibrium set](../../behavior-and-control/optimal-control-of-epidemics/is-asymptotically-stable-set-iff.md), [stability of each herd-immunity equilibrium](../../behavior-and-control/optimal-control-of-epidemics/is-stable-set-singleton.md), [failure of any one such equilibrium to attract on its own](../../behavior-and-control/optimal-control-of-epidemics/not-is-attractive-set-singleton.md), and the [herd-immunity threshold](../../behavior-and-control/optimal-control-of-epidemics/herd-immunity.md).

## Sources

- J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González, "Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems", *Automatica* 144 (2022) 110496, Section 2.2, Theorem 1, and the Appendix (proof of Theorem 1); Theorem 2.1 and Appendix 2 in arXiv:2111.05652v1, <https://doi.org/10.1016/j.automatica.2022.110496>, PMCID PMC9338766. The source states the domain of attraction as $\mathcal X$; this fails at the equilibria of $\mathcal X_s^{\mathrm{un}}$ when $\bar{\mathcal R}>1$, and the statement takes $\mathcal X\setminus\mathcal X_s^{\mathrm{un}}$.
