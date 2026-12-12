# Asymptotic stability of the herd-immunity equilibrium set

Let $\bar{\mathcal R} > 0$ and consider the uncontrolled normalized SIR model

$$\dot S = -\bar{\mathcal R} S I, \qquad \dot I = \bar{\mathcal R} S I - I$$

on

$$\mathcal X = \{(S,I) : S \ge 0,\ I \ge 0,\ S + I \le 1\}.$$

Set $S^* = \min\{1, 1 / \bar{\mathcal R}\}$ and define

$$\mathcal X_s^{\mathrm{st}} = \{(\bar S, 0) : 0 \le \bar S \le S^*\}, \qquad
  \mathcal X_s^{\mathrm{un}} = \{(\bar S, 0) : S^* < \bar S \le 1\}.$$

Then $\mathcal X_s^{\mathrm{st}}$ is stable and attracts every trajectory starting in
$\mathcal X \setminus \mathcal X_s^{\mathrm{un}}$. Thus it is asymptotically stable with domain of
attraction $\mathcal X \setminus \mathcal X_s^{\mathrm{un}}$.

## Remarks

The source's claims beyond the statement above are represented by existing pages:

- The final susceptible fraction has a [Lambert-W form](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-eq-lambert-w.md) and satisfies a [strict herd-immunity bound for infected states](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-lt-herd-immunity.md).
- If $I(\tau_0) > 0$ and $S(\tau_0) > S^*$, the [infectious peak and its time](../global-behaviour-of-the-sir-model/peak-prevalence-of-the-sir-epidemic/sir-peak-prevalence-and-peak-time.md) are given by the source's Section 2.1, Eq. (2). The positive-infection hypothesis is necessary: when $I(\tau_0) = 0$, the state is constant.
- The two state-space cases of the source's Lemma 2.1 are the [interior maximum under a prevalence floor](../../behavior-and-control/optimal-control-of-epidemics/is-max-on-final-susceptible-of-add-le.md) and the [boundary maximum](../../behavior-and-control/optimal-control-of-epidemics/is-max-on-final-susceptible-of-lt-add.md); [continuity of the final susceptible fraction](../../behavior-and-control/optimal-control-of-epidemics/continuous-on-final-susceptible.md) gives its limiting claim.
- The source's Corollary 2.1 is represented by [uniqueness of the asymptotically stable equilibrium set](../../behavior-and-control/optimal-control-of-epidemics/is-asymptotically-stable-set-iff.md), [stability of each herd-immunity equilibrium](../../behavior-and-control/optimal-control-of-epidemics/is-stable-set-singleton.md), [failure of any one such equilibrium to attract on its own](../../behavior-and-control/optimal-control-of-epidemics/not-is-attractive-set-singleton.md), and the [herd-immunity threshold](../../behavior-and-control/optimal-control-of-epidemics/herd-immunity.md).

## Sources

- J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González, "Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems", *Automatica* 144 (2022) 110496, Section 2.2, Theorem 1, and the Appendix (proof of Theorem 1); Theorem 2.1 and Appendix 2 in arXiv:2111.05652v1, <https://doi.org/10.1016/j.automatica.2022.110496>, PMCID PMC9338766.
