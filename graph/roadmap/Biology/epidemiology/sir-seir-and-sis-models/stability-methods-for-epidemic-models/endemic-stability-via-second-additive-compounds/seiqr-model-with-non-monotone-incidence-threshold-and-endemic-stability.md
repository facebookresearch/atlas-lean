# SEIQR model with non-monotone incidence: threshold and endemic stability

In a model with susceptible $S$, exposed $E$, infectious $I$, quarantined $Q$ and recovered $R$, recruitment $b$, natural death $\mu$, incidence $\beta S I (1 - \delta I)$, progression rate $\lambda$, recovery $\gamma$, disease death $\epsilon$, quarantine rates $d_3, d_2, d_1$ from $S, E, I$, release $\tau$ from quarantine and vaccination-type transfer $\eta$ from $S$ to $R$, the basic reproduction number is

$$\mathcal R_0 = \frac{\lambda \beta b}{(\eta + \mu + d_3)(\lambda + \mu + d_2)(\mu + \epsilon + \gamma + d_1)},$$

the disease-free equilibrium is locally asymptotically stable for $\mathcal R_0 < 1$, and for $\mathcal R_0 > 1$ a unique endemic equilibrium exists. Since $Q$ and $R$ do not feed back into $(S, E, I)$, the Jacobian at the endemic equilibrium has eigenvalues $-\mu$ and $-(\mu + \tau)$ plus those of the $3 \times 3$ block for $(S, E, I)$, to which the [trace, determinant and second-compound test](trace-determinant-and-second-compound-test-for-an-endemic-equilibrium.md) applies, giving local asymptotic stability of the endemic equilibrium when $\mathcal R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Trace, determinant and second-compound test for an endemic equilibrium](trace-determinant-and-second-compound-test-for-an-endemic-equilibrium.md)

## Expansion

The next-generation computation uses new infections $\beta S^0 I$ entering $E$ and transitions $E \to I$ at rate $\lambda$, with $S^0 = b/(\eta + \mu + d_3)$.

- To be verified by the editor against the source: the exact model equations and the admissible parameter hypotheses, the uniqueness of the endemic equilibrium for $\mathcal R_0 > 1$, and its local stability, including the signs of the trace and of the two determinants of the $3 \times 3$ block of the Jacobian that the test needs. The statement above is carried from the page before the split and is provisional until then.

## Sources

- A. Khan, R. Zarin, G. Hussain, N. A. Ahmad, M. H. Mohd, A. Yusuf, "Stability analysis and optimal control of covid-19 with convex incidence rate in Khyber Pakhtunkhawa (Pakistan)", Results in Physics (2021), Section 2.1 (disease-free equilibrium and $\mathcal R_0$ by the next-generation method), Section 2.2 (endemic equilibrium), Theorem 1 and Theorem 2 (local stability via trace, determinant and second compound). <https://doi.org/10.1016/j.rinp.2020.103703> (PMC7834202).
