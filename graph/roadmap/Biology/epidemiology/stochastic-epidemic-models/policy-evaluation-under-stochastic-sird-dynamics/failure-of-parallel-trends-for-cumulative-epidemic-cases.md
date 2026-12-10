# Failure of parallel trends for cumulative epidemic cases

In the setting of [unconfoundedness under stochastic SIRD dynamics](unconfoundedness-of-policy-effects-under-stochastic-sird-dynamics.md), with periods $1, \dots, T$, policy adoption at $t^* \in [2, T]$, untreated states $F_t$ following the source's stochastic SIRD recurrences with its shock assumptions, and its overlap assumption, let $C_t(0) = N - S_t$ be the untreated cumulative cases and $C_t(1)$ the treated ones. The observed outcome is $C_{t^*-1}(0)$ before the policy (no anticipation) and, at $t \ge t^*$, $C_t = C_t(1)$ in treated locations ($D = 1$) and $C_t(0)$ in untreated ones. Write $\Delta C_s(0) = C_s(0) - C_{s-1}(0)$. For every $t \in [t^*, T]$:

1. for each $d \in \{0, 1\}$,

    $$E\bigl[C_t(0) - C_{t^*-1}(0) \mid D = d\bigr] = \sum_{s = t^*}^{t} E\Bigl[E\bigl[\Delta C_s(0) \mid F_{t^*-1}, D = d\bigr] \Bigm| D = d\Bigr];$$

2. the difference-in-differences estimand minus the treated-group effect, $E[C_t - C_{t^*-1} \mid D = 1] - E[C_t - C_{t^*-1} \mid D = 0] - \mathrm{ATT}^C_t$ with $\mathrm{ATT}^C_t = E[C_t(1) - C_t(0) \mid D = 1]$, equals

    $$\sum_{s=t^*}^{t}\Bigl\{E\bigl[E[\Delta C_s(0) \mid F_{t^*-1}, D = 1] \bigm| D = 1\bigr] - E\bigl[E[\Delta C_s(0) \mid F_{t^*-1}, D = 0] \bigm| D = 0\bigr]\Bigr\};$$

3. the estimand equals $\mathrm{ATT}^C_t$ if $F_{t^*-1}$ has the same law given $D = 1$ as given $D = 0$, or if, for each $s \in [t^*, t]$, $E[\Delta C_s(0) \mid F_{t^*-1}, D = 0]$ is almost surely a constant given $D = 0$.

Moreover, some model on four outcomes that satisfies these assumptions has different laws of $F_{t^*-1}$ given $D = 1$ and $D = 0$, a nonzero untreated trend gap $E[\Delta C_{t^*}(0) \mid D = 1] - E[\Delta C_{t^*}(0) \mid D = 0]$, and a nonzero estimand minus $\mathrm{ATT}^C_{t^*}$ at $t = t^*$.

## Remarks

The source's claims beyond the statement above. Callaway and Li's Theorem 1 adds: "which implies that (i) The parallel trends assumption does not generally hold" (Section 4.1). After it they write: "First, the key reason why the difference-in-differences strategy breaks down is that, in general, the distribution of pandemic related variables immediately before the policy (contained in $F_{t^*-1}$) is not the same across treated and untreated locations. Due to the nonlinearity of the SIRD model, this leads to violations of the parallel trends assumption. Second, the sign of the bias cannot generally be determined from these expressions." (Section 4.1). Their Proposition 1 (Section 4.2) is stated on [Unconfoundedness of policy effects under stochastic SIRD dynamics](unconfoundedness-of-policy-effects-under-stochastic-sird-dynamics.md).

## Sources

- B. Callaway and T. Li, "Policy evaluation during a pandemic", Journal of Econometrics 236 (2023) 105454, <https://doi.org/10.1016/j.jeconom.2023.03.009>, PMCID PMC10276647. Section 4.1, Theorem 1 and the remarks after it; Section 4.2, Assumption 1 and Proposition 1; Appendix A.1, Eqs. (A.1)–(A.7).
