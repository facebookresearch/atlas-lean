# Crown-survival conditioning of a rate-shift likelihood

**Setting.** Regimes $i$ have speciation rates $\lambda_i \ge 0$ and extinction rates $\mu_i \ge 0$, both measurable in the regime; a lineage shifts at rate $\eta \ge 0$ to a fresh regime drawn from a probability law $\nu$; every extant tip is sampled. Ages are measured backward from the present. $E_i(t)$ is the probability that a lineage started in regime $i$ at age $t$ leaves no extant descendant, and the branching construction resolves almost surely at every finite age $t \ge 0$. For $0 \le a \le t$, $B_i(a, t) \ge 0$ satisfies $B_i(a, a) = 1$ and $\partial_t B_i(a, t) = -(\lambda_i + \mu_i + \eta)\, B_i(a, t) + 2 \lambda_i\, B_i(a, t)\, E_i(t)$ (a right derivative at $t = a$).

A crown history $h$ has a root regime $R$, a crown age $t_0 \ge 0$ and two daughter trees built from tips, regime shifts and observed speciations, each event at an age between the present and the age at the older end of its branch. For a tree $T$ on a branch in regime $i$ whose older end has age $t$: a tip gives $L_i(T, t) = B_i(0, t)$; a shift to regime $j$ at age $a$ above a subtree $T'$ gives $B_i(a, t)\, L_j(T', a)$; an observed speciation at age $a$ with daughters $T_1, T_2$ gives $B_i(a, t)\, \lambda_i\, L_i(T_1, a)\, L_i(T_2, a)$. The likelihood of $h$ is $L(h) = \lambda_R\, L_R(T_{\mathrm{left}}, t_0)\, L_R(T_{\mathrm{right}}, t_0)$.

**MEA conditioning (the source's Equation (3)).** For every crown history $h$ with $1 - E_R(t_0) > 0$, the MEA scheme divides the likelihood by $(1 - E_R(t_0))^2 > 0$, computed from the root regime, the background shift rate $\eta$ and the law $\nu$, not from the shifts placed on $h$:

$$L_{\mathrm{MEA}}(h) = \frac{L(h)}{\big(1 - E_R(t_0)\big)^2}.$$

**Proposition (the MEA divisor ignores the augmentation).** (1) Two crown histories with the same root regime $R$ and crown age $t_0$, with $1 - E_R(t_0) > 0$, have the same divisor $(1 - E_R(t_0))^2$, and both MEA likelihoods divide by it. (2) Let $\eta = 0$, $\lambda_j = \lambda_i$, $\mu_i < \mu_j$, $0 < a < t$ and $1 - E_i(t) > 0$. Start a lineage in regime $i$ at age $t$ and force a shift to regime $j$ at age $a$ on the lineage that continues as the first daughter at each earlier speciation, the second daughters following the ordinary process in regime $i$. This construction resolves almost surely, and its probability $S$ of an extant descendant satisfies $S < 1 - E_i(t)$. A second, independent crown lineage following the ordinary process in regime $i$ from age $t$ survives together with it with probability $S\,(1 - E_i(t))$, which is strictly smaller than the divisor $(1 - E_i(t))^2$ of the two-tip crown history with root regime $i$, crown age $t$ and a shift to $j$ at age $a$ on its first crown lineage, so that divisor is not the probability that both crown lineages of this history survive.

## Remarks

The source's claims beyond the statement above. Rabosky, Mitchell and Chang 2017, section "Likelihood of Rate Shifts under MEA", after Equation (3).

## Sources

- D. L. Rabosky, J. S. Mitchell and J. Chang, *Is BAMM flawed? Theoretical and practical concerns in the analysis of multi-rate diversification models*, Systematic Biology (2017). <https://doi.org/10.1093/sysbio/syx037> (PMCID: PMC5790138). Section "Likelihoods of Rate-Shift Models", subsection "Likelihood of Rate Shifts under MEA", Equations (1)–(3), Table 2.
- S. Nee, R. M. May and P. H. Harvey, *The reconstructed evolutionary process*, Philosophical Transactions of the Royal Society B (1994).
