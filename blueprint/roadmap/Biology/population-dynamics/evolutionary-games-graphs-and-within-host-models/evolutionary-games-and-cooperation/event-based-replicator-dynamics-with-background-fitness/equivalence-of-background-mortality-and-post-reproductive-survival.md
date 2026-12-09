# Equivalence of background mortality and post-reproductive survival

**Setting.** The strategy set is finite and nonempty, and $q$ is a frequency vector in the simplex ($q_i \ge 0$, $\sum_i q_i = 1$; boundary points allowed). Survival is frequency-dependent: $s_i(p) \in [0,1]$ is the focal survival probability of strategy $i$ at every frequency vector $p$ of the simplex. The offspring numbers are $W_{ij} \ge 0$, and the focal fertility of strategy $i$, which already includes survival, is $V_i = \sum_j q_j\,s_i(e_j)\,W_{ij}$, where $e_j$ is the pure strategy $j$. Write $s_i = s_i(q)$, $\bar V = \sum_i q_iV_i$ and $\bar s = \sum_i q_is_i$, and assume a carrying capacity $K > 0$, a background mortality rate $\Psi \ge 0$, $\bar V > 0$ and no background fertility. At density $n$, the two ways of adding background mortality give:
- *dynamics-based:* frequency field $F^{\mathrm{dyn}}_i(n) = q_i[(V_i - \bar V)(1 - n/K) + s_i - \bar s]$, density equation $G_{\mathrm{dyn}}(n) = n[\bar V(1 - n/K) + \bar s - 1 - \Psi]$ and density nullcline $\tilde n_{\mathrm{dyn}} = \big(1 - \frac{\Psi + 1 - \bar s}{\bar V}\big)K$;
- *payoff-based,* with post-reproductive survival factor $s_b$: frequency field $F^{\mathrm{pf}}_i(n) = q_i[(V_i - \bar V)(1 - n/K) + s_b(s_i - \bar s)]$, density equation $G_{\mathrm{pf}}(n) = n[\bar V(1 - n/K) + s_b\bar s - 1]$ and density nullcline $\tilde n_{\mathrm{pf}} = \big(1 - \frac{1 - s_b\bar s}{\bar V}\big)K$.

**Theorem.** Suppose $s_b = 1/(1+\Psi)$, and evaluate each frequency field at its own density nullcline. Then

1. $G_{\mathrm{dyn}}(\tilde n_{\mathrm{dyn}}) = 0$ and $G_{\mathrm{pf}}(\tilde n_{\mathrm{pf}}) = 0$;
2. $F^{\mathrm{dyn}}_i(\tilde n_{\mathrm{dyn}}) = 0$ for every $i$ if and only if $F^{\mathrm{pf}}_i(\tilde n_{\mathrm{pf}}) = 0$ for every $i$;
3. $F^{\mathrm{pf}}_i(\tilde n_{\mathrm{pf}}) = s_b\,F^{\mathrm{dyn}}_i(\tilde n_{\mathrm{dyn}})$ for every $i$;
4. the juvenile survival factors $J = 1 - \tilde n/K$ satisfy $J_{\mathrm{dyn}} = J_{\mathrm{pf}}/s_b$, and

    $$\tilde n_{\mathrm{dyn}} = \Big(1 - \frac{1 - s_b\bar s}{s_b\bar V}\Big)K.$$

## Remarks

The source's claims beyond the statement above. Argasinski and Broom (2018), Appendix 2, Theorem 1(b): "The rate of the dynamics in the payoff-based approach equals the rate of the dynamics-based approach divided by \(1+\Psi \) (or alternatively multiplied by \(s_{b}\))." Theorem 1(c): "Juvenile survival probabilities \(J_{\mathrm{dyn}}=\left( 1-\frac{\tilde{n}_{\mathrm{dyn}}}{K }\right) \) and \(J_{pf}=\left( 1-\frac{\tilde{n}_{pf}}{K}\right) \) at the stable state and respective stable population sizes \(\tilde{n}_{\mathrm{dyn}}\) and \( \tilde{n}_{pf}\) are different and \(J_{\mathrm{dyn}}=J_{pf}/s_{b}\)". (The source sets Theorem 1 in italics; the quotation is set in roman.)

## Expansion

On the payoff-based nullcline $1 - n/K = (1 - s_b\bar s)/\bar V$, and on the dynamics-based one $1 - n/K = (1 + \Psi - \bar s)/\bar V = (1 - s_b\bar s)/(s_b\bar V)$ when $1 + \Psi = 1/s_b$; substituting into the frequency equations shows that the payoff-based right-hand side is $s_b$ times the dynamics-based one, which gives parts 1 and 2. Thus, for static questions (which frequencies are stable), continuous background mortality can be replaced by the probability $d_b = \Psi/(1+\Psi)$ of dying between two focal interactions, an empirically measurable quantity; but because the two schemes distribute deaths differently in time, population sizes and transient dynamics differ, increasingly so for large background mortality.

Statement prerequisites:

- [Replicator dynamics from interaction rates with density-dependent recruitment](replicator-dynamics-from-interaction-rates-with-density-dependent-recruitment.md)

## Sources

- K. Argasinski, M. Broom, "Interaction rates, vital rates, background fitness and replicator dynamics: how to embed evolutionary game structure into realistic population dynamics", Theory in Biosciences 137(1) (2018) 33–50, Two distinct approaches to background fitness, Eqs (9)–(11), and Appendix 2, Theorem 1 (Eq (31)), <https://doi.org/10.1007/s12064-017-0257-y>, PMCID PMC5893772.
