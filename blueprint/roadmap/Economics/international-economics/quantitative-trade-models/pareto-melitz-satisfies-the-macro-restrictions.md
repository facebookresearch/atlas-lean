# The Melitz–Pareto example satisfies the macro-level restrictions

In the [Melitz–Pareto example](melitz-pareto-example.md), assume $\theta > \sigma - 1$ and that all cutoffs are interior, $\alpha^*_{ij} < \bar\alpha_i$ for all $i, j$. *(Both are restrictions added here.)* Put $k = (\theta - \sigma + 1)/(\sigma\theta) \in (0, 1/\sigma)$.

**Theorem.**

1. $X_{ij} = \dfrac{\sigma\theta}{\theta - \sigma + 1}N_i\,\xi_{ij}h_{ij}$ $\Bigl(\dfrac{\alpha^*_{ij}}{\bar\alpha_i}\Bigr)^{\theta}$ and $\Phi_{ij} = kX_{ij}$. Hence

    $$X_{ij} = \frac{\bar\alpha_i^{-\theta}N_iw_i^{-\theta-\mu(\frac{\theta}{\sigma-1}-1)}\xi_{ij}^{-(\frac{\theta}{\sigma-1}-1)}\tau_{ij}^{-\theta}}{\sum_{i'}\bar\alpha_{i'}^{-\theta}N_{i'}w_{i'}^{-\theta-\mu(\frac{\theta}{\sigma-1}-1)}\xi_{i'j}^{-(\frac{\theta}{\sigma-1}-1)}\tau_{i'j}^{-\theta}}\,Y_j. \tag{23}$$

2. *(R3.)* Holding wages and the $N_i$ fixed, $\partial\ln(X_{ij}/X_{jj})/\partial\ln\tau_{i'j} = -\theta$ if $i' = i \ne j$ and $0$ if $i' \ne i$ ($i, i' \ne j$). So the import demand system is CES with trade elasticity $\varepsilon = -\theta$.
3. *(R3′.)* If $\mu = 0$, (23) has the form of R3′ with $\varepsilon = -\theta$ and $\chi_{ij} = \bar\alpha_i^{-\theta}\xi_{ij}^{-(\theta/(\sigma-1)-1)}$. If $\mu > 0$, then $\partial\ln(X_{ij}/X_{jj})/\partial\ln w_i$ ${}= -\theta - \mu(\theta/(\sigma - 1) - 1) \ne \varepsilon$ for $i \ne j$, whereas R3′ would give $\varepsilon$; so R3′ fails.
4. *(R2.)* $\Pi_i = \dfrac{\sigma - 1}{\sigma\theta}R_i$ for every $i$.
5. *(R1.)* In every equilibrium, $R_i = Y_i$ for every $i$.

**Proof.**

(1) By the cutoff equation,

$$\bigl(\sigma c_{ij}/((\sigma - 1)P_j)\bigr)^{1-\sigma}Y_j = \sigma\xi_{ij}h_{ij}(\alpha^*_{ij})^{\sigma-1},$$

so

$$r_{ij}(\alpha) = \sigma\xi_{ij}h_{ij}(\alpha/\alpha^*_{ij})^{1-\sigma}.$$

Since $\theta > \sigma - 1$,

$$\int_0^{a}\alpha^{1-\sigma}\theta\alpha^{\theta-1}d\alpha = \theta a^{\theta-\sigma+1}/(\theta - \sigma + 1).$$

With $a = \alpha^*_{ij}$ this gives the first formula, and $\Phi_{ij} = N_i\xi_{ij}h_{ij}(\alpha^*_{ij}/\bar\alpha_i)^\theta$ gives $\Phi_{ij} = kX_{ij}$. Substituting (19), $X_{ij}$ is the product of the factor

$$\bar\alpha_i^{-\theta}N_i(w_i\tau_{ij})^{-\theta}(\xi_{ij}w_i^\mu)^{1-\theta/(\sigma-1)}$$

and a factor that depends only on $j$ (through $P_j$, $Y_j$, $w_j$ and constants). Since $\sum_iX_{ij} = Y_j$, dividing by the sum over $i$ gives (23).

(2) In $X_{ij}/X_{jj}$ the denominator of (23) cancels. Only the factor $\tau_{ij}^{-\theta}$ depends on $\tau_{i'j}$ for $i' \ne j$, and only when $i' = i$.

(3) For $\mu = 0$ the wage exponent is $-\theta$, and $\chi_{ij}$ depends only on $\bar\alpha_i$, $\xi_{ij}$, $\theta$ and $\sigma$. For $\mu > 0$ the wage exponent is as stated, and $\theta/(\sigma - 1) - 1 > 0$.

(4) The profits of $i$'s firms from market $j$ are

$$X_{ij}/\sigma - \Phi_{ij} = X_{ij}(1/\sigma - k) = X_{ij}(\sigma - 1)/(\sigma\theta).$$

Sum over $j$.

(5) By free entry and (4), $w_iN_if_i = \Pi_i = \frac{\sigma - 1}{\sigma\theta}R_i$, and the budget identity gives $Y_i = w_iL_i$. Using $\sum_j\Phi_{ij} = kR_i$ and $\sum_k\Phi_{ki} = kY_i$, labor-market clearing gives

$$Y_i = R_i\Bigl[\frac{\sigma - 1}{\sigma\theta} + \frac{\sigma - 1}{\sigma} + \mu k\Bigr] + (1 - \mu)kY_i = R_i\bigl[1 - (1 - \mu)k\bigr] + (1 - \mu)kY_i,$$

because $(\sigma - 1)(1 + \theta) + (\theta - \sigma + 1) = \sigma\theta$. So $(1 - (1 - \mu)k)(Y_i - R_i) = 0$, and $(1 - \mu)k < 1$.

## Depends on

- [Melitz example with Pareto productivity](melitz-pareto-example.md)

## Proof depends on

No page: the proof computes the Pareto integrals and the accounting identities, as shown above.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section III.B, (22)–(23), pp. 112–113 ("If equation (22) holds, our three macro-level restrictions are satisfied. Using labor market clearing, it is a simple matter of algebra to check that R1 and R2 are satisfied ... $\gamma_{ij} = \gamma_{jj} = 1 - \sigma + \theta$ and hence R3 is satisfied with $\varepsilon = -\theta$"; "R3′ is only satisfied if $\mu = 0$"), and fn. 32, p. 117. **Derived:** this page states the hypotheses $\theta > \sigma - 1$ and interior cutoffs ($\alpha^*_{ij} < \bar\alpha_i$) explicitly. The profit share $(\sigma - 1)/(\sigma\theta)$ and the R1 computation are written out here. Read in the published version.
