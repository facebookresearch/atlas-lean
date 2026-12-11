# Social dilemma of sociality between a beneficial and a costly contagion

Individuals meet at social contact rate $\sigma$. A good contagion ($g$) and a bad contagion ($b$) each follow SIS dynamics with per-contact transmission probabilities $p_g, p_b$ and recovery rates $\gamma_g, \gamma_b$, so

$$R^{(g)} = \frac{\sigma p_g}{\gamma_g}, \qquad R^{(b)} = c\,R^{(g)}, \qquad c = \frac{p_b \gamma_g}{p_g \gamma_b},$$

and $c$ is the relative transmissibility of the bad contagion. In a monomorphic population the globally stable prevalences are $\hat I^{(g)} = (1 - 1/R^{(g)})_+$ and $\hat I^{(b)} = (1 - 1/(cR^{(g)}))_+$. Fitness is the Cobb–Douglas utility $U = (\hat I^{(g)})^{\alpha}(\hat S^{(b)})^{1-\alpha}$ with weight $\alpha \in (0,1)$ on the good contagion and $\hat S^{(b)} = 1 - \hat I^{(b)}$.

**Social optimum.** The monomorphic utility is maximized at $R^{(g)}_{\mathrm{opt}} = \max\!\left(\tfrac1c,\ \tfrac{1}{1-\alpha}\right)$.

**Dimorphic competition.** With a mutant strategy at frequency $f \in (0,1)$, positive reproduction numbers $R^{(g)}_m, R^{(g)}_r$ and contacts mixing in proportion to contact rates, the combined good contagion has

$$R^{(g)}_{\mathrm{net}} = \frac{f (R^{(g)}_m)^2 + (1-f)(R^{(g)}_r)^2}{f R^{(g)}_m + (1-f) R^{(g)}_r},$$

with a globally stable disease-free state if $R^{(g)}_{\mathrm{net}} < 1$ and a unique globally attracting endemic state if $R^{(g)}_{\mathrm{net}} > 1$; likewise for the bad contagion with $c R^{(g)}_{\mathrm{net}}$. Strategy frequencies follow the replicator equation $\dot f = f(1-f)[U_m(f) - U_r(f)]$.

**Proposition.** If $R^{(g)}_r, R^{(g)}_m \ge 1$, $R^{(g)}_r \ne R^{(g)}_m$ and one of them exceeds $1$, then for every $c > 0$ the log-utility difference $\log U_m(f) - \log U_r(f)$ is strictly decreasing in $f \in (0,1)$. Hence exactly one of the following holds: the mutant is fitter at every $f \in (0,1)$ and takes over ($f = 1$ is globally stable on $(0,1)$); the resident is fitter at every $f \in (0,1)$ and takes over ($f = 0$ is globally stable on $(0,1)$); or there is $f^* \in (0,1)$ such that the mutant is fitter on $(0, f^*)$, the two utilities are equal at $f^*$ and the resident is fitter on $(f^*, 1)$, and the two strategies coexist at $f^*$, which is globally stable on $(0,1)$. Bistability cannot occur.

**Evolutionarily stable sociality.** Under adaptive dynamics the unique singular strategy gives the ESS

$$R^{(g)}_{\mathrm{ESS}} = \max\!\left(1,\ \frac{1}{c} + \frac{\alpha}{1-\alpha}\right),$$

and $R^{(g)}_{\mathrm{ESS}} > R^{(g)}_{\mathrm{opt}}$ when $c < 1$, $R^{(g)}_{\mathrm{ESS}} = R^{(g)}_{\mathrm{opt}}$ when $c = 1$, and $R^{(g)}_{\mathrm{ESS}} < R^{(g)}_{\mathrm{opt}}$ when $c > 1$. The ordering holds for a broader class of utilities with a unique social optimum.

## Remarks

The source's claims beyond the statement above. Cooney et al. (2022), Proposition 1, state the cases by the comparisons at the endpoints: "$U_m(0) > U_r(0)$ and $U_m(1) > U_r(1)$: $f = 1$ is globally stable and the mutant will fix in the population." "$U_m(0) < U_r(0)$ and $U_m(1) < U_r(1)$: $f = 0$ is globally stable and the resident will fix in the population." "$U_m(0) > U_r(0)$ and $U_m(1) < U_r(1)$: There exists a unique interior equilibrium $\hat f \in (0,1)$ that is globally stable, and mutant and resident will coexist in the long-time population."

## Sources

- D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein, P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly contagion", PLoS Computational Biology (2022), Eqs. (2)–(12), (8), (10), (16), (27), Proposition 1 and Table 1, <https://doi.org/10.1371/journal.pcbi.1010670>, PMCID PMC9721494.
