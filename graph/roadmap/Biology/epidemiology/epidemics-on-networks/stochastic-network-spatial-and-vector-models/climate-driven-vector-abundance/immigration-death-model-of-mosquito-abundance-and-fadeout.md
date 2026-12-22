# Immigration–death model of mosquito abundance and its fadeout probability

Let the recruitment rate $\lambda(R, T) > 0$ of adult mosquitoes in an area depend on the rainfall $R$ and the temperature $T$, and their per-capita mortality $\mu(T) > 0$ on the temperature. Fix $R$, $T$ and an initial number $m_0$ of adults, and write $\lambda = \lambda(R, T)$, $\mu = \mu(T)$. Let $P_t$, for $t \ge 0$, be probability laws on $\{0, 1, 2, \dots\}$, the laws of the number $M(t)$ of adults, with $P_0$ the point mass at $m_0$, whose masses solve the Kolmogorov [forward equations](../../../../../Probability/markov-chains/birth-death-processes/is-immigration-death-forward.md) of the immigration–death chain with transitions $M \to M + 1$ at rate $\lambda$ and $M \to M - 1$ at rate $\mu M$:

$$\frac{d}{dt} P_t\{n\} = \lambda P_t\{n - 1\} + \mu (n + 1) P_t\{n + 1\} - (\lambda + \mu n) P_t\{n\}, \qquad n \ge 0, \ t \ge 0,$$

with no first term at $n = 0$ and a right derivative at $t = 0$. (For $\mu > 0$ these equations have [only one solution bounded on $[0, \infty) \times \{0, 1, 2, \dots\}$](../../../../../Probability/markov-chains/birth-death-processes/eq-immigration-death-law.md).) Then:

1. for every $t \ge 0$ and every complex $z$ with $|z| \le 1$,

    $$\mathbb{E}\, z^{M(t)} = \sum_{n \ge 0} z^n P_t\{n\} = \bigl(1 + (z - 1) e^{-\mu t}\bigr)^{m_0} \exp\Bigl(\frac{\lambda}{\mu}(z - 1)\bigl(1 - e^{-\mu t}\bigr)\Bigr);$$

2. as $t \to \infty$, $P_t$ converges weakly to the Poisson law with mean $\lambda / \mu$, that is $M(t)$ converges in distribution to it, whatever $m_0$;
3. the probability of having no adult mosquitoes satisfies $P_t\{0\}\to e^{-\lambda/\mu}$;
4. at every rainfall $R'$ and temperature $T'$, and for every factor $\kappa(T')$ that does not depend on rainfall, the Ross–Macdonald-type basic reproduction number $R_0 = \kappa(T') M$, proportional to the vector abundance $M$ and evaluated at the climatic equilibrium mean $\lambda(R', T')/\mu(T')$ of $M$ (the mean of the limit Poisson law), is $R_0 = (\kappa(T')/\mu(T'))\, \lambda(R', T')$: it depends on rainfall only through $\lambda$.

## Expansion

Each of the $m_0$ initial adults is still alive at time $t$ independently with probability $e^{-\mu t}$, which gives the binomial factor. Recruits arrive as a Poisson process of rate $\lambda$, and a recruit born at time $s \le t$ is alive at $t$ with probability $e^{-\mu(t-s)}$; thinning a Poisson process gives a Poisson number of survivors with mean $\int_0^t \lambda e^{-\mu (t-s)} ds = (\lambda/\mu)(1 - e^{-\mu t})$, which gives the exponential factor. As $t \to \infty$ the first factor tends to $1$ and the second to the Poisson generating function $e^{(\lambda/\mu)(z-1)}$. Rainfall changes the breeding-site supply and so $\lambda$, while temperature enters both $\lambda$ and $\mu$; the vector fadeout probability is only an approximate proxy for pathogen fadeout because the transmission model on top of it is deterministic. In the same framework the temperature dependence of $R_0$ is dominated by the probability that a mosquito survives the extrinsic incubation period, giving a transmission optimum around 32–33 °C for both *P. falciparum* and *P. vivax*.

## Remarks

The source's claims beyond the statement above. Parham and Michael use the limiting probability of zero adult mosquitoes as a proxy for seasonal vector fadeout (Results, *Anopheles mosquito population dynamics* and Fig. 1A).

## Sources

- Parham PE, Michael E. Modeling the effects of weather and climate change on malaria transmission. *Environmental Health Perspectives* 118:620–626 (2010), Materials and Methods (Equation 1, the basic reproduction number) and Results, *Anopheles mosquito population dynamics* (the Poisson limit with mean $\lambda(R, T)/\mu(T)$, whatever the initial condition, and the fadeout probability), *Malaria invasion dynamics* and *R0 under static environmental conditions* ($R_0 \propto M \propto \lambda$ at the equilibrium $\lambda(R, T)/\mu(T)$, and the transmission optimum around 32–33 °C). The article's main text refers to its supplement for the stochastic model; it does not state the generating function. The forward-equation formulation and generating-function identity are supplied by the linked Lean development. DOI <https://doi.org/10.1289/ehp.0901256>. PMCID PMC2866676.
