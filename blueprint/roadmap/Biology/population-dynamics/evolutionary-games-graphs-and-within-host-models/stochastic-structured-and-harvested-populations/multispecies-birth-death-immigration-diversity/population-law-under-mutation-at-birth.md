# Population law under mutation at birth

This page concerns the neutral birth–death–immigration process in which each newborn may found a new species. It asks whether this mutation at birth changes the steady-state law of the total number of individuals, compared with the process without mutation.

**Model.** Individuals of a new species immigrate at rate $\alpha>0$; each individual gives birth to an offspring at rate $r$ and dies at rate $\mu$, independently, with $r<\mu$. Each newborn founds a new species with probability $\epsilon$ and otherwise joins its parent's species. Let $N$ be the number of individuals and $P(N)$ its stationary law. Without mutation ($\epsilon=0$), $P(N)$ is the negative binomial law with parameters $\alpha/r$ and $r/\mu$: $P(N)=(1-r/\mu)^{\alpha/r}(r/\mu)^N\frac{1}{N!}\prod_{k=0}^{N-1}(\frac{\alpha}{r}+k)$, with $\mathbb{E}N=\frac{\alpha/\mu}{1-r/\mu}$.

**Proposition.** If each newborn founds a new species with probability $\epsilon\in[0,1)$, $P(N)$ is unchanged: it is the negative binomial law above.

## Expansion

The total population is a birth–death chain with rates $\alpha+rN$ and $\mu N$, whose detailed balance $\mu NP(N)=(\alpha+(N-1)r)P(N-1)$ gives the negative binomial law.

## Sources

- Renaud Dessalles, Maria D'Orsogna, Tom Chou, *Exact steady-state distributions of multispecies birth–death–immigration processes: effects of mutations and carrying capacity on diversity*, arXiv (2018). Section 4 (model with mutation). <https://doi.org/10.48550/arXiv.1806.00105> Published version: J Stat Phys, 173, 182-221, (2018), <https://doi.org/10.1007/s10955-018-2128-4>.
