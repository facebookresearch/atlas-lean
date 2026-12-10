# Species-size law with mutation at birth

This page concerns the neutral birth–death–immigration process in which each newborn may found a new species. It asks how the size of one species is distributed at steady state under this mutation at birth, and what this gives for the expected number of species.

**Model.** Individuals of a new species immigrate at rate $\alpha>0$; each individual gives birth to an offspring at rate $r$ and dies at rate $\mu$, independently, with $r<\mu$. Each newborn founds a new species with probability $\epsilon$ and otherwise joins its parent's species. Let $c_k$ be the number of species with exactly $k$ individuals, $C=\sum_kc_k$ the number of species and $N=\sum_kkc_k$ the number of individuals. For $1\le i\le C$, let $n_i$ be the number of individuals of the $i$-th species present; these are the species sizes. At steady state $\mathbb{E}N=\frac{\alpha/\mu}{1-r/\mu}$, as without mutation. The logarithmic series law with parameter $p\in(0,1)$ is $P(n_i=k)=\frac{-1}{\log(1-p)}\,\frac{1}{k}p^k$ for $k\ge1$.

**Proposition.** If each newborn founds a new species with probability $\epsilon\in[0,1)$, species sizes follow the logarithmic series law with parameter $r(1-\epsilon)/\mu$, and

$$
\mathbb{E}C=\frac{\alpha/\mu}{1-r/\mu}\,\log\Bigl(\frac{1}{1-r(1-\epsilon)/\mu}\Bigr)\,\frac{1-r(1-\epsilon)/\mu}{r(1-\epsilon)/\mu}
$$

(for $\epsilon=1$ every individual founds its own species, so $C=N$ and $\mathbb{E}C=\mathbb{E}N$, the $\epsilon\to1$ limit of this formula).

## Expansion

With mutation the dynamics of a single species is a birth–death process with birth rate $r(1-\epsilon)$, so the abundance law changes only through that parameter, and $\mathbb{E}N=\mathbb{E}C\,\mathbb{E}n_1$ yields $\mathbb{E}C$.

## Sources

- Renaud Dessalles, Maria D'Orsogna, Tom Chou, *Exact steady-state distributions of multispecies birth–death–immigration processes: effects of mutations and carrying capacity on diversity*, arXiv (2018). Section 4 (model with mutation) and its appendix on the distribution of $n_i$. <https://doi.org/10.48550/arXiv.1806.00105> Published version: J Stat Phys, 173, 182-221, (2018), <https://doi.org/10.1007/s10955-018-2128-4>.
