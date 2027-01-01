# Species abundance law of the neutral birth–death–immigration process

**Model.** Immigrants arrive at rate $\alpha>0$, each founding a new species. Independently, each individual gives birth to an offspring of its own species at rate $r\ge 0$ and dies at rate $\mu\ge 0$. Let $c_k$ count species of size $k\ge 1$. Write $C=\sum_k c_k$ for the number of species and $N=\sum_k k c_k$ for the number of individuals. The states are finitely supported vectors of nonnegative integer counts, including the empty population. A steady state is a probability law preserved at every nonnegative time by the minimal continuous-time Markov chain with these rates.

**Theorem.** A steady state exists if and only if $r<\mu$. For $0<r<\mu$, the stationary law of the species-count vector $\vec c=(c_1,c_2,\dots)$ is

$$
P(\vec c)=\Bigl(1-\frac{r}{\mu}\Bigr)^{\alpha/r}\Bigl(\frac{\alpha}{r}\Bigr)^{C}\Bigl(\frac{r}{\mu}\Bigr)^{N}\prod_{i\ge1}\frac{1}{i^{c_i}\,c_i!},
$$

and it satisfies detailed balance. Consequently:

1. the $c_k$ are independent, $c_k\sim\mathrm{Poisson}\bigl(\frac{\alpha}{r}\frac{1}{k}(\frac{r}{\mu})^k\bigr)$;
2. $N$ is negative binomial with shape $\alpha/r$ and success probability $1-r/\mu$, with $\mathbb{E}N=\frac{\alpha/\mu}{1-r/\mu}$ and $\mathrm{Var}\,N=\frac{\alpha/\mu}{(1-r/\mu)^2}$. Its mass at $n\ge0$ is

    $$
    P(N=n)=(1-r/\mu)^{\alpha/r}(r/\mu)^n\frac{1}{n!}\prod_{k=0}^{n-1}\Bigl(\frac{\alpha}{r}+k\Bigr);
    $$

3. $C\sim\mathrm{Poisson}\bigl(\frac{\alpha}{r}\log\frac{1}{1-r/\mu}\bigr)$;
4. the size $n_i$ of a species, with probabilities defined by the relative expected counts, follows Fisher's logarithmic series law, independent of $\alpha$:

    $$
    P(n_i=k)=\frac{\mathbb E c_k}{\mathbb E C}=\frac{-1}{\log(1-r/\mu)}\,\frac{1}{k}\Bigl(\frac{r}{\mu}\Bigr)^k,\qquad k\ge1;
    $$

5. the expectation identity used for Shannon entropy and the Simpson index holds for every $f:\{0,1,\ldots\}\to\mathbb R$ and $k\ge1$. The variables $c_kf(N)$ and $f(N+k)$ are integrable together, and, with both integrals set to zero in the nonintegrable case,

    $$
    \mathbb{E}[c_kf(N)]=\frac{1}{k}\frac{\alpha}{r}\Bigl(\frac{r}{\mu}\Bigr)^k\,\mathbb{E}[f(N+k)].
    $$

**Mutation at birth.** For $0<r<\mu$, suppose that each newborn founds a new species with probability $\epsilon\in[0,1]$. A steady state exists, and in any steady state the law of $N$, its mean and its variance are unchanged. At $\epsilon=1$, $C=N$ almost surely and $\mathbb{E}C=\mathbb{E}N$, the left limit of the formula below. For $\epsilon<1$, species sizes follow the logarithmic series law with parameter $r(1-\epsilon)/\mu$, and

$$
\mathbb{E}C=\frac{\alpha/\mu}{1-r/\mu}\,\log\Bigl(\frac{1}{1-r(1-\epsilon)/\mu}\Bigr)\,\frac{1-r(1-\epsilon)/\mu}{r(1-\epsilon)/\mu}.
$$

## Sources

- Renaud Dessalles, Maria D'Orsogna, Tom Chou, *Exact steady-state distributions of multispecies birth–death–immigration processes: effects of mutations and carrying capacity on diversity*, arXiv (2018). Section 3 (simple birth–death–immigration model: steady-state statistics) and Section 4 (model with mutation). <https://doi.org/10.48550/arXiv.1806.00105> Published version: J Stat Phys, 173, 182-221, (2018), <https://doi.org/10.1007/s10955-018-2128-4>.
