# Binomial survival of independently decaying atoms

If $N_0$ atoms change independently, each at the constant rate $\lambda$, the number unchanged at time $t$ is binomial with success probability $e^{-\lambda t}$: its mean follows the exponential law of radioactive change and its variance is $N_0 e^{-\lambda t}(1 - e^{-\lambda t})$.

Let $N_0 \ge 1$ be an integer and $\lambda > 0$, and let $T_1, \dots, T_{N_0}$ be independent random lifetimes, each exponentially distributed with rate $\lambda$, so $P(T_i > t) = e^{-\lambda t}$ for $t \ge 0$. For $t \ge 0$ let $S(t)$ be the number of $i$ with $T_i > t$.

1. $S(t)$ is binomial with $N_0$ trials and success probability $e^{-\lambda t}$:

    $$P(S(t) = k) = \binom{N_0}{k} e^{-k\lambda t}\left(1 - e^{-\lambda t}\right)^{N_0 - k}, \qquad k = 0, 1, \dots, N_0 .$$

2. $\mathbb{E}\, S(t) = N_0 e^{-\lambda t}$ and $\operatorname{Var} S(t) = N_0 e^{-\lambda t}(1 - e^{-\lambda t})$, so the relative spread is $\sqrt{\operatorname{Var} S(t)} / \mathbb{E}\, S(t) = \sqrt{(e^{\lambda t} - 1)/N_0}$.
3. For $0 \le s \le t$ and every $k$ with $P(S(s) = k) > 0$, conditionally on $S(s) = k$ the count $S(t)$ is binomial with $k$ trials and success probability $e^{-\lambda(t - s)}$. Hence $\mathbb{E}[S(t) \mid S(s)] = S(s)\, e^{-\lambda (t - s)}$: in expectation the same fraction $1 - e^{-\lambda\tau}$ of what remains changes in every interval of length $\tau$, whatever happened before.
4. The number of changes in $(s, t]$, $S(s) - S(t)$, is binomial with $N_0$ trials and success probability $e^{-\lambda s} - e^{-\lambda t}$.
5. With the half-life $t_{1/2} = \log 2 / \lambda$, $\mathbb{E}\, S(t + t_{1/2}) = \tfrac12\, \mathbb{E}\, S(t)$ for every $t \ge 0$.

The sources state the deterministic law $N(t) = N_0 e^{-\lambda t}$, obtained from measured activities, and read it as a constant proportion of the remaining matter changing per unit time. The independent-lifetime model is the idealization whose mean is that law; it adds fluctuations, which are relatively large when $N_0 e^{-\lambda t}$ is small. Counts from a source whose activity is steady over the observation are treated on [Poisson law of counts from a steady source](poisson-law-of-counts-from-a-steady-source.md).

## Expansion

Part 1: the events $\{T_i > t\}$ are independent, each of probability $e^{-\lambda t}$, so $S(t)$ is a sum of $N_0$ independent Bernoulli variables. Part 2 is the binomial mean and variance, and $(1 - p)/p = e^{\lambda t} - 1$ for $p = e^{-\lambda t}$. Part 3 uses independence and the memoryless property $P(T_i > t \mid T_i > s) = e^{-\lambda (t - s)}$. Part 4: $S(s) - S(t)$ counts the $i$ with $s < T_i \le t$. For part 3, first condition on the identities of the $k$ survivors at time $s$: their independent remaining lifetimes have the same exponential law. The distribution of the count at $t$ depends only on $k$, not on their identities.

Statement prerequisites:

- [Half-life of exponential decay](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/half-life.md): the half-life in part 5

Proof prerequisites:

- [Half-life of exponential decay](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/half-life.md): $e^{-\lambda t_{1/2}} = 1/2$ for $\lambda > 0$
- [Distribution of a sum of independent Bernoulli variables](../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf.md): specialize to equal success probabilities for the survivor and interval counts.
- [The memoryless property characterizes the exponential law](../../../Probability/distributions/continuous/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): use the exponential-to-memoryless direction for conditional survival.

## Sources

- E. Rutherford and F. Soddy, "Radioactive change", *Philosophical Magazine*, Series 6, 5 (1903), 576–591, Section 4, "The law of radioactive change", pp. 580–581: the experimental law $I_t / I_0 = e^{-\lambda t}$ and its reading as a constant proportion changing per unit time. [doi:10.1080/14786440309462960](https://doi.org/10.1080/14786440309462960)
- E. Rutherford and F. Soddy, "The cause and nature of radioactivity. Part I", *Philosophical Magazine*, Series 6, 4 (1902), 370–396, Section IV, pp. 380–382: observed geometric decay of a separated product (data). [doi:10.1080/14786440209462856](https://doi.org/10.1080/14786440209462856)
