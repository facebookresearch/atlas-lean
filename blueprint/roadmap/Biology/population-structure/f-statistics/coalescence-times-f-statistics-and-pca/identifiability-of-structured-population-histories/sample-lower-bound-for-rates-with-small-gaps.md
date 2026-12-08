# Sample lower bound for rates with small gaps

This page asks how many samples are needed to tell apart two mixtures of $k$ exponentials. The rates of the two mixtures share one value, and the other rates are separated by a small gap $\Delta$. The answer is given as a function of $\Delta$ and $k$.

**Setting.** A *mixture of $k$ exponentials* is the law of a random variable $T \ge 0$ with $\mathbb{P}(T \ge t) = \sum_{i=1}^k a_i e^{-\lambda_i t}$, with positive weights $a_i$ summing to $1$ and rates $\lambda_i$. Two such mixtures, with rates $\lambda_1, \dots, \lambda_k$ and $\mu_1, \dots, \mu_k$, *share one rate* when $\lambda_1 = \mu_1$. They are *separated by $\Delta$* when the other rates $\lambda_2, \dots, \lambda_k, \mu_2, \dots, \mu_k$ are distinct and any two of them differ by at least $\Delta$. A pair *requires* $N$ samples when, with $N$ independent samples from one of the two mixtures (each with prior probability $1/2$), every test that decides which mixture produced them has a probability of error close to $1/2$ unless $N$ is that large. Here $\gtrsim$ means at least up to a constant factor.

**Theorem.** Let $k > 1$, let $m > 2(k-1)$ be an integer, and consider pairs of mixtures of $k$ exponentials. With rates in $(0,1]$ separated by $\Delta = 1/(m + 2k)$ and sharing one rate, there are pairs requiring $N \gtrsim \Delta^{-\Omega(k)}$ samples.

## Expansion

Mixtures of exponentials are Laplace transforms of discrete measures, and two such mixtures with $2k$ well-separated rates can match on their first $\approx 2k$ moments, with the residual difference shrinking like $\Delta^{k}$ (a Turán-type construction); Le Cam's two-point method then gives the testing lower bounds.

## Sources

- Younhun Kim, Frederic Koehler, Ankur Moitra, Elchanan Mossel and Govind Ramnarayan, "How Many Subpopulations Is Too Many? Exponential Lower Bounds for Inferring Population Histories", J. Comput. Biol. 27 (2020), 613–625, <https://doi.org/10.1089/cmb.2019.0318>; conference version in Research in Computational Molecular Biology (RECOMB 2019), Lecture Notes in Comput. Sci. 11467, Springer (2019), 136–157, <https://doi.org/10.1007/978-3-030-17083-7_9>; arXiv:1811.03177 (2018), <https://doi.org/10.48550/arXiv.1811.03177>: Theorem thm:turan-sample-complexity-intro (Section "Strong information-theoretic lower bounds"), an informal restatement of Corollary cor:turan-tv.
