# Semimartingale market and arbitrage of the first kind

Let $(\Omega, \mathcal F, (\mathcal F(t))_{t \in \mathbb R_+}, P)$ be a filtered probability space with a right-continuous filtration, every event in $\mathcal F(0)$ of $P$-probability $0$ or $1$, a finite stopping time $T$ as horizon with $\mathcal F(T) = \mathcal F$, and all processes constant after $T$. Let $S$ be a real-valued semimartingale, the discounted price of a traded security.

- For $x \in \mathbb R$ and a predictable $S$-integrable process $\vartheta$, the *wealth process* is $X^{x, \vartheta} = x + \int_0^\cdot \vartheta(t)\,dS(t)$, and $\mathcal X$ is the set of all nonnegative wealth processes.
- An *equivalent local martingale deflator* (ELMD) is a nonnegative process $Z$ with $Z(0) = 1$ and $Z(T) > 0$ such that $ZX$ is a local martingale for every $X \in \mathcal X$.
- An $\mathcal F(T)$-measurable random variable $\xi$ is an *arbitrage of the first kind* if $P[\xi \ge 0] = 1$, $P[\xi > 0] > 0$, and for every $x > 0$ some $X^{x, \vartheta} \in \mathcal X$ satisfies $X^{x, \vartheta}(T) \ge \xi$. Condition $\mathrm{NA}_1$ holds if there is no arbitrage of the first kind.

## Sources

- C. Kardaras, "Market viability via absence of arbitrage of the first kind", *Finance and Stochastics* 16(4):651–667, 2012, <https://doi.org/10.1007/s00780-012-0172-5>, read from the published version linked on the author's publication page <http://stats.lse.ac.uk/kardaras/>: Section 2.1–2.4, (2.1) and the definitions of $\mathcal X$, ELMD, arbitrage of the first kind and $\mathrm{NA}_1$.
