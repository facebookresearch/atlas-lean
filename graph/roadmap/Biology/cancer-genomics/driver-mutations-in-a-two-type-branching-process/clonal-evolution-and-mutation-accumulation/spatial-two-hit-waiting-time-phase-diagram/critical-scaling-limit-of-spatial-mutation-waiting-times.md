# Critical scaling limit of spatial mutation waiting times

**Model.** Let $d \ge 1$ and $k \ge 1$, let $L > 0$, and let $\mathbb{T}_L^d = (\mathbb{R}/L\mathbb{Z})^d$ be the flat torus of side $L$ and volume $L^d$, with its Euclidean distance $|x - y|$. For $i = 1, \dots, k$, the opportunities for an $i$-th mutation are the points of a Poisson point process $\Pi_i$ on $\mathbb{T}_L^d \times [0, \infty)$ of rate $\mu_i > 0$ per unit volume and unit time, the processes $\Pi_1, \dots, \Pi_k$ being independent. At time $0$ every site has type $0$. A point $(y, s)$ of $\Pi_i$ at a site $y$ of type at least $i - 1$ at time $s$ starts a mutant region that grows at speed $\alpha > 0$: at each time $t \ge s$ it is the closed ball of radius $\alpha (t - s)$ around $y$, and its sites have type at least $i$. A site has type at least $i$ at time $t$ exactly when such a ball, from a point of $\Pi_i$, contains it. The waiting time $\sigma_k \in [0, \infty]$ for $k$ mutations is the first time some site has type $k$: the infimum of the times $s$ of the points $(y, s)$ of $\Pi_k$ with $y$ of type at least $k - 1$ at time $s$, and $\infty$ when there is none. For $c_1, \dots, c_k > 0$, $Z_{d,k}(c_1, \dots, c_k)$ denotes this waiting time for the model on the unit torus $\mathbb{T}_1^d$ with speed $1$ and rates $c_1, \dots, c_k$.

**Theorem (critical regime).** Let $d \ge 1$, $k \ge 2$ and $c_1, \dots, c_k > 0$. For each $n$, let $N_n > 0$, $\alpha_n > 0$ and $\mu_{n,1}, \dots, \mu_{n,k} > 0$, and let $\sigma_k^{(n)}$ be the waiting time for $k$ mutations of the model on the torus of side $N_n^{1/d}$, of volume $N_n$, with speed $\alpha_n$ and rates $\mu_{n,1}, \dots, \mu_{n,k}$, under a probability measure that may depend on $n$. If $N_n \to \infty$ and

$$
\frac{\mu_{n,i} N_n^{(d+1)/d}}{\alpha_n} \to c_i \qquad \text{for every } i \le k ,
$$

then the rescaled waiting times converge in distribution, as random variables with values in $[0, \infty]$,

$$
\frac{\alpha_n\,\sigma_k^{(n)}}{N_n^{1/d}} \Rightarrow Z_{d,k}(c_1, \dots, c_k) ;
$$

in particular each of them, and the limit, is almost everywhere measurable.

## Remarks

The source's claims beyond the statement above. Foo, Leder and Schweinsberg, Section 3, Case 3: "In this case the time at which the first mutation appears, the time at which the regions with one mutation spread to a significant fraction of the space, the time at which a second mutation appears, the time at which the regions with two mutations spread to a significant fraction of the space, and the time at which a third mutation appears are all the same order of magnitude." and "We have $N\mu\sigma_k \Rightarrow X$, (7) where $X$ is a nondegenerate random variable." There Section 3 takes $k \ge 3$ and $\mu_i = \mu$ for every $i$. The source is an unrefereed preprint, and the first passage is a heuristic.

The source's Corollary 13, the case $k = 2$ with $\mu_1 N^{(d+1)/d}/\alpha \to c_1$ and $\mu_2 \alpha^d/(N\mu_1)^{d+1} \to c_2$, in which $\alpha\sigma_2/N^{1/d} \Rightarrow Z_{d,2}(c_1, c_2c_1^{d+1})$, is [the critical scaling limit for two mutations](../../tendsto-in-distribution-waiting-time-two.md). Its Proposition 14, $\sum_{i=1}^k W_i \preceq Z_{d,k}(c_1, \dots, c_k) \preceq (k-1)\sqrt{d}/2 + \sum_{i=1}^k W_i$ in the stochastic order for independent $W_i \sim \mathrm{Exp}(c_i)$, is [the stochastic bounds on the unit-torus waiting time](../../waiting-time-stochastic-bounds.md). Its Proposition 15, $t^{-((k-1)d+k)}\,\mathbb{P}(Z_{d,k}(c_1, \dots, c_k) \le t) \to (d!)^{k-1}\gamma_d^{k-1}c_1\cdots c_k/((k-1)d+k)!$ as $t \to 0$ with $t > 0$, with $\gamma_d$ the volume of the unit ball of $\mathbb{R}^d$, is [the small-time asymptotics of the unit-torus waiting time](../../tendsto-waiting-time-cdf-div-pow.md).

## Expansion

The scaling limit is exact rescaling: shrinking space by $N^{1/d}$ and time by $N^{1/d}/\alpha$ makes balls grow at unit speed and turns the mutation rates into $\mu_iN^{(d+1)/d}/\alpha$; continuity of the law of $Z_{d,k}$ in the rates finishes the proof. The lower bound comes from letting each new type instantly cover the torus, the upper bound from suppressing further mutations until each sweep is complete, which takes at most the diameter $\sqrt{d}/2$ of the unit flat torus $\mathbb R^d/\mathbb Z^d$ (balls grow at unit speed). For small $t$, the expected type-$j$ volume satisfies $m_j(t) \le \int_0^tc_jm_{j-1}(u)\gamma_d(t-u)^d\,du$, and iterating with the Beta integral $\int_0^1y^a(1-y)^b\,dy = a!\,b!/(a+b+1)!$ gives the matching upper bound by Markov's inequality; the lower bound keeps only the first mutation of each type, whose successive inter-arrival times have explicit densities for $t < 1/2$. The exponent $(k-1)(d+1)$ of the incidence rate $\frac{d}{dt}\mathbb{P}(Z \le t)$ near $0$ differs from the Armitage–Doll power $t^{k-1}$ of nonspatial multistage carcinogenesis: each intermediate clone contributes $d$ extra powers from its growing volume.

## Sources

- Jasmine Foo, Kevin Leder, Jason Schweinsberg, "Mutation timing in a spatial model of evolution", arXiv:2001.01175 (2020): Section 3 (Case 3 heuristics for $k \ge 3$), Theorem 12 (critical scaling limit), Corollary 13 (two mutations), Propositions 14 and 15 (stochastic bounds and small-time asymptotics of $Z_{d,k}$). <https://doi.org/10.48550/arXiv.2001.01175>
