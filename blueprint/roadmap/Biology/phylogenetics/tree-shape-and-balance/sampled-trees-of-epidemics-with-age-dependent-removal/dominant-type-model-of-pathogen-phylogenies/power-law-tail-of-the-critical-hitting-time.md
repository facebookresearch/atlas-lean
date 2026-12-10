# Power-law tail of the critical hitting time

This page looks at the Liggett–Schinazi birth–death model of pathogen types at the critical birth rate $\lambda = 1$. It asks how the time to go back from two types alive to a single type is distributed, and whether this time and the return time to a single type have a finite mean.

**Model (Liggett–Schinazi).** The number of pathogen types alive is a birth–death chain $N(t)$ in continuous time $t \ge 0$ with birth rate $\lambda N$ and death rate $N$, where $\lambda > 0$. Each new type receives an independent fitness value, and a death removes the type with the lowest fitness. When only one type is alive it cannot die, so state $1$ reflects. The critical case is $\lambda = 1$, where the birth and death rates are equal.

**Notation.** $\Pr$ denotes probability and $\mathbb{E}$ denotes expectation. A positive random variable $Y$ has a **power-law tail** with exponent $\gamma > 0$ and constant $C$ if $\lim_{y\to\infty} y^{\gamma}\Pr(Y > y) = C$. $X\sim\operatorname{Exp}(\lambda)$ means that $X$ is exponentially distributed with rate $\lambda$. Here $X$ is the time the chain spends in state $1$ before it jumps to state $2$.

**Lemma.** Let $\lambda = 1$ and let $H$ be the hitting time of state $1$ starting from state $2$. It is a positive random variable with
$$\lim_{t\to\infty} t\,\Pr(H > t) = 1,$$
so $H$ has a power-law tail with exponent $\gamma = 1$ and constant $C = 1$. In particular $\mathbb{E}H = \infty$, and every moment $\mathbb{E}H^m$ with $m \ge 1$ is infinite. The return time from $1$ to $1$ is $X + H$ with $X\sim\operatorname{Exp}(\lambda)$, so it also has infinite mean.

An earlier claim that $\Pr(H\le t) = t/(t+1)$ exactly is false. Only the tail asymptotics hold.

## Expansion

The tail limit comes from the exact analysis of the critical chain by Bartoszek and Krzemiński. Since $\Pr(H > y)\sim 1/y$, the integral $\mathbb{E}H^m = \int_0^\infty\Pr(H^m > y)\,dy$ diverges for every $m\ge1$. Heavy-tailed excursions away from a single type are what keep the probability of unchanged dominance strictly positive at $\lambda = 1$. Because the excursions have infinite mean length, a direct Gillespie simulation undersamples the right tail of $H$. The source therefore uses a hybrid scheme. It fixes a tail proportion $p$ and sets $T_{\min} = 1/p$, so that $\Pr(H > T_{\min})\approx p$. It then simulates the embedded chain (holding rate $2N$, up and down steps equally likely) until it hits $1$ or exceeds $T_{\min}$, and in the second case draws the value from the asymptotic law $\Pr(H > y) \approx 1/y$ on $[T_{\min},\infty)$.

## Sources

- K. Bartoszek, "Simulating an infinite mean waiting time", arXiv:1907.10117 (2019), Section 1, Lemma 1.2, <https://doi.org/10.48550/arXiv.1907.10117>.
