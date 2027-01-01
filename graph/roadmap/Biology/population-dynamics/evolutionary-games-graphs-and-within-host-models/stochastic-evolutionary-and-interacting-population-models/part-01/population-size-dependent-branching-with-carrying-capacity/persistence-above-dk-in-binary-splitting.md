# Persistence above dK in binary splitting

This page concerns a population with carrying capacity $K$ in which each individual either splits in two or leaves no children, with a splitting probability that falls as the population grows. It asks how long a population that starts at or above a fraction $d < 1$ of $K$ takes to fall to $dK$ or below.

**Model.** Individuals live one generation. Write $Z_n$ for the population size in generation $n \in \mathbb N$. In a generation of size $z$, each individual independently has two children with probability $p(z) = K/(K+z)$ and none otherwise, so that

$$Z_{n+1} \mid Z_n = z \;\sim\; 2\,\mathrm{Bin}\!\left(z, \frac{K}{K+z}\right),$$

where $\mathrm{Bin}(k,p)$ denotes a binomial random variable with $k$ trials and success probability $p$. The mean offspring number $2K/(K+z)$ is above $1$ for $z < K$, equal to $1$ at the carrying capacity $z = K$, and below $1$ for $z > K$. $\mathbb P_z$ and $\mathbb E_z$ denote probability and expectation for the process started from $Z_0 = z$.

**Theorem.** (Lower band.) Fix $0 < d < 1$ and let $\tau^K$ be the first generation in which $Z_n \le dK$. With $c = \frac{d(1-d)^2}{8(1+d)}$, for every $K > 0$, every $n \in \mathbb N$ and every starting size $z \ge dK$, $\mathbb P_z(Z_1 > dK) \ge 1 - e^{-cK}$, $\mathbb P_z(\tau^K > n) \ge (1 - e^{-cK})^n$ and $\mathbb E_z[\tau^K] \ge e^{cK}$.

## Remarks

The source's claims beyond the statement above. For $d = 1/2$, $c = 1/96 \approx 0.01$, so a population with carrying capacity $K = 1000$ that has reached half its capacity persists on average for at least about $e^{cK}$ generations, which the source puts at about 20,000 generations (Section 5, Theorem 7). The source concludes that long-lived populations of a couple of thousand individuals seem not to be threatened by demographic stochastic fluctuations over time periods of human scale, and that the real dangers lie in trends or varying environments that the model does not include (Section 5).

The model is an explicit instance of the general picture for population-size-dependent branching processes that are supercritical below $K$, critical at $K$ and subcritical above it: starting small, they reach size $dK$ with positive probability within $O(\log K)$ time (Section 3, Theorem 3); the density $Z_t/K$ then stays uniformly close to $1$ on compact time intervals and leaves a neighbourhood of $1$ after an expected time exponentially large in $K$ (Section 4, Theorems 4 and 6); and final extinction from $aK$, given that the maximum stays below $bK$, takes $O(\log K)$ time (Section 7, Theorem 11).

## Sources

- Kais Hamza, Peter Jagers, Fima C. Klebaner, "On the Establishment, Persistence, and Inevitable Extinction of Populations", arXiv (2014), arXiv:1410.2973. Section 3 (Theorem 3), Section 4 (Theorems 4 and 6), Section 5 "A simple example with far-reaching conclusions" (Theorem 7, the binary-splitting result with the constant $c$, and its proof), Section 7 (Theorem 11). <https://doi.org/10.48550/arXiv.1410.2973>. Published version: Journal of Mathematical Biology 72(4) (2016), 797–820, <https://doi.org/10.1007/s00285-015-0903-2>; locators above refer to the arXiv version.
