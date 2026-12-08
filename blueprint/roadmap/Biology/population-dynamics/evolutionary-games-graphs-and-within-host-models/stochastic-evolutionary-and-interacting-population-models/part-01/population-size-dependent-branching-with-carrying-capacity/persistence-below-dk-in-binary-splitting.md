# Persistence below dK in binary splitting

This page concerns a population with carrying capacity $K$ in which each individual either splits in two or leaves no children, with a splitting probability that falls as the population grows. It asks how long a population that starts at or below a multiple $d > 1$ of $K$ takes to reach $dK$ or more.

**Model.** Individuals live one generation. Write $Z_n$ for the population size in generation $n \in \mathbb N$. In a generation of size $z$, each individual independently has two children with probability $p(z) = K/(K+z)$ and none otherwise, so that

$$Z_{n+1} \mid Z_n = z \;\sim\; 2\,\mathrm{Bin}\!\left(z, \frac{K}{K+z}\right),$$

where $\mathrm{Bin}(k,p)$ denotes a binomial random variable with $k$ trials and success probability $p$. The mean offspring number $2K/(K+z)$ is above $1$ for $z < K$, equal to $1$ at the carrying capacity $z = K$, and below $1$ for $z > K$. $\mathbb P_z$ and $\mathbb E_z$ denote probability and expectation for the process started from $Z_0 = z$.

**Theorem.** (Upper band.) For $d > 1$, with $c_1 = (d-1)^2/(8(d+1))$ and $\tau^K$ the first generation with $Z_n \ge dK$, for every $z \le dK$: $\mathbb P_z(Z_1 < dK) \ge 1 - e^{-c_1K}$, $\mathbb P_z(\tau^K > n) > (1 - e^{-c_1K})^n$ and $\mathbb E_z[\tau^K] > e^{c_1K}$.

## Expansion

With $x = z/K$ and $f(x) = 2x/(1+x)$, the conditional mean of $Z_1$ is $Kf(x)$. The upper band uses $k - \mathrm{Bin}(k,p) \overset{d}{=} \mathrm{Bin}(k,1-p)$ and the Chernoff/Janson lower-tail bound for the binomial, $\mathbb P(X \le kp - a) \le e^{-a^2/(2kp)}$. The Markov property and induction give the geometric bound on $\tau^K$, and summing tail probabilities gives the bound on $\mathbb E_z[\tau^K]$.

## Sources

- Kais Hamza, Peter Jagers, Fima C. Klebaner, "On the Establishment, Persistence, and Inevitable Extinction of Populations", arXiv (2014), arXiv:1410.2973. Section "A simple example with far-reaching conclusions", the theorem on leaving the band around the carrying capacity upwards, with the constant $c_1$. <https://doi.org/10.48550/arXiv.1410.2973>. Published version: Journal of Mathematical Biology 72(4) (2016), 797–820, <https://doi.org/10.1007/s00285-015-0903-2>; locators above refer to the arXiv version.
