# Persistence above dK in binary splitting

This page concerns a population with carrying capacity $K$ in which each individual either splits in two or leaves no children, with a splitting probability that falls as the population grows. It asks how long a population that starts at or above a fraction $d < 1$ of $K$ takes to fall to $dK$ or below.

**Model.** Individuals live one generation. Write $Z_n$ for the population size in generation $n \in \mathbb N$. In a generation of size $z$, each individual independently has two children with probability $p(z) = K/(K+z)$ and none otherwise, so that

$$Z_{n+1} \mid Z_n = z \;\sim\; 2\,\mathrm{Bin}\!\left(z, \frac{K}{K+z}\right),$$

where $\mathrm{Bin}(k,p)$ denotes a binomial random variable with $k$ trials and success probability $p$. The mean offspring number $2K/(K+z)$ is above $1$ for $z < K$, equal to $1$ at the carrying capacity $z = K$, and below $1$ for $z > K$. $\mathbb P_z$ and $\mathbb E_z$ denote probability and expectation for the process started from $Z_0 = z$.

**Theorem.** (Lower band.) Fix $0 < d < 1$ and let $\tau^K$ be the first generation in which $Z_n \le dK$. With $c = \frac{d(1-d)^2}{8(1+d)}$, for every $K > 0$, every $n \in \mathbb N$ and every starting size $z \ge dK$, $\mathbb P_z(Z_1 > dK) \ge 1 - e^{-cK}$, $\mathbb P_z(\tau^K > n) \ge (1 - e^{-cK})^n$ and $\mathbb E_z[\tau^K] \ge e^{cK}$.

## Expansion

With $x = z/K$ and $f(x) = 2x/(1+x)$, the conditional mean of $Z_1$ is $Kf(x)$, and $f(x) > f(d) > d$ for $x > d$. A Chernoff/Janson lower-tail bound for the binomial, $\mathbb P(X \le kp - a) \le e^{-a^2/(2kp)}$, applied with $a = (2zp(z) - dK)/2$, gives $\mathbb P_z(Z_1 \le dK) \le \exp(-K(f(x)-d)^2/(4f(x)))$. The exponent is increasing in $f(x) > d$, so it is at least its value at $x = d$, which is $c$. The Markov property and induction give the geometric bound on $\tau^K$, and summing tail probabilities gives $\mathbb E[\tau^K] \ge e^{cK}$.

## Sources

- Kais Hamza, Peter Jagers, Fima C. Klebaner, "On the Establishment, Persistence, and Inevitable Extinction of Populations", arXiv (2014), arXiv:1410.2973. Section "A simple example with far-reaching conclusions", the binary-splitting result with the constant $c$ and its proof. <https://doi.org/10.48550/arXiv.1410.2973>. Published version: Journal of Mathematical Biology 72(4) (2016), 797–820, <https://doi.org/10.1007/s00285-015-0903-2>; locators above refer to the arXiv version.
