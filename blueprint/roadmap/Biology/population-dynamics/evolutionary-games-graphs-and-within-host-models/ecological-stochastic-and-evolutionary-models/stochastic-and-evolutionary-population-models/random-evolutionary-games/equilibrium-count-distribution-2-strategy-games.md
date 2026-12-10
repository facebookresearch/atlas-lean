# Equilibrium count distribution, 2-strategy games

This page concerns random asymmetric $d$-player games with two strategies and Gaussian payoff differences. It asks for the exact probability that such a game has a given number of internal equilibria, expressed through the roots of the associated random polynomial.

**Setting.** An infinite population plays $d$-player games with two strategies at frequencies $x$ and $1-x$, under the replicator dynamics. The game is *asymmetric*: payoffs depend on the order of co-players. For each ordering of the $d-1$ co-players, the payoff difference is the payoff to strategy 1 minus the payoff to strategy 2 against that ordering. The aggregated coefficient $b_k$ is the sum of these payoff differences over the $\binom{d-1}{k}$ orderings in which $k$ co-players use strategy 1. An internal equilibrium is a rest point with $x \in (0,1)$. After the substitution $y = x/(1-x)$, the internal equilibria are the positive roots of $\sum_{k=0}^{N}b_ky^k$, where $N = d-1$. Let $\mathcal{N}_{d,2}$ be the number of internal equilibria. Write $\delta_i = \binom{d-1}{i}$. With i.i.d. standard Gaussian payoff differences, $b_k = \delta_k^{1/2}\xi_k$, where $\xi_0,\dots,\xi_N$ are i.i.d. standard Gaussian random variables.

For $x_1,\dots,x_{N-2k} \in \mathbb{R}$ (candidate real roots), $r_1,\dots,r_k > 0$ and $\alpha_1,\dots,\alpha_k \in (0,\pi)$ (moduli and arguments of candidate non-real root pairs), let $z = (x_1,\dots,x_{N-2k}, r_1e^{\pm i\alpha_1},\dots,r_ke^{\pm i\alpha_k})$. Let $\sigma_j$ be the $j$-th elementary symmetric polynomial of $z$, with $\sigma_0 = 1$, and let $\Delta = \prod_{i<j}|z_i - z_j|$. $\Gamma$ is Euler's gamma function.

**Theorem.** Let $b_k = \delta_k^{1/2}\xi_k$ with $\xi_k$ i.i.d. standard Gaussian, as above. For $0 \le m \le N$ the probability of exactly $m$ internal equilibria is $p_m = \sum_{k=0}^{\lfloor (N-m)/2 \rfloor}p_{m,2k,N-m-2k}$, where $p_{m,2k,N-m-2k}$ is the probability of $m$ positive, $2k$ non-real and $N-m-2k$ negative roots, and

$$p_{m,2k,N-m-2k} = \frac{2^k}{m!\,k!\,(N-m-2k)!}\,\frac{\Gamma(d/2)}{\pi^{d/2}\prod_{i=0}^{N}\delta_i^{1/2}}\int_{(0,\infty)^m}\int_{(-\infty,0)^{N-m-2k}}\int_{(0,\infty)^k}\int_{(0,\pi)^k} r_1\cdots r_k\Big(\sum_{i=0}^{N}\frac{\sigma_i^2}{\delta_i}\Big)^{-d/2}\Delta\;d\alpha\,dr\,dx,$$

with $x_1,\dots,x_m$ ranging over $(0,\infty)$ and $x_{m+1},\dots,x_{N-2k}$ over $(-\infty,0)$.

## Expansion

The formula is Zaporozhets' change of variables from coefficients to roots; for Gaussian $b_k$ the integral over the leading coefficient $a$ is a Gaussian moment. The Gaussian density is even in each coordinate and $\delta_i = \delta_{N-i}$, so the Gaussian formula holds as printed in the source. The root-count distribution comes from a general formula for the joint density of zeros of random polynomials.

## Sources

- Manh Hong Duong and The Anh Han, "Random evolutionary games and random polynomials", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 481 (2025), 20240911, <https://doi.org/10.1098/rspa.2024.0911>; numbering as in arXiv:2304.13831: Theorem 3.3 (Section 3.3).
