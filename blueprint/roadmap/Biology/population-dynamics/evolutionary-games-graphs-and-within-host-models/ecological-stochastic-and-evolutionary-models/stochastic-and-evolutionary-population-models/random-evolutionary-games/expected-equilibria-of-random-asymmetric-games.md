# Expected equilibria of random asymmetric games

This page concerns random $d$-player games with $n$ strategies in which a player's payoff depends on the order of its co-players. It asks how many internal equilibria of the replicator dynamics such a game has on average when the payoff differences are Gaussian.

**Setting.** An infinite population plays $d$-player games with $n$ strategies at frequencies $x_1,\dots,x_n$. The focal player using strategy $i_0$ against the ordered group $(i_1,\dots,i_{d-1})$ receives payoff $\alpha^{i_0}_{i_1,\dots,i_{d-1}}$, so its fitness is $\pi_{i_0} = \sum \alpha^{i_0}_{i_1,\dots,i_{d-1}}x_{i_1}\cdots x_{i_{d-1}}$, and the replicator dynamics are $\dot x_i = x_i(\pi_i - \langle\pi\rangle)$, where $\langle\pi\rangle = \sum_k x_k\pi_k$ is the average fitness. The payoff differences are $\alpha^{i}_{i_1,\dots,i_{d-1}} - \alpha^{n}_{i_1,\dots,i_{d-1}}$. The game is *asymmetric* when payoffs depend on the order of co-players, so that the payoff differences between strategy $i$ and strategy $n$ against the $\binom{d-1}{k_1,\dots,k_{n-1}}$ orderings of each co-player composition $(k_1,\dots,k_{n-1})$ are independent; their sum over orderings is the aggregated coefficient $b^i_{k_1,\dots,k_{n-1}}$. Here $k_j$ is the number of co-players using strategy $j$, and the remaining $d-1-\sum_j k_j$ co-players use strategy $n$. An internal equilibrium is a rest point with all $x_i \in (0,1)$; after the substitution $y_i = x_i/x_n$, internal equilibria are the positive common roots of

$$\sum_{k_1+\dots+k_{n-1}\le d-1}b^i_{k_1,\dots,k_{n-1}}\,y_1^{k_1}\cdots y_{n-1}^{k_{n-1}} = 0,\qquad i = 1,\dots,n-1.$$

Write $k = (k_1,\dots,k_{n-1})$ and $\binom{d-1}{k} = \binom{d-1}{k_1,\dots,k_{n-1}}$. With i.i.d. standard Gaussian payoff differences, $b^i_k = \binom{d-1}{k}^{1/2}\xi^i_k$ with i.i.d. standard Gaussian $\xi^i_k$, and these equations form exactly a Kostlan–Shub–Smale (elliptic) system of random polynomials of degree $d-1$ in $n-1$ variables. Let $\mathcal{N}_{d,n}$ be the number of internal equilibria.

**Theorem.** Let the payoff differences be i.i.d. standard Gaussian, so $b^i_k = \binom{d-1}{k}^{1/2}\xi^i_k$ as above. Then $\mathbb{E}(\mathcal{N}_{d,n}) = 2^{-(n-1)}(d-1)^{(n-1)/2}$.

## Expansion

Summing independent payoff differences over the $\binom{d-1}{k}$ orderings gives coefficients of variance $\binom{d-1}{k}$. These are exactly the Kostlan–Shub–Smale variances, whose distribution is invariant under orthogonal changes of variables on projective space. Kac–Rice formulas then give the expected number of real roots of the system, $(d-1)^{(n-1)/2}$ (Shub–Smale), and the positivity constraint keeps a $2^{-(n-1)}$ fraction by symmetry under $y_i \mapsto -y_i$. The source's Lemma 2.1 equates $2^{n-1}\mathcal N_{d,n}$ with the Kostlan–Shub–Smale count, which is true only in expectation; that is enough for the mean. Biologically, the number of internal equilibria measures the potential for stable coexistence of strategies, i.e. behavioral or biological diversity.

## Sources

- Manh Hong Duong and The Anh Han, "Random evolutionary games and random polynomials", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 481 (2025), 20240911, <https://doi.org/10.1098/rspa.2024.0911>; numbering as in arXiv:2304.13831: Theorem 3.1 (Section 3.1).
