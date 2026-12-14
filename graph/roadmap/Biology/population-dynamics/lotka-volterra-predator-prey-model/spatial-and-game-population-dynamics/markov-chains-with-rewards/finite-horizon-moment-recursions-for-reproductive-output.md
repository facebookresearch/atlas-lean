# Finite-horizon moment recursions for reproductive output

**Setting.** An individual moves among $\tau \ge 1$ living and $\alpha \ge 1$ dead states, with transition matrix

$$P = \begin{pmatrix} U & 0 \\ M & I_\alpha \end{pmatrix},$$

whose entry $P(i, j)$ is the probability of moving from state $j$ to state $i$: $U$ is the real $\tau \times \tau$ block among the living states, $M$ the real $\alpha \times \tau$ block from the living to the dead states and $I_\alpha$ the identity on the dead states, and $P$ is column-stochastic (nonnegative entries, each column summing to $1$). The spectral radius of $U$ is less than $1$. The transition from $j$ to $i$ pays a reward with law $q(i, j)$, a probability measure on $\mathbb R$: the point mass at $0$ when $j$ is dead, and one for which $r^k$ is integrable for each positive integer $k$ when $j$ is living. For each living state $j$, let $\mu_j$ be a probability measure on the paths $(x_0, r_0), (x_1, r_1), \dots$ of states and rewards under which, for every $n$, all states $y_0, \dots, y_n$ and all measurable sets $B_0, \dots, B_{n-1}$, the paths with $x_u = y_u$ for $u \le n$ and $r_u \in B_u$ for $u < n$ have measure $[y_0 = j] \prod_{u<n} P(y_{u+1}, y_u)\, q(y_{u+1}, y_u)(B_u)$, where $[y_0 = j]$ is $1$ if $y_0 = j$ and $0$ otherwise. The reward collected at time $u$ is $r_u$ if $x_u$ is living and $0$ if it is dead. Let $R_k$ be the matrix of $k$-th [reward moments](reward-moments.md), $R_k(i, j) = \int r^k \, dq(i, j)(r)$, let $\mathbf 1$ be the vector of ones, and let $\rho_k(t)$ be the vector, by current state, of $k$-th moments of the reward still to be collected over the next $t$ transitions: at a living state $j$, the integral against $\mu_j$ of the $k$-th power of the sum of the rewards collected at times $0, \dots, t - 1$; at a dead state, $1$ for $k = 0$ and $0$ for $k \ge 1$.

**Moment recursions.** $\rho_0(t) = \mathbf 1$ for every $t$, $\rho_k(0) = 0$ for $k \ge 1$, and for all nonnegative integers $k$ and $t$, with $\circ$ the entrywise product,

$$\rho_k(t+1) = \sum_{j=0}^{k} \binom{k}{j}\,(P \circ R_{k-j})^{\mathsf T}\rho_j(t);$$

in particular

$$\rho_1(t+1) = (P\circ R_1)^{\mathsf T}\mathbf 1 + P^{\mathsf T}\rho_1(t),$$

$$\rho_2(t+1) = (P\circ R_2)^{\mathsf T}\mathbf 1 + 2(P\circ R_1)^{\mathsf T}\rho_1(t) + P^{\mathsf T}\rho_2(t),$$

$$\rho_3(t+1) = (P\circ R_3)^{\mathsf T}\mathbf 1 + 3(P\circ R_2)^{\mathsf T}\rho_1(t) + 3(P\circ R_1)^{\mathsf T}\rho_2(t) + P^{\mathsf T}\rho_3(t).$$

**Lifetime limit.** Let the lifetime output $L$ of a path be the sum of all the rewards it collects, read as $0$ when they are not summable, and let $\rho_k$ be the vector, by living state $j$, of the integrals of $L^k$ against $\mu_j$, the $k$-th moments of lifetime reward. As $t \to \infty$, $\rho_k(t)$ converges to the vector equal to $\rho_k$ at the living states and, at the dead states, to $1$ for $k = 0$ and $0$ for $k \ge 1$. For every $m \ge 1$,

$$\rho_m = N^{\mathsf T} \Big[ Z (P \circ R_m)^{\mathsf T} \mathbf 1 + \sum_{k=1}^{m-1} \binom{m}{k} (U \circ \widetilde R_{m-k})^{\mathsf T} \rho_k \Big],$$

where $N = (I_\tau - U)^{-1}$ with $I_\tau$ the identity on the living states, $Z$ is the restriction of vectors to the living states and $\widetilde R_k = Z R_k Z^{\mathsf T}$ is the block of $R_k$ among the living states. By [moments of lifetime reproductive output](moments-of-lifetime-reproductive-output.md), $L^k$ is integrable against each $\mu_j$ for $k \ge 1$, and $I_\tau - U$ is invertible.

## Related topics

- [Moment recursions in a variable environment](../../../../not-yet-classified/variable-environment-moment-recursions.md): when the environment moves among finitely many states by a column-stochastic matrix and each environment has its own transition matrix and reward laws, the pairs (stage, environment) form one chain, built with the vec-permutation matrix, whose finite-horizon reward moments obey the same recursion, and summing them with nonnegative weights gives the corresponding weighted reward integrals by initial stage.

## Sources

- H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output", PLoS ONE 6(6) (2011) e20809, section "Analysis", Proposition 1 and Eqs. (3), (9)–(13), (24)–(27), <https://doi.org/10.1371/journal.pone.0020809>, PMCID PMC3126812. Proposition 1 and Eqs. (9)–(13) are stated there for a life cycle with one absorbing state (death) and $t = 0, \dots, T - 1$ steps remaining before a terminal time $T$; the paper notes after Eq. (9) that the mean converges, and in the section "Discussion" that all the moments converge, as $t \to \infty$, to those of lifetime reward. The recursions for $\alpha \ge 1$ dead states and for $k = 0$ are derived here.
- S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis", *Theoretical Ecology* 10 (2017) 355–374, Theorem 1, the closed form, which is stated there for $\tau$ transient and $\alpha$ absorbing states, <https://doi.org/10.1007/s12080-017-0335-2> (PMC6979506).
