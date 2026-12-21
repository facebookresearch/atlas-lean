# Martingale measures concentrating a random walk with retirement on two levels

Let $(\Omega, \mathcal G, (\mathcal G_n)_{n \ge 0}, P)$ and $(R_n)_{n \ge 1}$ be as in the definition of a [random walk with retirement](random-walk-with-retirement.md), satisfying its conditions 1–3. Let $0 < u < S_0 < v$ and $\varepsilon > 0$, let $N \ge 2$ be an integer with $(v/u)^{1/N} < \min\{1 + \varepsilon,\ S_0/u,\ v/S_0\}$ (such $N$ exist), and put $1 + \varepsilon' = (v/u)^{1/N}$, so $\varepsilon' \in (0, \varepsilon)$. Then there are $X_0 \in (S_0/(1 + \varepsilon'), S_0 (1 + \varepsilon'))$ and a [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $Q$ on $\mathcal G$ with $Q(B) = 0$ whenever $P(B) = 0$, such that the random walk with retirement $X_n = X_0 (1 + \varepsilon')^{\sum_{i \le n} R_i}$ is a [martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md) under $Q$ with respect to $(\mathcal G_n)$, $0 < X_n \le v$ for all $n$ and the limit $X_\infty = \lim_n X_n$ exists $Q$-almost surely, and

$$Q(X_\infty = v) = \frac{X_0 - u}{v - u}, \qquad Q(X_\infty = u) = \frac{v - X_0}{v - u}.$$

## Depends on

- [Random walk with retirement](random-walk-with-retirement.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Martingale measures for a random walk with retirement](martingale-measures-for-random-walks-with-retirement.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Proof

The proof applies part 1 of [the martingale-measure lemma](martingale-measures-for-random-walks-with-retirement.md), whose notation ($A_n$, $Z_n$, $L_n$, $\lambda_n$, $\mu_n$, the one-step identity of its step 2) it uses. All random variables are nonnegative, so all expectations exist in $[0, \infty]$.

1. *Grid.* Such $N$ exist since the three numbers in the minimum exceed 1. With $N$ and $\varepsilon'$ as in the statement, $u(1 + \varepsilon') < S_0$ and $S_0 (1 + \varepsilon') < v$. Let $i$ be the largest index in $\{0, \dots, N\}$ with $u (1 + \varepsilon')^i \le S_0$, and $X_0 = u(1 + \varepsilon')^i$. Then $1 \le i \le N - 1$ and $X_0 \le S_0 < X_0(1 + \varepsilon')$, so $X_0 \in (S_0/(1 + \varepsilon'), S_0(1 + \varepsilon'))$, and $u = X_0 (1 + \varepsilon')^j$, $v = X_0 (1 + \varepsilon')^k$ with $j = -i < 0 < k = N - i$. Write $K = k - j = N$ and $S_n = \sum_{m \le n} R_m$, so $X_n = X_0(1 + \varepsilon')^{S_n}$.
2. *Choice of $\alpha$.* Let $\tau = \min\{n \ge 0 : S_n \in \{j, k\}\}$ ($\min \emptyset = \infty$), a stopping time with $\tau \ge 1$, and $\alpha_n = 1_{\{\tau \le n - 1\}}$, which is $\mathcal G_{n-1}$-measurable. Before $\tau$, $\alpha_n = 0$, so $\lambda_n = \lambda = (1 + \varepsilon')/(2 + \varepsilon')$ and $\mu_n = \mu = 1/(2 + \varepsilon')$, with $\lambda + \mu = 1$. On $\{\tau = m\}$, $\alpha_{m+1} = 1$ and $\lambda_{m+1} = \mu_{m+1} = 0$.
3. *Weights after $\tau$.* On $(\Omega \setminus A_n) \cap \{\tau \le n - 1\}$ the walk has not retired at step $\tau + 1 \le n$, so $R_{\tau+1} \ne 0$, and $Z_{\tau + 1} = 0$ there; hence $L_n = 0$ on this set.
4. *Weights before $\tau$.* For a sign sequence $s \in \{-1, 1\}^n$, iterating the one-step identity (with $x = s_n, s_{n-1}, \dots$ and the factors $h = L_{m-1} 1_{\{R_1 = s_1, \dots, R_{m-1} = s_{m-1}\}}$, which are $\mathcal G_{m-1}$-measurable) gives

    $$E\bigl[L_n 1_{\{R_1 = s_1, \dots, R_n = s_n\}} 1_{\{\tau \ge n\}}\bigr] = w(s) 1_{s \in \mathcal S_n}, \qquad w(s) = \lambda^{\#\{m : s_m = -1\}} \mu^{\#\{m : s_m = 1\}},$$

    where $\mathcal S_n$ is the set of $s$ whose partial sums $\sum_{l \le m} s_l$ lie in $(j, k)$ for all $m \le n - 1$. Indeed $\{\tau \ge n\} \cap \{R = s\}$ is $\{R = s\}$ if $s \in \mathcal S_n$ and empty otherwise, and before $\tau$ the one-step identity contributes the factor $\lambda$ for a step $-1$ and $\mu$ for a step $+1$. Together with step 3, $E[L_n 1_{\Omega \setminus A_n}] = \sum_{s \in \mathcal S_n} w(s)$.

5. *Absorption.* Let $b = \lfloor (n - 1)/K \rfloor$ and cut the indices $1, \dots, bK$ into $b$ consecutive blocks of length $K$. If $s \in \mathcal S_n$ and a block starts after index $m$ with partial sum $\sigma \in (j, k)$, put $d = k - \sigma \in \{1, \dots, K - 1\}$: the first $d$ entries of the block are not all $+1$, since otherwise the partial sum would reach $k$ at an index $\le m + d \le n - 1$. Summing $w$ block by block, using $\lambda + \mu = 1$, the patterns of a block that satisfy this have total weight $1 - \mu^d \le 1 - \mu^K$ whatever the earlier entries, and the remaining indices contribute total weight at most 1. Hence

    $$E[L_n 1_{\Omega \setminus A_n}] = \sum_{s \in \mathcal S_n} w(s) \le (1 - \mu^K)^{\lfloor (n - 1)/K \rfloor} \to 0.$$

6. *The measure.* Part 1 of the martingale-measure lemma now gives the probability measure $Q(B) = E[L 1_B]$ with $Q(B) = 0$ whenever $P(B) = 0$, under which $X$ is a martingale, and for which

    $$Q(B \cap \{R_n = 0\} \cap \{R_{n-1} \ne 0\}) = E_Q[\alpha_n 1_{B \cap \{R_{n-1} \ne 0\}}]$$

    for $B \in \mathcal G_{n-1}$.

7. *Behaviour under $Q$.* With $B = \{\tau \ge n\}$, step 6 gives $Q(\{R_n = 0, R_{n-1} \ne 0, \tau \ge n\}) = 0$: under $Q$ the walk does not retire at a step $n \le \tau$. With $B = \{\tau = n - 1\}$ and complements,

    $$Q(\{R_n \ne 0, R_{n-1} \ne 0, \tau = n - 1\}) = E_Q[(1 - \alpha_n) 1_{\{R_{n-1} \ne 0, \tau = n - 1\}}] = 0:$$

    the walk retires at step $\tau + 1$ if it has not retired before. By condition 3 and $Q \ll P$, $Q$-almost surely the walk retires at some step, and by condition 1 it then stays retired. Hence $Q$-almost surely $\tau < \infty$, retirement happens exactly at $\tau + 1$, $S_n \in [j, k]$ for all $n$, and $X_n = X_\tau \in \{u, v\}$ for $n \ge \tau$. So $X_\infty = X_\tau$ exists, takes values in $\{u, v\}$, and $0 \le X_n \le v$ for all $n$, $Q$-almost surely.

8. *The two-point law.* The martingale property gives $E_Q[X_n] = X_0$ for all $n$. By dominated convergence with the constant bound $v$, $E_Q[X_\infty] = X_0$, that is, $u\, Q(X_\infty = u) + v\, Q(X_\infty = v) = X_0$ with $Q(X_\infty = u) + Q(X_\infty = v) = 1$, which gives the stated probabilities.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma 2.7 and equation (11). The proof here is written out in full; it uses the same choice of $\alpha$ (zero up to the first hitting time of $\{u, v\}$, one afterwards) and the same grid as the source, with the convergence of the density obtained from the absorption bound of step 5 through part 1 of the martingale-measure lemma.
