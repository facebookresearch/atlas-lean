# Limit theorem for stationary distributions of Langmuir birth–death processes

For each integer $N \ge 1$ and $i \in \{1, 2, 3\}$, let $X_N^{(i)}$ follow the unique stationary distribution of the [Langmuir birth–death process](langmuir-birth-death-process-and-lig-distribution.md) $M_i$ on $\{0, \dots, N\}$ with rate constants $c_1, c_2, c_3 > 0$, and set

$$
a = \frac{c_1}{c_3}, \qquad b = \frac{c_1 + c_2}{c_3}, \qquad Y_N^{(i)} = \frac{X_N^{(i)}}{N}.
$$

Since $c_1, c_2, c_3 > 0$, the parameters satisfy $0 < a < b$ and $b - a = c_2 / c_3 > 0$.

**Theorem.** As $N \to \infty$, $Y_N^{(i)} \xrightarrow{\mathcal{D}} \mathcal{Z}_i$ in distribution for $i = 1, 2, 3$, where

1. $\mathcal{Z}_1 \sim LIG(a, b)$ (the [Langmuir–incomplete gamma distribution](langmuir-incomplete-gamma-distribution.md));
2. $1 - \mathcal{Z}_2 \sim LIG(b - a, b)$;
3. $\mathcal{Z}_3 \sim \mathrm{Beta}(a,\, b - a)$.

In every case the limiting mean equals the deterministic Langmuir steady state $c_1/(c_1 + c_2) = a/b$.

## Depends on

- [Langmuir birth–death process](langmuir-birth-death-process-and-lig-distribution.md)
- [Langmuir–incomplete gamma distribution](langmuir-incomplete-gamma-distribution.md)
- [Stationary law of a finite birth–death chain](../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)

## Proof depends on

- [Stationary law of a finite birth–death chain](../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)
- [Moment recursion for the Langmuir–incomplete gamma distribution](moment-recursion-for-the-langmuir-incomplete-gamma-distribution.md)
- [Gamma-sum asymptotic for Langmuir birth–death weights](gamma-sum-asymptotic-for-langmuir-birth-death-weights.md)

## Expansion

For each finite $N \ge 1$, the stationary law is given explicitly by detailed balance, $p(k + 1) d(k + 1) = p(k) b(k)$. Multiplying detailed balance by $k^m$ and summing over $k = 0, \dots, N - 1$ yields, after dividing by $N^{m+1}$ and sending $N \to \infty$, the limiting moment recursion $\mu_{m+1} = \frac{m + a}{b}\mu_m - \frac{m}{b}p^*$ for $M_1$ (where $p^* = \lim_{N \to \infty} p(N)$) and $\mu_{m+1} = \frac{m + a}{m + b}\mu_m$ for $M_3$ (matching $\mathrm{Beta}(a, b - a)$). For $N > c_1 / c_3$, the sequence $a_N = c_1 N / (c_3 N - c_1)$ is defined, positive, and non-increasing with $a_N \downarrow a$ and $a_N - a = c_1^2 / \big(c_3 (c_3 N - c_1)\big) = O(1/N)$, while $b_N = (c_1 + c_2) N / (c_3 N + c_2) \to b$ for all $N \ge 1$. Expressing $p(N) = \Delta_N / (\Delta_N + 1)$ via the detailed-balance product and applying the [Gamma-sum asymptotic for Langmuir birth–death weights](gamma-sum-asymptotic-for-langmuir-birth-death-weights.md) to $(a_N, b_N)$ for $N > c_1 / c_3$ (the $k = N$ term omitted from $\Delta_N$'s denominator vanishes as $O(1/N)$) gives

$$
\lim_{N \to \infty} \Delta_N = \frac{b^a}{(b - a) e^b \Gamma(a, b)}
$$

and hence $p^* = \pi_{a, b}$. Because the supports lie in $[0, 1]$, tightness and uniqueness of the Hausdorff moment problem together with the [moment recursion for the Langmuir–incomplete gamma distribution](moment-recursion-for-the-langmuir-incomplete-gamma-distribution.md) yield part (1). For part (2), the reflected count $N - X_N^{(2)}$ has the same birth and death rates as an $M_1$ process with $c_1$ and $c_2$ interchanged, so part (1) gives $1 - \mathcal{Z}_2 \sim LIG(b - a, b)$.

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and theorem locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 3 (Theorem 1 and its proof), <https://doi.org/10.48550/arXiv.0802.1192>.
