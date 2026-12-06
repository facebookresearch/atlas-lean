# Golub–Jackson wisdom of crowds in DeGroot learning

For primitive row-stochastic DeGroot matrices $T^{(n)}$ with stationary probability vectors $\pi^{(n)}$ and independent noisy signals of common mean $\mu$ and bounded positive variances, the DeGroot consensus limit $\pi^{(n)} \cdot x^{(n)}$ of signals in $[0, 1]$ converges to $\mu$ in probability if and only if $\max_i \pi_i^{(n)} \to 0$.

## Statement

For each integer $n \ge 1$, let $T^{(n)} \in \mathbb{R}^{n \times n}$ be a primitive row-stochastic matrix with unique left Perron probability vector $\pi^{(n)} \in (0, 1]^n$ ($\pi^{(n)} T^{(n)} = \pi^{(n)}$, $\sum_{i=1}^n \pi_i^{(n)} = 1$). Let $\mu \in \mathbb{R}$, and suppose the initial belief vector $x^{(n)} = (x_1^{(n)}, \dots, x_n^{(n)})$ has independent coordinates with $\mathbb{E}[x_i^{(n)}] = \mu$ and positive variances bounded between $\sigma_{\min}^2 > 0$ and $\sigma_{\max}^2 < \infty$.

By DeGroot convergence, for each $n$ the belief vector $(T^{(n)})^t x^{(n)}$ converges as $t \to \infty$ to the consensus value $B_n = \sum_{i=1}^n \pi_i^{(n)} x_i^{(n)}$. Then:

(**Convergence in probability under bounded signals**, Golub and Jackson, Lemma 1.) If the independent signals $x_i^{(n)}$ take values in $[0, 1]$ with $\mathbb{E}[x_i^{(n)}] = \mu$ and $\operatorname{Var}(x_i^{(n)}) \ge \sigma_{\min}^2 > 0$, then $B_n \xrightarrow{\mathbb{P}} \mu$ as $n \to \infty$ if and only if $\max_{1 \le i \le n} \pi_i^{(n)} \to 0$.

## Proof idea

Because $\sum_{i=1}^n \pi_i^{(n)} = 1$, $\mathbb{E}[B_n] = \mu$, and independence gives

$$
\operatorname{Var}(B_n) = \sum_{i=1}^n \bigl(\pi_i^{(n)}\bigr)^2 \operatorname{Var}\bigl(x_i^{(n)}\bigr).
$$

For any probability vector $\pi^{(n)}$ on $\{1, \dots, n\}$,

$$
\left(\max_{1 \le i \le n} \pi_i^{(n)}\right)^2 \le \sum_{i=1}^n \bigl(\pi_i^{(n)}\bigr)^2 \le \left(\max_{1 \le i \le n} \pi_i^{(n)}\right) \sum_{i=1}^n \pi_i^{(n)} = \max_{1 \le i \le n} \pi_i^{(n)}.
$$

Thus $\|\pi^{(n)}\|_2^2 \to 0$ if and only if $\max_i \pi_i^{(n)} \to 0$, proving Part 1 directly by Chebyshev's inequality. For Part 2, when $x_i^{(n)} \in [0, 1]$ we also have $B_n \in [0, 1]$ and $(B_n - \mu)^2 \le 1$ uniformly, so by bounded convergence $B_n \xrightarrow{\mathbb{P}} \mu$ is equivalent to $\mathbb{E}[(B_n - \mu)^2] \to 0$, which by Part 1 holds if and only if $\max_i \pi_i^{(n)} \to 0$.

## Depends on

- [DeGroot opinion dynamics](../../../Probability/not-yet-classified/part-04/de-groot/degroot-opinion.md)
- [DeGroot opinions converge to consensus](../../../Probability/not-yet-classified/part-04/de-groot/tendsto-degroot-opinion-consensus.md)

## Proof depends on

- [DeGroot opinions converge to consensus](../../../Probability/not-yet-classified/part-04/de-groot/tendsto-degroot-opinion-consensus.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Expansion

Derived here, not stated in the cited sources:

(**$L^2$ wisdom criterion for unbounded signals.**) The consensus error variance satisfies

$$
\sigma_{\min}^2 \sum_{i=1}^n \bigl(\pi_i^{(n)}\bigr)^2 \le \mathbb{E}\bigl[(B_n - \mu)^2\bigr] \le \sigma_{\max}^2 \sum_{i=1}^n \bigl(\pi_i^{(n)}\bigr)^2.
$$

Consequently, $B_n \to \mu$ in $L^2$ (hence in probability) as $n \to \infty$ if and only if the maximal eigenvector influence vanishes:

$$
\lim_{n \to \infty} \max_{1 \le i \le n} \pi_i^{(n)} = 0.
$$

## Sources

- B. Golub and M. O. Jackson, ["Naive learning in social networks and the wisdom of crowds"](https://doi.org/10.1257/mic.2.1.112), *American Economic Journal: Microeconomics* 2 (2010), no. 1, 112–149, Proposition 1, Lemma 1, and Proposition 2.
