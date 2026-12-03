# Leontief inverse of a smaller input matrix

Let $\alpha$ and $\beta$ be $n \times n$ matrices with $0 \le \beta_{ij} \le \alpha_{ij}$ for all $i, j$. Let $\theta < 1$ and $\epsilon \ge 0$ be such that, for every row $i$,

$$\sum_{j} \alpha_{ij} \le \theta \qquad \text{and} \qquad \sum_{j} (\alpha_{ij} - \beta_{ij}) \le \epsilon.$$

**Theorem.** The matrices $I - \alpha$ and $I - \beta$ are invertible. Their inverses $A = (I - \alpha)^{-1}$ and $B = (I - \beta)^{-1}$ satisfy, for every row $i$,

$$0 \le \sum_j A_{ij} - \sum_j B_{ij} \le \frac{\epsilon}{(1 - \theta)^2}.$$

**Proof.** The row sums of $\beta$ are at most those of $\alpha$, hence at most $\theta < 1$. So $I - \alpha$ and $I - \beta$ are [invertible](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md), and [their inverses are the sums of the Neumann series](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md) $A = \sum_{\ell \ge 0} \alpha^\ell$ and $B = \sum_{\ell \ge 0} \beta^\ell$, entrywise.

Write $r_i(M) = \sum_j M_{ij}$ for the $i$-th row sum of a matrix $M$. For nonnegative matrices $M$ and $N$,

$$r_i(MN) = \sum_k M_{ik}\, r_k(N) \le r_i(M) \max_k r_k(N).$$

By induction, $r_i(\alpha^m) \le \theta^m$ and $r_i(\beta^m) \le \theta^m$ for every $m \ge 0$.

For $\ell \ge 1$, the identity

$$\alpha^\ell - \beta^\ell = \sum_{m=0}^{\ell-1} \alpha^m (\alpha - \beta)\, \beta^{\ell - 1 - m}$$

holds because the sum telescopes. Every term is a product of nonnegative matrices. By the row-sum bound, the $m$-th term has $i$-th row sum at most $\theta^m \epsilon\, \theta^{\ell-1-m} = \epsilon\, \theta^{\ell-1}$. Hence

$$0 \le r_i(\alpha^\ell) - r_i(\beta^\ell) \le \ell\, \theta^{\ell - 1} \epsilon.$$

The terms with $\ell = 0$ are both $I$. Summing over $\ell \ge 1$, which is allowed because all the series have nonnegative terms and converge, gives

$$0 \le r_i(A) - r_i(B) \le \epsilon \sum_{\ell \ge 1} \ell\, \theta^{\ell-1} = \frac{\epsilon}{(1-\theta)^2}. \qquad \blacksquare$$

The source states this lemma with the hypotheses $\sum_j \beta_{ij} \ge \sum_j \alpha_{ij} - \epsilon$ and row sums of $\alpha$ and $\beta$ at most $\theta$, without the entrywise comparison $\beta \le \alpha$. In its application, $\beta = \alpha(S)$ is $\alpha$ with the entries of unused suppliers set to zero, so $\beta \le \alpha$ entrywise.

## Depends on

None.

## Proof depends on

- [Invertibility of 1 − A when row sums are below one](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Appendix A, Lemma A2 and its proof, within the proof of Theorem 6, pp. 74–75.
