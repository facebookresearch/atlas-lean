# Asymptotic Borel summation of symbols

Given a sequence of Hörmander symbols $a_j \in S^{m_j}_{\rho,\delta}(U \times \mathbb{R}^n)$ ($0 \le \delta \le \rho \le 1$, $\rho > 0$) with orders $m_0 > m_1 > m_2 > \cdots \to -\infty$, there exists a symbol $a \in S^{m_0}_{\rho,\delta}(U \times \mathbb{R}^n)$, unique modulo $S^{-\infty}(U \times \mathbb{R}^n)$, whose asymptotic expansion is $\sum_{j=0}^\infty a_j$.

**Theorem.** Under the hypotheses above, there exists $a \in S^{m_0}_{\rho,\delta}(U \times \mathbb{R}^n)$ such that for every integer $N \ge 1$,

$$
a - \sum_{j=0}^{N-1} a_j \in S^{m_N}_{\rho,\delta}(U \times \mathbb{R}^n).
$$

We write $a \sim \sum_{j=0}^\infty a_j$. If $b \in S^{m_0}_{\rho,\delta}(U \times \mathbb{R}^n)$ also satisfies $b \sim \sum_{j=0}^\infty a_j$, then $a - b \in S^{-\infty}(U \times \mathbb{R}^n)$. The symbol $a$ is constructed explicitly as a locally finite sum

$$
a(x, \xi) = \sum_{j=0}^\infty \chi(\varepsilon_j \xi) a_j(x, \xi)
$$

for a fixed cutoff $\chi \in C^\infty(\mathbb{R}^n)$ vanishing for $|\xi| \le 1/2$ and equal to $1$ for $|\xi| \ge 1$, with rapidly decreasing positive thresholds $\varepsilon_j \to 0^+$ chosen inductively to make each tail sum converge in the Fréchet seminorms of $S^{m_N}_{\rho,\delta}$.

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)

## Proof depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)
- [Borel's lemma](../../real-functions/differential-calculus/smooth-functions-and-higher-derivatives/borel-jet-real.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Proposition 18.1.3, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Proposition 1.8, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
