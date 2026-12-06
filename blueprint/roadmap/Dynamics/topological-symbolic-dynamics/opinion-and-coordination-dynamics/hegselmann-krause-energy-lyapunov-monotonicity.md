# Quadratic energy dissipation in Hegselmann–Krause dynamics

For the $n$-agent synchronous Hegselmann–Krause model in $\mathbb{R}^d$ with confidence radius $\varepsilon > 0$, the truncated pairwise squared-distance energy $E(x) = \sum_{i,j=1}^n \min(\|x_i - x_j\|_2^2, \varepsilon^2)$ strictly decreases at every non-stationary step, obeying $E(x(t)) - E(x(t + 1)) \ge 4 \sum_{i=1}^n \|x_i(t + 1) - x_i(t)\|_2^2$.

## Statement

Let $n \ge 1$, $d \ge 1$, and $\varepsilon > 0$. Define the **capped quadratic energy** $E : (\mathbb{R}^d)^n \to [0, n(n - 1)\varepsilon^2]$ by

$$
E(x) = \sum_{i=1}^n \sum_{j=1}^n \min\bigl(\|x_i - x_j\|_2^2,\, \varepsilon^2\bigr).
$$

Then along every synchronous Hegselmann–Krause step $x \mapsto x'$,

$$
E(x) - E(x') \ge 4 \sum_{i=1}^n \|x_i' - x_i\|_2^2 \ge 0.
$$

In particular, $E(x(t))$ is nonincreasing.

## Proof idea

Write $A_{ij} = \mathbf{1}_{j \in N_i}$ (symmetric in $i, j$). Since $\min(\|x_i' - x_j'\|_2^2, \varepsilon^2) \le \|x_i' - x_j'\|_2^2$ for pairs with $A_{ij} = 1$ and $\le \varepsilon^2 = \min(\|x_i - x_j\|_2^2, \varepsilon^2)$ for pairs with $A_{ij} = 0$, we obtain

$$
E(x) - E(x') \ge \sum_{i,j=1}^n A_{ij} \bigl(\|x_i - x_j\|_2^2 - \|x_i' - x_j'\|_2^2\bigr).
$$

Put $d_i = x_i' - x_i$. Because $x_i' = \frac{1}{|N_i|}\sum_{j \in N_i} x_j$, we have $\sum_{j=1}^n A_{ij}(x_j - x_i') = 0$ for every $i$, and by symmetry $A_{ij} = A_{ji}$ the identity

$$
\sum_{i,j=1}^n A_{ij} \bigl(\|x_i - x_j\|_2^2 - \|x_i' - x_j'\|_2^2\bigr) = \sum_{i,j=1}^n A_{ij} \|d_i + d_j\|_2^2
$$

holds identically. Dropping all off-diagonal nonnegative terms and retaining the diagonal entries $A_{ii} = 1$ yields $\sum_{i=1}^n \|2 d_i\|_2^2 = 4 \sum_{i=1}^n \|x_i' - x_i\|_2^2$.

## Depends on

- [Hegselmann–Krause bounded-confidence opinion model](hegselmann-krause-bounded-confidence-model.md)

## Proof depends on

- [Hegselmann–Krause bounded-confidence opinion model](hegselmann-krause-bounded-confidence-model.md)

## Expansion

Derived here, not stated in the cited sources:

Summing the one-step inequality over $t$ gives

$$
\sum_{t=0}^\infty \sum_{i=1}^n \|x_i(t + 1) - x_i(t)\|_2^2 \le \frac{1}{4} E(x(0)) < \infty,
$$

so $\lim_{t \to \infty} \|x_i(t + 1) - x_i(t)\|_2 = 0$ for every agent $i$.

## Sources

- A. Bhattacharyya, M. Braverman, B. Chazelle, and H. L. Nguyen, ["On the convergence of the Hegselmann–Krause system"](https://doi.org/10.1145/2422436.2422446), *Proceedings of the 4th Conference on Innovations in Theoretical Computer Science (ITCS 2013)*, ACM, 2013, pp. 61–66, Section 4, Theorem 4.3.
- M. Roozbehani, A. Megretski, and E. Frazzoli, "Lyapunov analysis of quadratically symmetric neighborhood consensus algorithms", *Proceedings of the 47th IEEE Conference on Decision and Control (CDC 2008)*, IEEE, 2008, pp. 2252–2257, Theorem 2.
