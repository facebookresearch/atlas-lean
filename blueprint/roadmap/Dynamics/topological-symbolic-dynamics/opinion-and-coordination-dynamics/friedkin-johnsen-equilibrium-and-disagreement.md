# Equilibrium and persistent disagreement in Friedkin–Johnsen dynamics

In the Friedkin–Johnsen model $x(t + 1) = \Lambda W x(t) + (I - \Lambda) u$, if the spectral radius satisfies $\rho(\Lambda W) < 1$ (in particular, if every agent has a directed path in $W$ to some stubborn agent with $\lambda_j < 1$), then $x(t)$ converges exponentially from every initial state $x(0)$ to the unique equilibrium $x^* = (I - \Lambda W)^{-1}(I - \Lambda) u$.

## Statement

Let $W \in \mathbb{R}^{n \times n}$ ($n \ge 1$) be row-stochastic, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_n)$ with $\lambda_i \in [0, 1]$, and let $u \in \mathbb{R}^n$.

1. (**Path criterion for strict contractivity.**) Suppose every vertex $i \in \{1, \dots, n\}$ has a directed walk (of length $\ge 0$) in the support digraph of $W$ ($\{(a, b) : w_{ab} > 0\}$) to at least one stubborn vertex $j$ with $\lambda_j < 1$. Then the spectral radius satisfies $\rho(\Lambda W) < 1$.
2. (**Unique global equilibrium and convex-hull preservation.**) Whenever $\rho(\Lambda W) < 1$, the matrix $I - \Lambda W$ is invertible with nonnegative inverse $(I - \Lambda W)^{-1} = \sum_{k=0}^\infty (\Lambda W)^k$, the response matrix $V = (I - \Lambda W)^{-1}(I - \Lambda)$ is row-stochastic, and for every initial vector $x(0) \in \mathbb{R}^n$,

    $$
    \lim_{t \to \infty} x(t) = x^* = (I - \Lambda W)^{-1}(I - \Lambda) u = V u,
    $$

    In particular, every equilibrium coordinate lies in the innate range $\min_j u_j \le x_i^* \le \max_j u_j$.

3. (**Persistent disagreement.**) Unlike DeGroot consensus, $x^*$ need not be constant: if two stubborn agents $a, b$ have $\lambda_a = \lambda_b = 0$ and $u_a \ne u_b$, then $x_a^* = u_a \ne u_b = x_b^*$.

## Proof idea

Because $\Lambda W \ge 0$ and $(\Lambda W)\mathbf{1} = \lambda \le \mathbf{1}$, every row sum of $(\Lambda W)^n$ is strictly less than $1$ under the directed-path hypothesis: from any vertex $i$, a shortest walk of length $L < n$ to a stubborn vertex $j$ with $\lambda_j < 1$ contributes positive probability mass scaled by $\lambda_j < 1$, making $\|(\Lambda W)^n\|_\infty < 1$ and hence $\rho(\Lambda W) \le \|(\Lambda W)^n\|_\infty^{1/n} < 1$. Unrolling the affine recursion gives

$$
x(t) = (\Lambda W)^t x(0) + \sum_{k=0}^{t-1} (\Lambda W)^k (I - \Lambda) u \to (I - \Lambda W)^{-1}(I - \Lambda) u.
$$

Because $W\mathbf{1} = \mathbf{1}$, $(I - \Lambda)\mathbf{1} = (I - \Lambda W)\mathbf{1}$, so $V\mathbf{1} = \mathbf{1}$; together with $V = \sum_{k=0}^\infty (\Lambda W)^k (I - \Lambda) \ge 0$, $V$ is row-stochastic. Finally, $x^* = c\mathbf{1}$ iff $(I - \Lambda W)(c\mathbf{1}) = (I - \Lambda) u$, which simplifies to $(1 - \lambda_i)(u_i - c) = 0$ for every $i$.

## Depends on

- [Friedkin–Johnsen stubborn-agent opinion model](friedkin-johnsen-opinion-model.md)

## Proof depends on

- [Friedkin–Johnsen stubborn-agent opinion model](friedkin-johnsen-opinion-model.md)

## Expansion

Derived here, not stated in the cited sources:

- The convergence in item 2 has rate $O((\rho(\Lambda W) + \varepsilon)^t)$ for every $\varepsilon > 0$.
- $x^*$ is constant if and only if $(I - \Lambda) u$ is proportional to $(I - \Lambda)\mathbf{1}$, that is, all stubborn agents with $\lambda_j < 1$ share a common anchor value (Hegselmann and Krause 2002, Result 3, say this in words under the hypotheses of their appendix theorem).

## Sources

- N. E. Friedkin and E. C. Johnsen, ["Social influence and opinions"](https://doi.org/10.1080/0022250X.1990.9990069), *Journal of Mathematical Sociology* 15 (1990), no. 3–4, 193–206.
- A. V. Proskurnikov and R. Tempo, ["A tutorial on modeling and analysis of dynamic social networks. Part I"](https://doi.org/10.1016/j.arcontrol.2017.03.002), *Annual Reviews in Control* 43 (2017), 65–79, Section 6.1 (Theorem 21 and Corollary 22).
