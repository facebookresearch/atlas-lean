# Dyer–Frieze–Kannan theorem: polynomial-time randomized volume approximation of convex bodies

Although deterministic volume computation of high-dimensional convex bodies requires exponentially many oracle queries, a randomized Markov-chain algorithm approximates the volume of any well-guaranteed convex body in $\mathbb{R}^n$ to relative error $1 \pm \varepsilon$ in polynomial time.

**Theorem (Dyer, Frieze, and Kannan, 1991).** Let $K \subset \mathbb{R}^n$ be a convex body accessed via a weak membership oracle and containing and contained in concentric Euclidean balls $r B_2^n \subseteq K \subseteq R B_2^n$ ($0 < r \le R$). For every $\varepsilon, \delta \in (0, 1)$, there exists a randomized algorithm that outputs a value $\tilde{V}$ satisfying

$$
(1 - \varepsilon) \operatorname{vol}_n(K) \le \tilde{V} \le (1 + \varepsilon) \operatorname{vol}_n(K)
$$

with probability at least $1 - \delta$, using a number of membership oracle queries and arithmetic operations polynomial in $n$, $\varepsilon^{-1}$, $\log(\delta^{-1})$, and $\log(R/r)$.

## Depends on

- [Estimator](estimator.md)

## Proof depends on

- [Estimator](estimator.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize well-guaranteed convex bodies in $\mathbb{R}^n$, isotropic rounding (sandwiching $B_2(0, 1) \subseteq K' \subseteq B_2(0, n^{3/2})$ via the ellipsoid method), and the telescoping sequence of convex bodies $K_i = K \cap B_2(0, 2^{i/n} r)$ for $i = 0, 1, \dots, m = O(n \log(R/r))$ where $\operatorname{vol}(K_{i+1}) / \operatorname{vol}(K_i) \le 2$. Prove: (1) the isoperimetric inequality for convex bodies (Dyer–Frieze–Kannan / Lovász–Simonovits) implying an inverse-polynomial conductance lower bound for the grid walk (or ball walk) inside each $K_i$; (2) rapid mixing of the Markov chain via Sinclair–Jerrum conductance to generate nearly uniform samples from $K_{i+1}$; and (3) telescoping Monte Carlo ratio estimation across the $m$ phases with Chebyshev concentration to achieve $(1 \pm \varepsilon)$ multiplicative error.

## Sources

- M. Dyer, A. Frieze, and R. Kannan, "A random polynomial-time algorithm for approximating the volume of convex bodies", *Journal of the ACM* 38(1) (1991), 1–17 (conference version: *STOC 1989*, 375–381).
