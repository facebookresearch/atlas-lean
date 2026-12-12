# Indyk–Woodruff theorem: optimal Õ(n^{1 − 2/k}) space streaming for higher frequency moments

For every $k > 2$, the $k$-th frequency moment $F_k = \sum_{i=1}^n f_i^k$ of a data stream can be $(1 \pm \varepsilon)$-approximated in one pass using $\tilde{O}(n^{1 - 2/k})$ space, matching the $\Omega(n^{1 - 2/k})$ lower bound up to polylogarithmic factors and resolving the longstanding Alon–Matias–Szegedy space complexity problem.

**Theorem (Indyk and Woodruff, 2005).** Let $k > 2$ be a real constant and let $\varepsilon, \delta \in (0, 1/2)$. Given a stream of length $m = \mathrm{poly}(n)$ over the universe $[n]$ with item frequencies $f_1, \dots, f_n \ge 0$ (even in the turnstile model with deletions), there exists a one-pass randomized streaming algorithm that outputs a $(1 \pm \varepsilon)$-approximation to

$$
F_k = \sum_{i=1}^n f_i^k
$$

with probability at least $1 - \delta$ using space

$$
O\!\left(n^{1 - 2/k} \cdot \mathrm{poly}\!\left(\varepsilon^{-1}, \log n, \log m\right) \log(\delta^{-1})\right)
$$

bits.

## Depends on

- [Frequency moment of a stream](freq-moment.md)
- [Polynomial space for approximating $F_k$, $k \ge 6$](space-lower-bound-freq-moment.md)

## Proof depends on

- [Polynomial space for approximating $F_k$, $k \ge 6$](space-lower-bound-freq-moment.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize geometric frequency classes $C_j = \{i \in [n] : f_i \in [b^j, b^{j+1})\}$ and the Indyk–Woodruff subsampling-and-heavy-hitters reduction. Prove: (1) decomposing $F_k \approx \sum_j |C_j| b^{kj}$ reduces estimating $F_k$ to estimating the sizes $|C_j|$ of contributing frequency classes; (2) for each scale $t = 0, 1, \dots, \log n$, subsampling the universe $[n]$ at rate $2^{-t}$ with a pairwise-independent hash function and running an $\ell_2$ heavy-hitters sketch (Count-Sketch) of space $\tilde{O}(n^{1-2/k} \varepsilon^{-O(1)})$ recovers every element in any contributing class $C_j$ that survives subsampling at scale $2^{-t} \approx 1/|C_j|$; and (3) combining unbiased level estimates across scales yields a $(1 \pm \varepsilon)$-approximation to $F_k$ with high probability in $\tilde{O}(n^{1-2/k})$ space.

## Sources

- P. Indyk and D. Woodruff, "Optimal approximations of the frequency moments of data streams", *Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005)*, 202–208.
