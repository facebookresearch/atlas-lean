# Swap regret is at most $N$ times internal regret

Let $K$ be a nonempty finite set of $N$ actions and $T$ a nonnegative integer. In each round $t < T$, let $p_t(i)$ and $\ell_t(i)$ be arbitrary real weights and losses for $i \in K$.

For a map $\delta : K \to K$, its gain is the reduction in total weighted loss when each action $i$ is replaced by $\delta(i)$. Swap regret $R_{\mathrm{swap}}^T$ is the maximum gain over all such maps. Internal regret $R_{\mathrm{in}}^T$ is the maximum over maps that change at most one action, including the identity. Then

$$
R_{\mathrm{swap}}^T \le N \cdot R_{\mathrm{in}}^T.
$$

## Remarks

For the uniform-play example, see [Swap regret can be $N - 1$ times internal regret](../../../../GameTheory/not-yet-classified/part-02/regret-swap-internal/internal-regret-eq-one-swap-regret-eq-of.md).

## Sources

- A. Blum and Y. Mansour, [From External to Internal Regret](https://www.jmlr.org/papers/volume8/blum07a/blum07a.pdf), *Journal of Machine Learning Research* 8 (2007), §2, pp. 1310–1311, for the comparison with probability distributions and losses in $[0,1]$, including the identity among the single switches.
- A. Blum and Y. Mansour, [Learning, Regret Minimization, and Equilibria](https://www.cs.cmu.edu/~avrim/Papers/regret-chapter.pdf), *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 4 (authors' copy), §4.2, pp. 7–8, and Exercise 4.1, p. 28, for the comparison problem. The bound for arbitrary real weights and losses is derived here.
