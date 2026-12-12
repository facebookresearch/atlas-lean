# Efficient adaptive-regret algorithms

Hazan and Seshadhri gave efficient online algorithms whose regret on every contiguous interval of rounds is small, logarithmic squared for exp-concave losses and order square root of T log T for general convex losses.

**Theorem (Hazan–Seshadhri, 2009).** Let $\mathcal{K} \subset \mathbb{R}^n$ be compact and convex, and let an adversary choose convex losses $f_1, \ldots, f_T : \mathcal{K} \to \mathbb{R}$. The adaptive regret of an online algorithm playing $x_1, \ldots, x_T$ is

$$
\mathrm{AR}_T = \max_{1 \le r \le s \le T}\left(\sum_{t=r}^s f_t(x_t) - \min_{x \in \mathcal{K}}\sum_{t=r}^s f_t(x)\right).
$$

There is an algorithm (FLH, follow the leading history) that uses as subroutine any online algorithm with regret $R(T)$ on every horizon and has, for every $T \ge 1$, adaptive regret $\mathrm{AR}_T \le R(T) + O(\log^2 T)$ when the losses are $\alpha$-exp-concave and bounded (the constant depending on $\alpha$ and the bound). Instantiated with the Online Newton Step for exp-concave losses, $\mathrm{AR}_T = O(\log^2 T)$ (with constants depending on $n$, $\alpha$ and the gradient and diameter bounds); a variant gives $\mathrm{AR}_T = O(\sqrt{T\log T})$ for general convex losses with bounded gradients on bounded $\mathcal{K}$. The running time per round exceeds that of the subroutine by a factor $O(\log T)$.

## Expansion

FLH starts a new copy of the subroutine at every round $r$, which on rounds $t \ge r$ plays as if the game had started at $r$, and combines the copies with an exponential-weights mixture in which newly started copies receive weight $1/t$; exp-concavity makes the mixture's loss at most the weighted log-loss of the copies, so the regret against the copy started at $r$ over $[r, s]$ is $O(\log s)$-type. Since the copy started at $r$ has regret $R(s - r + 1)$ on $[r, s]$, the adaptive regret is $R(T) + O(\log T)$ in the inefficient version. To make it efficient, copies are pruned so that only $O(\log T)$ are alive at any time, retaining for every interval a copy started within a constant factor of its length; this costs an extra logarithmic factor, giving $O(\log^2 T)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Adaptive regret over contiguous intervals.
- Exp-concave losses and exponential-weights mixing of experts that start at different times.
- Pruning schemes keeping $O(\log T)$ active experts.

## Depends on

- [Zinkevich's regret bound for projected online gradient descent](../../online-convex-optimization-algorithms/zinkevich-ogd-regret-bound.md)

## Proof depends on

- [Zinkevich's regret bound for projected online gradient descent](../../online-convex-optimization-algorithms/zinkevich-ogd-regret-bound.md)
- [Online Newton Step for exp-concave losses](../../online-newton-step-for-exp-concave-losses.md)

## Sources

- E. Hazan and C. Seshadhri, "Efficient learning algorithms for changing environments", Proceedings of the 26th International Conference on Machine Learning (ICML 2009), 393–400, [doi:10.1145/1553374.1553425](https://doi.org/10.1145/1553374.1553425) (main adaptive-regret theorems).
