# Coordinate descent for the bandit policy constraints

For a round $t\ge1$ and a history $H_t$, take $\mu$, $b_\pi$ and the smoothed weights from (OP).
Start at $Q=Q_{\mathrm{init}}$ with nonnegative entries of total mass at most one.
For a current weight vector write

$$
\begin{aligned}
V_\pi(Q)&=\frac1t\sum_{i=1}^t\frac1{Q^\mu(\pi(x_i)\mid x_i)},\\
S_\pi(Q)&=\frac1t\sum_{i=1}^t\frac1{Q^\mu(\pi(x_i)\mid x_i)^2},\\
D_\pi(Q)&=V_\pi(Q)-(2K+b_\pi).
\end{aligned}
$$

Each pass first forms $B=\sum_{\pi\in\Pi}Q(\pi)(2K+b_\pi)$. If $B>2K$, replace $Q$ by $(2K/B)Q$.
Test the resulting $Q$: if every $D_\pi(Q)\le 0$, return $Q$ and stop.
Otherwise select any $\pi$ with $D_\pi(Q)>0$, increase just $Q(\pi)$ by

$$
\frac{V_\pi(Q)+D_\pi(Q)}{2(1-K\mu)S_\pi(Q)},
$$

and begin the next pass.

## Depends on

- [Policy classes and the arg max oracle for i.i.d. contextual bandits](policy-class-and-arg-max-oracle.md)
- [The policy optimisation problem in ILOVETOCONBANDITS](smoothed-policy-optimization.md)

## Proof depends on

None.

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, [*Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits*](https://proceedings.mlr.press/v32/agarwalb14.pdf), ICML 2014, PMLR 32(2), pp. 1638-1646, §3.1, Algorithm 2 and (4).
