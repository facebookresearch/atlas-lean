# Oracle calls per pass of bandit coordinate descent

For (OP) on a history $H_t$ with $t\ge1$, coordinate descent admits an implementation with one AMO query before the loop and one per pass, including the pass that returns the weights.

The initial query pairs each $x_i$ with $\widehat r_i$ to obtain $\pi_t$. In a pass, use the weights $Q$ after any rescaling. Pair each $x_i$ with the vector

$$
u_i(a)=\frac1t\left(\frac{100\mu}{Q^\mu(a\mid x_i)}+\widehat r_i(a)\right)
\quad(a\in A).
$$

A policy returned by this query maximizes $D_\pi(Q)$ over $\Pi$.

## Depends on

- [Policy classes and the arg max oracle for i.i.d. contextual bandits](policy-class-and-arg-max-oracle.md)
- [The policy optimisation problem in ILOVETOCONBANDITS](smoothed-policy-optimization.md)
- [Coordinate descent for the bandit policy constraints](bandit-coordinate-descent.md)

## Proof depends on

None.

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, [*Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits*](https://proceedings.mlr.press/v32/agarwalb14.pdf), ICML 2014, PMLR 32(2), pp. 1638-1646, §3.2, Lemma 1 and (5).
