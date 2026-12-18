# Kingman's house-of-cards condensation phase transition

This node covers J. F. C. Kingman's theorem (1978) on the exact equilibrium and condensation phase transition of the infinite-alleles house-of-cards mutation–selection model. Let $p_t$ be the probability distribution of fitness $w \in [0, 1]$ in generation $t$, where mutation occurs with probability $u \in (0, 1)$ and draws a fresh mutant fitness from a fixed mutant distribution $q$ on $[0, 1]$ with $\operatorname{ess\,sup}(q) = 1$, giving the nonlinear measure recursion

$$
p_{t+1}(dw) = (1 - u)\,\frac{w\, p_t(dw)}{\int_0^1 y\, p_t(dy)} + u\, q(dw).
$$

Define the critical mutation threshold $u_c$ by $u_c^{-1} = \int_0^1 \frac{q(dw)}{1 - w}$ (with $u_c = 0$ if the integral diverges). Kingman proved a sharp phase transition:

1. If $u \ge u_c$, there is a unique equilibrium distribution $p^*$, which is absolutely continuous with respect to $q$, $p^*(dw) = u\, \bar{w}^*\, q(dw)/(\bar{w}^* - (1-u)w)$, and its mean fitness $\bar{w}^* \ge 1 - u$ solves $u\, \bar{w}^* \int_0^1 \frac{q(dw)}{\bar{w}^* - (1-u)w} = 1$.
2. If $0 < u < u_c$, no purely $q$-continuous equilibrium exists with $\bar{w}^* \ge 1 - u$: instead the equilibrium has mean fitness $\bar{w}^* = 1 - u$ and condenses into an atomic point mass of weight $1 - u/u_c$ at the maximal fitness $w = 1$ plus an absolutely continuous bulk component $u\, q(dw)/(1 - w)$ of mass $u/u_c$. This regime is nonempty, $u_c > 0$, exactly when $\int_0^1 (1-w)^{-1} q(dw) < \infty$; that finiteness does not by itself put a given $u$ below $u_c$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of Kingman's measure-valued house-of-cards mutation–selection operator on $\mathcal{P}([0, 1])$ and the critical threshold $u_c = (\int_0^1 (1-w)^{-1} q(dw))^{-1}$.
2. Proof of uniqueness and exact density of the non-condensed equilibrium for $u \ge u_c$.
3. Proof of the Bose–Einstein-like condensation theorem for $u < u_c$, giving the exact atom mass $1 - u/u_c$ at $w = 1$ and convergence of iterates $p_t \Rightarrow p^*$.

## Sources

- J. F. C. Kingman, "A simple model for the balance between selection and mutation", *Journal of Applied Probability* 15 (1978), 1–12.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley, Chichester, 2000, Chapter IV.
