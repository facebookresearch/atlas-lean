# Weissinger's fixed-point theorem

Let $X$ be a Banach space, let $C \subseteq X$ be a nonempty closed subset, and let $K : C \to C$ be a map whose iterates $K^n$ satisfy

$$\|K^n(x) - K^n(y)\| \le \theta_n \|x - y\| \qquad \text{for all } x, y \in C \text{ and all } n \ge 1,$$

where $(\theta_n)_{n \ge 1}$ are nonnegative real numbers with $\sum_{n=1}^{\infty} \theta_n < \infty$. Then $K$ has exactly one fixed point $\bar x \in C$, and for every $x \in C$ and every $n \ge 1$

$$\|K^n(x) - \bar x\| \le \Big( \sum_{j=n}^{\infty} \theta_j \Big) \|K(x) - x\|.$$

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Related topics

- [Banach contraction principle](../../../fixed-point-theory/banach-contraction-principle/README.md)
- [Fixed points of maps whose iterates have null Lipschitz constants](../../../fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012; author's preliminary version, made available with the publisher's permission, <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, Section 2.3, Theorem 2.4 (Weissinger), p. 39 of that copy.
