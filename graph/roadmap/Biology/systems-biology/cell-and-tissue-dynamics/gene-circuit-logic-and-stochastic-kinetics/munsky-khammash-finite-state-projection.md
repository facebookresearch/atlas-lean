# Munsky-Khammash theorem: the finite state projection gives a computable error bound for the chemical master equation

Truncating the chemical master equation to a finite set of states, with probability leaving the set treated as lost, gives a computable approximation whose error equals the lost probability.

Let a continuous-time Markov chain on a countable state space $\mathbb X$, for instance the chemical master equation of a reaction network, have generator $A$ with $p'(t)=Ap(t)$ and nonexplosive dynamics. For a finite set $J\subseteq\mathbb X$ let $A_J$ be the principal submatrix of $A$ on $J$ and $p_J(t)=e^{tA_J}p_J(0)$ with $p_J(0)$ the restriction of $p(0)$ to $J$.

**Theorem (Munsky and Khammash, 2006).** Under the hypotheses above, for every $t\ge0$, componentwise $0\le p_J(t)\le p(t)|_J$, and if $\mathbf 1^{\top}p_J(t)\ge1-\varepsilon$ then:

$$
\bigl\|p(t)-(p_J(t),0)\bigr\|_{1}\le\varepsilon ;\qquad J\subseteq J'\ \implies\ p_J(t)\le p_{J'}(t)|_J .
$$

Thus the finite state projection both bounds the error a posteriori and improves monotonically as $J$ grows; if $p(0)$ is supported in $J$ and $J$ is large enough, the error can be made smaller than any $\varepsilon>0$ at a fixed time.

## Depends on

- [Chemical master equation for stochastic reaction networks](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/stochastic-chemical-kinetics/chemical-master-equation.md)

## Proof depends on

- [Chemical master equation for stochastic reaction networks](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/stochastic-chemical-kinetics/chemical-master-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chemical master equation on a countable state space and nonexplosion.
2. Projection onto a finite set; the truncated generator is a Metzler matrix with nonpositive column sums.
3. Positivity and monotonicity of matrix exponentials of Metzler matrices.
4. The error bound and convergence as $J$ grows.

## Sources

- [B. Munsky and M. Khammash, *The finite state projection algorithm for the solution of the chemical master equation*, Journal of Chemical Physics 124 (2006), 044104.](https://doi.org/10.1063/1.2145882)
