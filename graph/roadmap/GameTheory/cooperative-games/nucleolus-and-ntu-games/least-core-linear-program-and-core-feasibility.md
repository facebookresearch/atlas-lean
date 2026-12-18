# Least-core linear program and core feasibility

Let $v$ be a normalized real worth game on a finite set $N$ with $|N|\ge2$, and let $\varepsilon_0(v)$ be its minimum worst excess over efficient vectors. Consider the linear program with unrestricted real variables $x_i$ and $t$:

$$
\min t \quad\text{subject to}\quad \sum_{i\in N}x_i=v(N),\qquad \sum_{i\in S}x_i+t\ge v(S)\quad(\varnothing\ne S\subsetneq N).
$$

Its optimal value is $\varepsilon_0(v)$, and its optimal payoff vectors are exactly the least core. For any real $t$, the strong $t$-core is nonempty if and only if $t\ge\varepsilon_0(v)$. In particular the ordinary core is nonempty if and only if $\varepsilon_0(v)\le0$.

## Proof sketch

For fixed efficient $x$, the feasible slacks are precisely the real numbers at least $\mu_v(x)$, the largest proper-coalition excess at $x$. Minimize this lower endpoint over $x$ and use attainment. At slack zero the proper-coalition constraints are the usual worth inequalities; the full coalition is handled by efficiency and the empty coalition by normalization.

**Boundary checks.** If three players each have one vote and two votes win, summing the three pair constraints gives $t\ge1/3$, attained by equal shares. In the two-player game worth one only to the grand coalition, equal halves instead attain $t=-1/2$. Restricting $t$ to nonnegative numbers would change that optimum.

## Depends on

- [Strong ε-core](strong-epsilon-core.md)
- [Least core](least-core.md)
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md)

## Proof depends on

- [Attainment of the minimum worst excess](the-least-core-value-is-attained.md)

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack.
