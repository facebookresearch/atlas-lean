# Weak and strong separability

Separability says that a function of many variables depends on a group of them only through a group aggregator. Weak separability allows a general outer function; strong separability makes it additive across groups. These notions govern aggregation and budgeting.

**Setting.** Let $N=\{1,\dots,n\}$ be partitioned into groups $N_1,\dots,N_G$ with $G\ge 2$, write $x=(x^{(1)},\dots,x^{(G)})$ with $x^{(g)}\in X_g\subseteq\mathbb{R}^{|N_g|}$, and let $f:X_1\times\dots\times X_G\to\mathbb{R}$.

**Definition (weak separability).** $f$ is weakly separable in the partition if there exist functions $g_s:X_s\to\mathbb{R}$ and $F$, strictly increasing in each argument, with

$$
f(x)=F\big(g_1(x^{(1)}),\dots,g_G(x^{(G)})\big).
$$

A single group $I\subseteq N$ is separable from its complement $J$ if $f(x)=F(g(x_I),x_J)$ with $F$ strictly increasing in its first argument.

**Definition (strong separability).** $f$ is strongly (additively) separable in the partition if, for some strictly increasing $\Phi$,

$$
f(x)=\Phi\Big(\sum_{s=1}^G g_s(x^{(s)})\Big).
$$

**Conventions.** For differentiable $f$ with $\partial f/\partial x_j\neq 0$, separability of $I$ from $J$ implies that each ratio $(\partial f/\partial x_i)/(\partial f/\partial x_j)$ with $i,j\in I$ does not depend on $x_J$. Strong separability implies weak separability.

## Depends on

None.

## Proof depends on

None.

## Sources

- Leontief (1936), Composite commodities and the problem of index numbers, Econometrica 4(1), 39-59: [doi:10.2307/1907120](https://doi.org/10.2307/1907120)
- Lewbel (1996), Aggregation without separability: a generalized composite commodity theorem, American Economic Review 86(3), 524-543; related record (a 1998 working paper testing that theorem on meat demand): [doi:10.22004/ag.econ.20895](https://doi.org/10.22004/ag.econ.20895)
