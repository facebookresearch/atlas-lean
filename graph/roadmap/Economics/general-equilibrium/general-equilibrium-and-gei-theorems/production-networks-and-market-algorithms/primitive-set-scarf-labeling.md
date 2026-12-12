# Primitive set and Scarf labeling

A primitive set is a choice of $n$ vectors, from finitely many points of the simplex together with $n$ slack vectors, such that no listed vector lies strictly above their componentwise minimum. Integer labels make primitive sets the pivoting units of Scarf's fixed-point algorithm.

**Setting.** Fix $n\ge 2$ and the simplex $S=\{x\in\mathbb{R}^n_+:\sum_{i=1}^n x_i=1\}$. Choose constants $M_1>M_2>\dots>M_n>1$. The slack vectors $x^1,\dots,x^n$ are defined by $x^i_i=0$ and $x^i_j=M_j$ for $j\ne i$. Points $x^{n+1},\dots,x^k\in\operatorname{relint}S$ with $k>n$ are given, and for each coordinate $i$ their $i$th coordinates are pairwise distinct. A finite grid can be moved arbitrarily slightly into the relative interior and perturbed there to achieve this condition.

**Definition (Primitive set).** A set $\{x^{j_1},\dots,x^{j_n}\}$ of $n$ distinct vectors among $x^1,\dots,x^k$ is primitive if there is no $j\in\{1,\dots,k\}$ with

$$
x^j_i>\min\{x^{j_1}_i,\dots,x^{j_n}_i\}\qquad\text{for every }i=1,\dots,n.
$$

**Definition (Scarf labeling).** A labeling is a map $\ell:\{1,\dots,k\}\to\{1,\dots,n\}$ with $\ell(i)=i$ for $i\le n$. A primitive set is completely labeled if its $n$ labels are exactly $\{1,\dots,n\}$. For a continuous map $f:S\to S$, the fixed-point labeling sets, for $j>n$,

$$
\ell(j)=\min\{i\in\{1,\dots,n\}:f_i(x^j)\ge x^j_i\},
$$

which is well defined because $\sum_i f_i(x^j)=\sum_i x^j_i=1$ forces $f_i(x^j)\ge x^j_i$ for some $i$.

**Remarks.** A primitive set is one whose componentwise minimum has no listed vector in the open orthant above it. Primitive sets play the role of the simplices of a triangulation, but they are defined by the order of coordinates alone.

## Depends on

None.

## Proof depends on

None.

## Sources

- Scarf, H. (1967). The approximation of fixed points of a continuous mapping. *SIAM Journal on Applied Mathematics* 15, 1328-1343.
- Scarf, H. (with T. Hansen) (1973). *The Computation of Economic Equilibria*. Yale University Press; related record: [review of the monograph in *The Economic Journal* 84 (1974), 987](https://doi.org/10.2307/2230583).
