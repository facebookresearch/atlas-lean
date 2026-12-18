# Dress-Havel Triangle-Inequality Bound Smoothing Theorem

For interatomic distance bounds, the sharpest bounds implied by the triangle inequality alone are shortest-path quantities: the smoothed upper bound is the shortest-path distance over upper bounds, and the smoothed lower bound is the best lower bound reduced by two such paths.

Let $n\ge 2$ and let $l,u:[n]\times[n]\to[0,\infty)$ be symmetric with $l_{ii}=u_{ii}=0$ and $l_{ij}\le u_{ij}$ for all $i,j$. A pseudometric on $[n]$ is a symmetric $d:[n]\times[n]\to[0,\infty)$ with $d_{ii}=0$ and $d_{ij}\le d_{ik}+d_{kj}$ for all $i,j,k$. Let $\mathcal{M}(l,u)$ be the set of pseudometrics $d$ with $l_{ij}\le d_{ij}\le u_{ij}$ for all $i,j$. Define the shortest-path upper bound and the smoothed lower bound by

$$
U_{ij}=\min\Bigl\{\sum_{t=1}^{s}u_{k_{t-1}k_t}: s\ge 1,\ k_0=i,\ k_s=j\Bigr\},\qquad L_{ij}=\max_{k,m\in[n]}\bigl(l_{km}-U_{ik}-U_{mj}\bigr).
$$

**Theorem.** (1) $\mathcal{M}(l,u)\neq\emptyset$ if and only if $l_{ij}\le U_{ij}$ for all $i,j$. (2) If $\mathcal{M}(l,u)\neq\emptyset$, then for every pair $i,j$

$$
\{d_{ij}: d\in\mathcal{M}(l,u)\}=[L_{ij},U_{ij}] .
$$

Thus $U$ and $L$ are the tightest upper and lower bounds on $d_{ij}$ implied by the triangle inequality and the given bounds; they satisfy $l_{ij}\le L_{ij}\le U_{ij}\le u_{ij}$, and $L_{ij}\ge\max_k(l_{ik}-U_{kj})$, the single-triangle lower bound.

## Context

Bound smoothing is the first step of distance geometry structure generation from NMR restraints: it propagates sparse distance bounds to all atom pairs before embedding. The theorem shows that shortest-path computations give the best bounds obtainable from triangle inequalities.

## Depends on

None.

## Proof depends on

None.

## Expansion

For part 1, any $d\in\mathcal{M}(l,u)$ satisfies $d\le U$ by repeated triangle inequalities, so $l\le U$ is necessary; conversely $U$ is itself a pseudometric with $l\le U\le u$. For part 2, any $d\in\mathcal{M}(l,u)$ obeys $d_{km}\le d_{ki}+d_{ij}+d_{jm}$, whence $d_{ij}\ge l_{km}-U_{ik}-U_{mj}$, giving $d_{ij}\ge L_{ij}$, while $d_{ij}\le U_{ij}$. For attainment, fix $t\in[L_{ij},U_{ij}]$ and let $d^{(t)}$ be the shortest-path pseudometric for the weights $u$ with the weight of the pair $\{i,j\}$ replaced by $t$; then $d^{(t)}_{ij}=t$, $d^{(t)}\le u$, and $d^{(t)}_{km}=\min(U_{km},U_{ki}+t+U_{jm},U_{kj}+t+U_{im})\ge l_{km}$ exactly because $t\ge L_{ij}$. Dress and Havel also express $L$ as a shortest-path computation in a doubled graph with weights $u$ inside copies and $-l$ across. Needed sub-lemmas: existence and metric properties of shortest-path distances on a finite complete graph with nonnegative weights, and the modified-weight construction.

## Sources

- [A. W. M. Dress, T. F. Havel, Shortest-path problems and molecular conformation, Discrete Applied Mathematics 19 (1988) 129-144](https://doi.org/10.1016/0166-218X%2888%2990009-1)
