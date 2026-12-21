# Restricting differentiability to a subset

Let $K$ be a nontrivially normed field and let $E,F$ be $K$-modules with abelian additive groups and topologies. For $S\subseteq T\subseteq E$, if $f:E\to F$ is Fréchet differentiable over $K$ on $T$, then it is Fréchet differentiable over $K$ on $S$.

Differentiability on a set $A$ means that at every $x\in A$ some continuous $K$-linear map $L:E\to F$ satisfies

$$
f(y)-f(x)-L(y-x)=o(y-x)\qquad(y\to x\text{ within }A).
$$

Here little-$o$ is in the topological vector space sense. For each neighborhood $U$ of zero in $F$ there is a neighborhood $V$ of zero in $E$ such that, for each real $\varepsilon>0$, the $U$-gauge of the remainder is eventually at most $\varepsilon$ times the $V$-gauge of $y-x$. The gauge of $v$ for a set $B$ is $\inf\{\lVert c\rVert:c\in K,\ v\in cB\}$, with empty infimum $+\infty$. Neither set needs to be open and the derivative need not be unique.
