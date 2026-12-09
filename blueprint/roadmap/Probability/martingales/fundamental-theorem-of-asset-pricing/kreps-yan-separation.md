# Kreps–Yan separation in $L^\infty$

On a probability space $(\Omega,\mathcal F,P)$, let $C$ be a convex cone in the real space $L^\infty(P)$. Here $L^\infty_+$ denotes the cone of almost surely nonnegative elements of $L^\infty(P)$. Suppose that $-L^\infty_+\subseteq C$, that $C\cap L^\infty_+=\{0\}$, and that $C$ is closed in $\sigma(L^\infty,L^1)$, the topology of testing against every $Y\in L^1(P)$ by $X\mapsto E_P[XY]$. Then there is a density $Z\in L^1(P)$ with $Z>0$ almost surely and $E_P[Z]=1$ such that $E_P[ZX]\le 0$ for every $X\in C$. Thus $dQ=Z\,dP$ defines an equivalent probability measure that separates $C$ from nonzero nonnegative payoffs.

## Proof sketch

For each event $A$ of positive probability, strictly separate $\mathbf 1_A$ from $C$ in the weak-star topology. The separating functional is integration against some $Y\in L^1(P)$. Since $C$ is a cone containing zero, orient the separator so that $E_P[YX]\le 0$ for all $X\in C$ and $E_P[Y\mathbf 1_A]>0$. Testing against negative indicators shows that $Y\ge 0$ almost surely, so it can be normalized to have expectation one.

Among all such normalized nonnegative separators, choose $Y_n$ for which $P(Y_n>0)$ approaches its supremum. The mixture $Z=\sum_{n\ge 1}2^{-n}Y_n$ converges in $L^1$ and is again a normalized separator. Its positive set contains every $\{Y_n>0\}$ up to null sets, so it attains the supremum. If $\{Z=0\}$ had positive probability, the first step would give a separator positive on part of that event. Averaging it with $Z$ would increase the probability of the positive set, a contradiction.

## Depends on

- [The dual of $L^1$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Strict separation of a point from a closed convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), Chapter 1, Theorem 4.10 and its proof, specialized to $p=\infty$ and $q=1$.
