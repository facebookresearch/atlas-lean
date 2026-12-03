# Completely metrizable subspaces are countable intersections of open sets

Let $Z$ be a metrizable space and let $X \subseteq Z$ be a subset whose subspace topology is induced by a complete metric. Then $X$ is a countable intersection of open subsets of $Z$.

Mathlib has the converse, that a countable intersection of open subsets of a completely metrizable space is completely metrizable (`IsGδ.isCompletelyMetrizableSpace`), and of a Polish space is Polish (`IsGδ.polishSpace`; see [countable intersections of open subsets of Polish spaces](g-delta-subsets-of-polish-spaces-are-polish.md)); this direction was not found in the pinned Mathlib scope reviewed.

## Depends on

- [Metric open ball](../../metric-spaces/metric-open-ball.md)

## Proof depends on

- [Distance to a set vanishes exactly on the closure](../../metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)

## Proof

Let $d$ be a metric on $Z$ inducing its topology and $d_1$ a complete metric on $X$ inducing the subspace topology. Write $d(z, \bar X) = \inf_{x \in \bar X} d(z, x)$.

1. For $n \ge 1$ let $U_n$ be the set of $z \in Z$ with $d(z, \bar X) < 1/n$ for which some open neighbourhood $V$ of $z$ in $Z$ satisfies $d_1(x, y) < 1/n$ for all $x, y \in V \cap X$.
2. *$U_n$ is open.* If $z \in U_n$ with neighbourhood $V$, every $y \in V$ with $d(y, \bar X) < 1/n$ lies in $U_n$ with the same $V$, so $V \cap \{y : d(y, \bar X) < 1/n\} \subseteq U_n$; this set is open, since $y \mapsto d(y, \bar X)$ is continuous.
3. *$X \subseteq \bigcap_n U_n$.* For $z \in X$, $d(z, \bar X) = 0$. The set $\{y \in X : d_1(y, z) < 1/(3n)\}$ is open in $X$, hence of the form $V \cap X$ with $V$ open in $Z$ and $z \in V$, and any two of its points have $d_1$-distance at most $2/(3n) < 1/n$.
4. *$\bigcap_n U_n \subseteq X$.* Let $z \in \bigcap_n U_n$. Then $d(z, \bar X) = 0$, so $z \in \bar X$, and there are $x_k \in X$ with $x_k \to z$ in $Z$. Let $V_n$ be the neighbourhood of $z$ given by $z \in U_n$. For each $n$ there is $k_n$ with $x_k \in V_n$ for $k \ge k_n$, so $d_1(x_i, x_j) < 1/n$ for $i, j \ge k_n$: the sequence is $d_1$-Cauchy and converges in $(X, d_1)$ to some $x \in X$. Since $d_1$ induces the subspace topology, $x_k \to x$ in $Z$, and limits in the metrizable space $Z$ are unique, so $z = x \in X$.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.2, Proposition 7.3 (Alexandroff's theorem), first part, and its proof (book p. 107), stated there for a homeomorphism $\varphi : X \to Z$ onto its image.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, the converse: `IsGδ.isCompletelyMetrizableSpace` and `IsGδ.polishSpace`, in `Mathlib.Topology.MetricSpace.Polish`.
