# Dugundji extension theorem for maps into locally convex spaces

Let $A$ be a nonempty closed subset of a metrizable space $X$, and let $f\colon A\to E$ be continuous. Suppose $E$ is a real topological vector space in which each point has a basis of convex neighbourhoods. Then $f$ has a continuous extension $g\colon X\to E$ such that

$$
g(X)\subseteq\operatorname{conv}(f(A)).
$$

Here convex combinations use ordinary real scalars. The hull is the **ordinary convex hull**: every new value is a finite convex combination of values already taken by $f$. Thus when $f(A)$ lies in a convex set, $g$ can stay in that set even if it is not closed. For example, a finite mixture of probability distributions of finite support still has finite support; a limit need not. No norm, completeness, countable neighbourhood basis or Hausdorff assumption on $E$ is needed. The [interval-valued Tietze theorem](tietze-extension.md) concerns scalar values and allows any normal source.

**Why finite mixtures suffice.** Choose a compatible metric on $X$. For each $z\notin A$, let $r_z=d(z,A)$. Since $A$ is closed and nonempty, $r_z>0$, and there is some $a_z\in A$ with $d(z,a_z)<2r_z$; a nearest point is not needed. The balls $B(z,r_z/2)$ cover $X\setminus A$. This complement is itself a metric space, hence normal and paracompact. The [subordinate partition of unity theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/PartitionOfUnity.lean#L626 "PartitionOfUnity.exists_isSubordinate") gives a locally finite family of nonnegative continuous weights $\varphi_z$ on the complement, supported in the respective balls and summing to one. Set $g=f$ on $A$ and put

$$
g(y)=\sum_z\varphi_z(y)f(a_z)\qquad (y\notin A).
$$

Off $A$ the sum is locally finite, so it is continuous and each value lies in the claimed hull. To check continuity at $a\in A$, take a convex neighbourhood $V$ of $f(a)$. By continuity of $f$, choose $\delta>0$ such that $f(b)\in V$ whenever $b\in A$ and $d(a,b)<\delta$. If $y\notin A$ and $\varphi_z(y)>0$, then $d(y,z)<r_z/2$. Distance to $A$ is $1$-Lipschitz, so $d(y,A)\ge r_z-d(y,z)>r_z/2$. It follows that $d(y,a_z)<5d(y,A)$, and hence $d(a,a_z)<6d(a,y)$. For $d(a,y)<\delta/6$, **all** active values $f(a_z)$ lie in $V$, so their average lies in $V$. For nearby $y\in A$ use $g(y)=f(y)$. This proves continuity at $a$ using convex neighbourhoods, not uniqueness of limits in $E$.

If $A=\varnothing$ and $X\ne\varnothing$, its image has empty convex hull, which cannot contain $g(X)$. If both are empty, the empty map extends itself.

## Expansion

Statement prerequisites:

- [Closed set](../topological-spaces/open-and-closed-sets/closed-set.md)
- [Continuous map between topological spaces](../topological-spaces/continuous-map.md)
- [Subspace topology](../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Convex set](../../Geometry/convex-geometry/convex-set.md)

Proof prerequisites:

- [Open ball in a pseudometric space](../metric-spaces/metric-open-ball.md)
- [Normal space](normal-space.md)
- [The distance to a nonempty set vanishes exactly on its closure](../metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [The distance to a set is 1-Lipschitz](../metric-spaces/distance-to-a-set.md)

## Sources

- J. Dugundji, [*An extension of Tietze’s theorem*](https://msp.org/pjm/1951/1-3/pjm-v1-n3-p04-s.pdf#page=6), Pacific Journal of Mathematics **1** (1951), 353–367. Theorem 4.1 (pp. 357–358) states the result for a “locally convex linear space”; Corollary 4.2 allows nonclosed convex sets. The direct proof in §4.3 (pp. 358–359) tests continuity in convex neighbourhoods. This also gives the formulation above when local convexity does not include Hausdorffness.
- F. Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=36), §1.8, remark following Th. 1.10, p. 36. The remark gives the weaker closed-convex-hull conclusion; Th. 1.10 itself is scalar-valued.
