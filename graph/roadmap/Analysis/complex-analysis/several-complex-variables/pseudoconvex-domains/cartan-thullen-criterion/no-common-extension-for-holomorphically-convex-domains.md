# A holomorphically convex proper domain is a domain of holomorphy

Let $n$ be a nonnegative integer and $U\subsetneq\mathbb C^n$ a nonempty connected open set.
Suppose the relative holomorphic hull of each relatively compact subset of $U$ is relatively
compact in $U$. Relative compactness means that the closure in $\mathbb C^n$ is compact
and lies in $U$.

Then $U$ is a domain of holomorphy. More explicitly, for any nonempty open sets
$V,W\subseteq\mathbb C^n$ with $V\subseteq U\cap W$, $W$ connected and $W\setminus U$
nonempty, there is a holomorphic $f:U\to\mathbb C$ for which no holomorphic
$F:W\to\mathbb C$ agrees with $f$ on $V$. The function $f$ may depend on $V$ and $W$.
For $n=0$ the ambient space is a singleton and there is no such proper domain.

## Depends on

- [Holomorphic convexity for relatively compact sets](holomorphic-convexity-for-relatively-compact-sets.md)
- [Holomorphic hull relative to a domain](relative-holomorphic-hull.md)
- [Domain of holomorphy in complex coordinate space](../complete-reinhardt-domains/domain-of-holomorphy.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected sets](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- The [compact-hull condition](../is-pseudoconvex-domain.md) requires compact hulls of compact sets.
  For compact $K\subseteq U$ the hull is an [intersection of closed sets in $U$](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-intersection-of-an-indexed-family.md)
  by [continuity of holomorphic functions](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/continuity.md).
  Its compact closure lies in $U$, so it equals that closure.
- [Local path connectedness](../../../../../Topology/general-topology/connectedness/locally-path-connected-spaces/a-basis-of-path-connected-neighbourhoods.md)
  makes the path components of the open set $W$ open. Since $W$ is connected,
  it is [path connected](../../../../../Topology/general-topology/connectedness/path-connected-space.md).
  Choose a path $\gamma:[0,1]\to W$ from $x\in V$ to $y\in W\setminus U$.
- [Attainment of a minimum on a nonempty compact set](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
  gives a first exit time $\tau=\min\{t\in[0,1]:\gamma(t)\notin U\}$.
  The time set is closed, contains $1$ and omits $0$. Thus $\tau>0$ and
  $a=\gamma(\tau)$ belongs to $W$. By [continuity](../../../../../Topology/topological-spaces/continuous-map.md)
  it is a limit of points in $U$, so it lies on the [boundary of $U$](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md).
- [Local connectedness](../../../../../Topology/general-topology/connectedness/locally-connected-spaces/a-basis-of-connected-open-neighbourhoods.md)
  makes the component $C$ of $U\cap W$ containing $x$ open. The connected image
  $\gamma([0,\tau))$ lies in $C$. The [identity theorem](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md)
  therefore forces any proposed extension to agree on $C$, since $V\cap C$ is open and contains $x$.
- [An exhaustion by compact sets fixed by the relative holomorphic hull](../an-exhaustion-by-compact-sets-fixed-by-the-relative-holomorphic-hull.md)
  at $a$ supplies stages $K_k$ cofinal among the compact subsets of $U$.
  Use this [compact exhaustion](../../../../../Topology/compactness/ends-of-locally-compact-spaces.md)
  but select the points along the path.
  Choose $k_1$ with $x\in K_{k_1}$ and put $z_1=x$. For $j\ge2$ choose
  $\tau-1/j<t_j<\tau$ with $t_j\ge0$ and $z_j=\gamma(t_j)\notin K_{k_{j-1}}$.
  Such times exist because the preceding compact stage is closed and misses $a$.
  Choose $k_j>k_{j-1}$ with $z_j\in K_{k_j}$. These stages still exhaust $U$,
  each is fixed by its hull, and the chosen points approach $a$ inside $C$.
- [A separating series along a hull-fixed compact exhaustion](../../locally-uniform-limits-of-holomorphic-functions/a-separating-series-along-a-hull-fixed-compact-exhaustion.md)
  applied to $K_{k_j}$ and $z_j$ gives a holomorphic $f$ on $U$ with $|f(z_j)|\to\infty$.
  Agreement on $C$ would give $f(z_j)=F(z_j)\to F(a)$, since $a\in W$.

## Sources

- [Theorem 2.6.3(iii) ⇒ (i), pp. 100–101, and Definition 2.1.1, p. 47](README.md#sources).
