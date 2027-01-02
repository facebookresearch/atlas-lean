# Strongly continuous contraction semigroups, generators and cores

Let $L$ be a real Banach space. A strongly continuous contraction semigroup on $L$ is a family $(T(t))_{t\ge0}$ of bounded linear operators on $L$ such that $T(0)=I$, $T(s+t)=T(s)T(t)$ for all $s,t\ge0$, $\lVert T(t)\rVert\le1$ for every $t\ge0$, and $t\mapsto T(t)f$ is continuous from $[0,\infty)$ to $L$ for every $f\in L$. Its generator is the linear operator $A$ defined by

$$Af=\lim_{t\to0^+}\frac{T(t)f-f}{t}$$

on the domain $\mathcal D(A)$ of those $f\in L$ for which the limit exists in norm. For a closed linear operator $A$, a core is a subspace $D\subseteq\mathcal D(A)$ such that the closure of the restriction $A|_D$, the operator whose graph is the closure in $L\times L$ of $\{(f,Af):f\in D\}$, is $A$. A Feller semigroup on $C(E)$, for a compact metric space $E$, is a strongly continuous contraction semigroup on $C(E)$ of positive operators with $T(t)1=1$.

## Depends on

- [Normed vector space](../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../Topology/uniform-spaces/complete-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The operator norm as the infimum of uniform bounds](bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)
- [Continuous map between topological spaces](../../Topology/topological-spaces/continuous-map.md)
- [Generator of an operator family at a vector](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at.md)
- [Domain of the generator](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/generator-domain.md)
- [Closedness of a partial linear map](spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Closure of a partial linear map](spectral-theory/partial-hilbert-operators/closure-of-a-partial-linear-map.md)
- [Core of a partial linear map](spectral-theory/partial-hilbert-operators/core-of-a-partial-linear-map.md)
- [Separation by a finite real distance](../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Compact space](../../Topology/topological-spaces/compact-space.md)
- [Supremum norm of a continuous map on a compact space](../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md)

## Proof depends on

None.

## Expansion

- The definition of a strongly continuous contraction semigroup on a real Banach space and its generator as a linear operator on $\mathcal D(A)$.
- The Feller specialization to positive operators on $C(E)$ that preserve the constant function $1$.
- The exponential example: if $A:L\to L$ is bounded and linear and $\lVert e^{tA}\rVert\le 1$ for all $t\ge 0$, then $T(t)=e^{tA}$ is a strongly continuous contraction semigroup with generator $A$ on all of $L$.

## Related topics

- [The generator of an exponential semigroup](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at-exp.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 1, Sections 1 and 3.
- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Springer, 1983, Chapter 1.
