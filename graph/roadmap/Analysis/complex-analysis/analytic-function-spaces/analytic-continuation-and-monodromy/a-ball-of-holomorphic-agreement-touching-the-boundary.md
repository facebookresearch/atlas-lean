# A ball of holomorphic agreement touching the boundary

Let $U\subset\mathbb C^n$ be a domain and let $W\subset\mathbb C^n$ be connected and open, with $W\not\subset U$. Suppose $V$ is a nonempty open subset of $U\cap W$. Fix a connected component $C$ of $U\cap W$ meeting $V$. There is a Euclidean open ball $B\subset C$ and a point

$$z_0\in\partial B\cap\partial U\cap W$$

such that every pair of holomorphic functions $F:U\to\mathbb C$ and $G:W\to\mathbb C$ agreeing on $V$ also agree on $B$. The ball need not lie inside the original patch $V$. It can be chosen before either function is specified. No regularity of $\partial U$ is required.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is nonempty, connected and open; a component is a maximal connected subset.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): use the ordinary Euclidean norm on the underlying real space of complex coordinates.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the contact point is on the boundary of both the ball and the original domain and is interior to the comparison set.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the two functions are complex differentiable on their respective open domains.

## Proof depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): every component of $U\cap W$ is open: a small ball about any of its points is connected and stays in the component. The nonempty set $C$ is proper in $W$, so it is not also closed in $W$. Choose $q\in W\cap\overline C\setminus C$. If $q\in U$, a ball about $q$ in $U\cap W$ would meet $C$ and belong to $C$, a contradiction. Thus $q\notin U$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): take $R>0$ with $B(q,R)\subset W$, then $a\in C$ with $0<|a-q|<R/3$. Put $s=|a-q|$. The set $A=\overline B(a,s)\setminus U$ is nonempty (it contains $q$), closed and bounded, hence compact. Also $\overline B(a,s)\subset B(q,R)\subset W$.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): choose $z_0\in A$ nearest to $a$, and put $r=|a-z_0|$. Then $0<r\le s$. The open ball $B(a,r)$ misses the complement of $U$, by minimality, and lies in $W$. Being connected and containing $a$, it lies in $C$. Its radial segment from $a$ approaches $z_0$ inside $U$, while $z_0\notin U$. This gives the claimed boundary contact.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): $F$ and $G$ restrict to holomorphic functions on the connected open set $C$. Because $C\cap V$ is nonempty and open, agreement there gives agreement throughout $C$, in particular on the chosen ball.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=149), v4.5 (December 9, 2026), §4.5, proof of Theorem 4.5.6, pp. 149–150: move the agreement patch within a component of the overlap to a ball that touches the boundary inside $W$. The existence of the ball is posed as an exercise in [Exercise 4.5.8, p. 150](https://www.jirka.org/scv/scv.pdf#page=150); Figure 4.8 illustrates its use. For the common-extension test, see Definition 2.1.1, p. 47.
