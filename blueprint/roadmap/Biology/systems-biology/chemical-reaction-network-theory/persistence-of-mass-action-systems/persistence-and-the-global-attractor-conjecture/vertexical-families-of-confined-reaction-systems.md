# Vertexical families of confined reaction systems

This page concerns the tempered mass-action differential inclusions of confined reaction systems, moved to open hypercubes. It asks which structural classes of reaction networks give families of these inclusions that behave well when species are projected away near the faces of the hypercube.

**Setting.** A reaction network on a finite species set $S$ consists of a finite set of *complexes*, which are vectors in $\mathbb R^S$, and a set of reactions $y \to y'$ between complexes. Its reaction graph has the complexes as vertices and the reactions as directed edges. The *stoichiometric subspace* $H$ is the span of the reaction vectors $y'-y$. For $x_0 \in \mathbb R^S_{>0}$, the invariant polyhedron (stoichiometric compatibility class) of $x_0$ is $(x_0+H)\cap\mathbb R^S_{\ge0}$. A *tempering* assigns to each reaction $r$ a compact positive interval $\kappa(r)$ of rate constants.

A *confined* reaction system is a reaction network with a tempering and one invariant polyhedron $\mathcal P$. Its mass-action inclusion is the mass-action dynamics restricted to $\mathcal P$, with each rate constant ranging over its interval, which gives a differential inclusion rather than a single ODE. At a point $x$ of $\mathcal P$ with positive coordinates, the allowed velocities are the vectors $\sum_{r} k_r\, x^{y_r}(y'_r-y_r)$ with $k_r \in \kappa(r)$, where $r$ is the reaction $y_r \to y'_r$ and $x^{y}=\prod_{s\in S}x_s^{y_s}$. At other points of the open orthant there are no allowed velocities. Push the inclusion forward to the open hypercube $(0,1)^S$ by an order-preserving diffeomorphism. Projecting away a species (forgetting its coordinate) maps a reaction network to a smaller one.

A family of differential inclusions on hypercubes assigns to each finite species set $S$ a set of differential inclusions on $(0,1)^S$, its members on $(0,1)^S$. For $U \subseteq S$, the projection to the $U$ coordinates forgets the coordinates outside $U$. The family is *vertexical* if the following holds. For each member $X$ on $(0,1)^S$, each proper nonempty $U \subseteq S$ and each face $F$ of $[0,1]^S$ along which exactly the coordinates outside $U$ vary, there is $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0,\varepsilon_0)$ some member $Y$ on $(0,1)^U$ has a property. The property is that for every trajectory of $X$ staying in the $\varepsilon$-block of $F$, its projection to the $U$ coordinates is a trajectory of $Y$ after an order-preserving continuous change of time. Here the $\varepsilon$-block of $F$ is the set of points within $\varepsilon$, in the $U$ coordinates, of the shrunken face $(1-2\varepsilon)F$, which is the set of points of $F$ at distance at least $\varepsilon$ from the boundary of $F$.

A network is *reversible* if the reverse $y' \to y$ of every reaction $y \to y'$ is a reaction. It is *strongly connected* if its reaction graph is strongly connected. It is *weakly reversible* if each connected component of its reaction graph is strongly connected. *Endotactic* and *strongly endotactic* networks, whose extreme reactions do not point outward, are as defined on [Permanence of strongly endotactic networks](global-attractor-conjecture/permanence-of-strongly-endotactic-networks.md).

**Theorem.** Each of the following families is vertexical. The first kind is, for each one of the properties, the mass-action inclusions of confined networks that are *integer* (all complexes in $\mathbb Z^S$), *chemical* (all complexes in $\mathbb Z^S_{\ge0}$), reversible, strongly connected, weakly reversible, endotactic or strongly endotactic. The second kind is the mass-action inclusions of confined networks in any class defined by a *monotone combination* of these properties, i.e. a propositional formula built from them with *and* and *or* only (no negation). Each inclusion is pushed forward to its open hypercube $(0,1)^S$ as above.

## Depends on

- [Weakly reversible reaction network](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Permanence of strongly endotactic networks](global-attractor-conjecture/permanence-of-strongly-endotactic-networks.md)

## Proof depends on

None.

## Expansion

Near a boundary face of the hypercube where some coordinates are small, the dynamics of the remaining coordinates is approximated by the projected network, which belongs to the same family and lives in a lower-dimensional hypercube.

## Sources

- Manoj Gopalkrishnan, Ezra Miller and Anne Shiu, "A Projection Argument for Differential Inclusions, with Applications to Persistence of Mass-Action Kinetics", Symmetry, Integrability and Geometry: Methods and Applications 9 (2013), 025, <https://doi.org/10.3842/sigma.2013.025>; numbering as in arXiv:1208.0874: Corollary 5.24.
