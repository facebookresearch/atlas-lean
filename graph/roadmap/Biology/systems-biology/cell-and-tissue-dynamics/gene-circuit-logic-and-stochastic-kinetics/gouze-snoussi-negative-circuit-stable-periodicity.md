# Gouze-Snoussi theorem: a negative circuit in the interaction graph is necessary for a stable periodic orbit

A smooth system whose interaction graph has no negative circuit cannot have a stable nonconstant periodic orbit: a negative circuit is necessary for stable oscillations (Thomas's second rule).

Let $U\subseteq\mathbb R^n$ be open and convex and $x'=F(x)$ with $F\in C^1(U,\mathbb R^n)$ whose Jacobian has a constant sign pattern on $U$: for each $i\ne j$ the sign of $\partial F_i/\partial x_j$ is the same at all points where it is nonzero. Let $G$ be the signed interaction graph with an edge $j\to i$ of that sign, and call a circuit negative if the product of its edge signs is negative.

**Theorem (Gouze, 1998; Snoussi, 1998).** Under the hypotheses above, if $G$ has no negative circuit, then the system has no nonconstant periodic orbit that is orbitally asymptotically stable:

$$
G\ \text{has no negative circuit}\ \implies\ \nexists\ \text{nonconstant attractive periodic orbit}.
$$

The proof decomposes the interaction graph into strongly connected components. Within a strongly connected component, the absence of negative circuits allows a change of variables $x_i\mapsto\pm x_i$ making that block cooperative, and cooperative systems admit no attractive nonconstant periodic orbits; the acyclic order of the components is then handled inductively, the upstream blocks forcing the downstream ones, as in the source. A global sign change is not available in general: an acyclic graph with two positive edges along a path of length two and a negative direct edge has no circuits but cannot be made cooperative as a whole.

## Depends on

None.

## Proof depends on

- [Balanced species graphs and orthant monotonicity](../../../../Biology/systems-biology/reaction-network-structure/monotone-systems-and-sign-consistency/balanced-species-graphs-and-orthant-monotonicity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Interaction graphs from Jacobian sign patterns; signs of circuits.
2. No negative circuit implies orthant monotonicity after reversing some coordinates.
3. Monotone systems have no attractive nonconstant periodic orbits.
4. Statement of the necessary condition for stable periodicity, with examples.

## Sources

- [J.-L. Gouze, *Positive and negative circuits in dynamical systems*, Journal of Biological Systems 6(1) (1998), 11-15.](https://doi.org/10.1142/s0218339098000054)
- [E. H. Snoussi, *Necessary conditions for multistationarity and stable periodicity*, Journal of Biological Systems 6(1) (1998), 3-9.](https://doi.org/10.1142/s0218339098000042)
