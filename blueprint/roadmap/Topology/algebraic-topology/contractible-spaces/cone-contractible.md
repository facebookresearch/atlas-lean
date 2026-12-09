# The cone $CX = (X \times [0,1])/(X \times \{0\})$ on a nonempty topological space $X$ is contractible

Let $X$ be a nonempty topological space, and let $CX = (X \times [0,1])/(X \times \{0\})$ be the cone on $X$, with the quotient topology. Then $CX$ is contractible.

## Proof sketch

Define $G\colon X \times [0,1] \times [0,1] \to X \times [0,1]$ by $G(x, s, t) = (x, (1-t)s)$. Its composite with the quotient map is constant on each set $X \times \{0\} \times \{t\}$. Since $[0,1]$ is locally compact Hausdorff, the product of the quotient map with $\mathrm{id}_{[0,1]}$ is a quotient map. Hence $G$ descends to a continuous homotopy $CX \times [0,1] \to CX$ from $\mathrm{id}_{CX}$ to the constant map at the cone point $v$, the image of $X \times \{0\}$. So the constant map $CX \to \{v\}$ and the inclusion $\{v\} \hookrightarrow CX$ are inverse homotopy equivalences, which is the definition of a contractible space.

## Depends on

- [Contractible space](contractible-space.md)
- [Product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Coinduced topology and the quotient topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Topological space](../../topological-spaces/topological-space.md)
- [Cone on a topological space](../homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space-and-give-0.md)

## Proof depends on

- [Homotopy of continuous maps](../homotopy.md)
- [Prod Map left](../../not-yet-classified/quotient-product/prod-map-left.md)
- [A function on the target of a quotient map is continuous iff its composite with the quotient map is continuous](../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
