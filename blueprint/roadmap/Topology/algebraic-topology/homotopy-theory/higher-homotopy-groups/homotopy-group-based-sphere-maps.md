# For $n \ge 1$, $\pi_n(X, x_0)$ is in natural bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$; in particular $[f] = 0$ iff $f$ is homotopic through based maps to the constant map

Let $n \ge 1$, let $I = [0,1]$, and let $S^n \subseteq \mathbb{R}^{n+1}$ be the unit sphere with basepoint $s_0$. Fix a continuous surjection $q\colon I^n \to S^n$ with $q(\partial I^n) = \{s_0\}$ that induces a homeomorphism $I^n/\partial I^n \to S^n$. Let $X$ be a topological space and $x_0 \in X$.

A *based map* $f\colon (S^n, s_0) \to (X, x_0)$ is a continuous $f\colon S^n \to X$ with $f(s_0) = x_0$. A *based homotopy* between based maps is a homotopy $S^n \times I \to X$ each of whose stages is a based map. Then $f \mapsto f \circ q$ induces a well-defined bijection $\Phi_X$ from the set of based homotopy classes of based maps $(S^n, s_0) \to (X, x_0)$ onto the homotopy group $\pi_n(X, x_0)$.

This bijection is natural: for every continuous $g\colon X \to Y$ with $g(x_0) = y_0$ we have $\Phi_Y([g \circ f]) = g_*(\Phi_X([f]))$, where $g_*$ is the induced map on homotopy groups.

In particular, a based map $f$ has $[f \circ q]$ equal to the identity element of $\pi_n(X, x_0)$ if and only if $f$ is based homotopic to the constant map at $x_0$.

## Proof sketch

If $f$ is a based map, then $f \circ q$ sends $\partial I^n$ to $x_0$. Composing a based homotopy with $q \times \mathrm{id}_I$ gives a homotopy through such maps, so $\Phi_X$ is well defined. The domain $I^n \times I$ is compact by the Heine–Borel theorem. Hence $q$ and $q \times \mathrm{id}_I$ are continuous surjections from compact spaces onto Hausdorff spaces, and so are quotient maps. A map $(I^n, \partial I^n) \to (X, x_0)$, or a homotopy through such maps, is constant on the fibres of $q$, respectively of $q \times \mathrm{id}_I$. By the universal property of quotient maps it factors uniquely through $S^n$, respectively $S^n \times I$. This gives the inverse of $\Phi_X$. Naturality is $(g \circ f) \circ q = g \circ (f \circ q)$. The last claim holds because the group structure on $\pi_n(X, x_0)$ has the class of the constant map as its identity element.

## Expansion

A good expansion of this node links each result it uses: Unit $n$-sphere $S^n = \{x \in \mathbb{R}^{n+1} : \|x\| = 1\}$ with the subspace topology; Closed map lemma: a continuous map from a compact space to a Hausdorff space is a closed map, so a continuous surjection from a compact space onto a Hausdorff space is a quotient map.

## Depends on

- [Homotopy of continuous maps](../homotopy.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*\[\alpha\] = \[f \circ \alpha\]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](homotopy-group-induced-homomorphism.md)
- [Coinduced topology and the quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../metric-spaces/heine-borel.md)
- [A function on the target of a quotient map is continuous iff its composite with the quotient map is continuous](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
