# The vertex stratum of a cone chart inherits local singular shape

Let $V=Z\times C(Y)$ be a paracompact cone chart with the uniform-apex topology, where $Y$ is arbitrary. Its vertex section $Z\times\{*\}$ is paracompact. If $V$ has singular shape then $Z$ has singular shape. If $V$ is locally of singular shape then $Z$ is locally of singular shape.

## Depends on

- [Conical stratification](../conical-stratification.md)
- [Locally of singular shape](locally-of-singular-shape.md)

## Proof

The vertex section is closed, since positive-radius points form an open subspace. Multiplying the cone radius by an interval parameter contracts $C(Y)$ to the apex, and fixes the apex throughout. The uniform-apex topology makes this contraction continuous there; at a positive-radius point and parameter zero, the radial coordinate is locally bounded, so the product radius tends to zero. This gives a homotopy equivalence $Z\simeq V$.

For ordinary sheaves, inverse image along $T\times[0,1]\to T$ is fully faithful for every $T$ by the interval case of the product theorem for sheaves. Inverse image preserves constant sheaves, so the projection induces an equivalence on global sections of every constant sheaf. Both endpoint sections therefore give the same inverse on this test in the homotopy category of spaces. It follows that a topological homotopy equivalence induces equivalences on the global-sections tests for shape. The realization of its singular map is also a homotopy equivalence, by the ordinary singular homotopy construction. Naturality of the realization counit now gives homotopy invariance of singular shape. For the local assertion apply the same argument to each open $W\subseteq Z$ and $W\times C(Y)$, which is open in $V$.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Remarks A.4.7, A.4.11 and A.5.18.
- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*The homotopy-invariance of constructible sheaves*](https://doi.org/10.4310/hha.2023.v25.n2.a6), 2023, Lemma 4.3(2), Remark 4.5 and Corollary 4.13, for the fully faithful interval projection on **ordinary** sheaves. The shape argument only uses the fully faithful projection, not a classification of locally constant sheaves.
