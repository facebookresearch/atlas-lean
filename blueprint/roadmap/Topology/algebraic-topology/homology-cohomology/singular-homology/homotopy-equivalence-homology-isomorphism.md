# A homotopy equivalence between topological spaces induces isomorphisms on all singular homology groups

Let $f\colon X \to Y$ be a homotopy equivalence of topological spaces. Then for every integer $n$ the induced homomorphism $f_*\colon H_n(X) \to H_n(Y)$ on singular homology with integer coefficients is an isomorphism.

## Proof sketch

Choose a homotopy inverse $g\colon Y \to X$, so that $g \circ f \simeq \mathrm{id}_X$ and $f \circ g \simeq \mathrm{id}_Y$. Homotopic maps induce equal homomorphisms on singular homology, and induced homomorphisms are functorial, so $g_* f_* = (g f)_* = (\mathrm{id}_X)_* = \mathrm{id}$ and likewise $f_* g_* = \mathrm{id}$. Hence $f_*$ is an isomorphism with inverse $g_*$.

## Expansion

A good expansion of this node links each result it uses: Homotopy equivalence: a continuous map $\varphi\colon X \to Y$ between topological spaces with a continuous map $\psi\colon Y \to X$ (a homotopy inverse) such that $\psi \circ \varphi \simeq \mathrm{id}_X$ and $\varphi \circ \psi \simeq \mathrm{id}_Y$.

## Depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Proof depends on

- [Homotopic maps induce the same maps on singular homology](homology-homotopy-invariance.md)
- [Singular homology functor](../singular-homology-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
