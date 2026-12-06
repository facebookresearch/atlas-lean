# A contractible space has trivial reduced singular homology

Let $X$ be a contractible topological space, that is, a space homotopy equivalent to a one-point space (in particular $X$ is nonempty). Then its reduced singular homology groups with integer coefficients vanish: $\tilde H_n(X) = 0$ for every integer $n$.

## Proof sketch

For $n > 0$ the reduced group $\tilde H_n(X)$ equals $H_n(X)$. A homotopy equivalence induces isomorphisms on singular homology, so $H_n(X) \cong H_n(\mathrm{pt})$, and this is $0$ by the singular homology of a point. For $n = 0$, a contractible space is path-connected. For a path-connected space the augmentation induces an isomorphism $H_0(X) \to \mathbb{Z}$, so its kernel $\tilde H_0(X)$ is $0$. In degree $-1$ the augmented chain complex is $\mathbb{Z}$, and the augmentation $C_0(X) \to \mathbb{Z}$ is surjective because $X$ is nonempty, so $\tilde H_{-1}(X) = 0$. Below degree $-1$ the augmented chain complex is zero.

## Depends on

- [Contractible space](../../homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Reduced singular homology](singular-chains-and-homology/reduced-singular-homology.md)

## Proof depends on

- [A contractible space is path connected](../../homotopy-theory/based-spaces-and-maps/homotopy-products-and-retracts/contractible-space-path-connected.md)
- [Zeroth singular homology and path components](../cohomology-and-products/h0-path-components.md)
- [Singular homology of a point](../cohomology-and-products/homology-of-point.md)
- [Homotopy equivalences induce homology isomorphisms](../cohomology-and-products/homotopy-equivalence-homology-isomorphism.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1, remark after Corollary 2.11.
