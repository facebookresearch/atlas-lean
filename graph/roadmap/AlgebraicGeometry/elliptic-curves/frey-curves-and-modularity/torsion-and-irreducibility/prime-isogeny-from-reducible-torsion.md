# A rational prime-degree isogeny from reducible torsion

Let $E$ be an elliptic curve over $\mathbb Q$ and $p$ a prime. Suppose the representation of
$\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ on the geometric $p$-torsion $E[p]$ is reducible
over $\mathbb F_p$. Here irreducibility means that the space is nonzero and has no nonzero proper
Galois-stable subspace. Then there is an elliptic curve $E'/\mathbb Q$ and a cyclic isogeny
$E\to E'$ of degree $p$ defined over $\mathbb Q$.

## Depends on

- [Geometric torsion points](../../torsion-and-galois-representations/galois-action-on-torsion-points/torsion-pts.md)
- [The mod-$p$ Galois representation](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Submodules and subspaces](../../../../Algebra/modules/submodule.md)
- [Isogenies over a field](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Cyclic isogenies](../../isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/cyclic-isogeny.md)

## Proof depends on

- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [Proper nonzero subspaces in dimension two](../../../nonarchimedean-geometry/bruhat-tits-trees-and-p-adic-uniformization/lattice-neighbour/ne-bot-and-ne-top-iff-finrank-eq-one.md)
- [The linear action agrees with the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Cyclicity of a group of prime order](../../../../GroupTheory/group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md)
- [Isogenies with prescribed kernel and descent for a stable kernel](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)

## Sources

- F. Najman and G. C. Țurcaș, *Irreducibility of mod $p$ Galois representations of elliptic curves with multiplicative reduction over number fields*, Int. J. Number Theory 17 (2021), [arXiv:2004.07611v3](https://arxiv.org/abs/2004.07611v3), §1, first paragraph, p. 1 (the reducibility criterion, here over $\mathbb Q$).
- H. B. Daniels, Á. Lozano-Robledo, F. Najman and A. V. Sutherland, *Torsion subgroups of rational elliptic curves over the compositum of all cubic fields*, Math. Comp. 87 (2018), [arXiv:1509.00528v5](https://arxiv.org/abs/1509.00528v5), §2, p. 5 (cyclic kernels and the Galois action).
- ATLAS, [irreducibility in terms of stable submodules](https://github.com/facebookresearch/atlas-lean/blob/b08d95e3d4e70247cfde5c0757650ae99371b8dc/library/MathlibExt/AlgebraicGeometry/EllipticCurve/PointGaloisAction.lean#L137-L165).
