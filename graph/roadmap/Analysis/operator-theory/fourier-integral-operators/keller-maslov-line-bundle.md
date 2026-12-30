# The Keller–Maslov line bundle of a conic Lagrangian submanifold

Let $X$ be a smooth manifold and $\Lambda \subset T^* X \setminus 0$ a conic Lagrangian submanifold. Let $(\Lambda_j)$ be a cover of $\Lambda$ by conic open subsets, and for each $j$ let $\varphi_j(x, \theta)$ be a [nondegenerate phase function](nondegenerate-phase-functions-and-parametrization.md) for which the map from the critical points $C_{\varphi_j}$ to $\Lambda_j$ is a diffeomorphism. Let $\sigma_j(\rho)$ be the signature of $\varphi''_{j, \theta \theta}$ at the critical point that corresponds to $\rho \in \Lambda_j$.

The functions

$$
g_{jk} = \exp \Bigl( \frac{i \pi}{4} (\sigma_j - \sigma_k) \Bigr) \qquad \text{on } \Lambda_j \cap \Lambda_k
$$

are locally constant, and $g_{jk} \, g_{kl} = g_{jl}$ on $\Lambda_j \cap \Lambda_k \cap \Lambda_l$. The flat complex line bundle with these transition functions is the *Keller–Maslov line bundle* $L_\Lambda$: a section over $\Lambda$ is a family of functions $s_j$ on $\Lambda_j$ with $s_j = g_{jk} s_k$ on $\Lambda_j \cap \Lambda_k$.

Two choices of the cover and of the phase functions give bundles that are canonically isomorphic as flat bundles. The transition functions have values in the eighth roots of unity, so $L_\Lambda$ carries a flat Hermitian metric, and $L_\Lambda^{\otimes 8}$ is trivial.

## Depends on

- [Conic Lagrangian submanifolds of $T^*X \setminus 0$](conic-lagrangian-submanifolds-of-cotangent-bundle.md)
- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Signature differences of phase functions that parametrize the same Lagrangian are locally constant](signature-differences-of-phase-functions-are-locally-constant.md)

## Proof depends on

- [Signature differences of phase functions that parametrize the same Lagrangian are locally constant](signature-differences-of-phase-functions-are-locally-constant.md)
- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md), for the existence of the cover

## Expansion

A good expansion compares two choices through their union, which is again a cover with phase functions.

## Sources

- L. Hörmander, "Fourier integral operators. I", *Acta Mathematica* 127 (1971), 79–183, <https://doi.org/10.1007/bf02392052>, Sections 3.2–4.2 (not read; unverified), for the line bundle.

That the bundle is well defined is derived here.
