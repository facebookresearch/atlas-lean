# Yau's conjecture, generic density, and Song's theorem on infinitely many minimal hypersurfaces

In every closed smooth manifold of dimension $3 \le n + 1 \le 7$, minimal hypersurfaces are dense and admit equidistributed sequences for generic Riemannian metrics, and by Song's theorem every smooth Riemannian metric without exception admits infinitely many distinct smooth closed embedded minimal hypersurfaces.

Let $M^{n+1}$ be a closed smooth manifold without boundary of dimension $3 \le n + 1 \le 7$.

1. (**Generic density and equidistribution.**) There exists a dense $G_\delta$ subset $\mathcal{G}$ of the space of smooth Riemannian metrics on $M^{n+1}$ (in the $C^\infty$ topology) such that for every $g \in \mathcal{G}$:
   - (**Irie–Marques–Neves 2018.**) The union of all smooth, closed, connected, embedded minimal hypersurfaces in $(M^{n+1}, g)$ is dense in $M^{n+1}$.
   - (**Marques–Neves–Song 2019.**) There exists a sequence $\{\Sigma_k\}_{k \ge 1}$ of smooth, closed, connected, embedded minimal hypersurfaces in $(M^{n+1}, g)$ that is equidistributed in $M^{n+1}$, meaning that for every $f \in C^\infty(M)$,

$$\lim_{k \to \infty} \frac{1}{\sum_{j=1}^k \operatorname{Area}_g(\Sigma_j)} \sum_{j=1}^k \int_{\Sigma_j} f\,dA_g = \frac{1}{\operatorname{Vol}(M, g)} \int_M f\,dV_g.$$

2. (**Resolution of Yau's conjecture: Song's theorem (2023).**) For *every* smooth Riemannian metric $g$ on $M^{n+1}$ ($3 \le n + 1 \le 7$, with no genericity or curvature assumption), $(M^{n+1}, g)$ contains infinitely many distinct smooth, closed, connected, embedded minimal hypersurfaces.

## Depends on

- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)
- [Liokumovich–Marques–Neves Weyl law for the volume spectrum](liokumovich-marques-neves-weyl-law.md)

## Proof depends on

- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)
- [Liokumovich–Marques–Neves Weyl law for the volume spectrum](liokumovich-marques-neves-weyl-law.md)

## Expansion

A complete expansion should decompose the proofs into:

1. White's bumpy metrics theorem and conformal perturbation in a disjoint open ball $U \subset M$ showing that if no minimal hypersurface met $U$, increasing $\operatorname{Vol}(M, g)$ on $U$ would leave every $\omega_p$ locally unchanged, contradicting the Weyl law (Irie–Marques–Neves 2018).
2. Differentiability of $\omega_p(M, g)$ along finite-dimensional families of conformal deformations and convex duality extracting equidistributed sequences of min-max minimal hypersurfaces (Marques–Neves–Song 2019).
3. Song's cylindrical-end construction (2023): assuming toward a contradiction that $(M^{n+1}, g)$ has only finitely many closed embedded minimal hypersurfaces, cutting along a maximal collection of locally area-minimizing minimal hypersurfaces and attaching cylindrical ends $\Sigma \times [0, \infty)$ to form a complete noncompact manifold $(\mathcal{C}(U), \hat g)$, proving linear volume-spectrum growth $\omega_{p+1} - \omega_p \to \operatorname{Area}(\Sigma)$ on compact exhaustions, and applying min-max theory to produce new minimal hypersurfaces escaping the cylindrical ends.

## Sources

- K. Irie, F. C. Marques, and A. Neves, [*Density of minimal hypersurfaces for generic metrics*](https://doi.org/10.4007/annals.2018.187.3.8), Ann. of Math. (2) 187 (2018), 963–972, Theorem 1.1.
- F. C. Marques, A. Neves, and A. Song, [*Equidistribution of minimal hypersurfaces for generic metrics*](https://doi.org/10.1007/s00222-018-00850-5), Invent. Math. 216 (2019), 421–443, Theorem 1.
- A. Song, [*Existence of infinitely many minimal hypersurfaces in closed manifolds*](https://doi.org/10.4007/annals.2023.197.3.1), Ann. of Math. (2) 197 (2023), 859–895, Theorem 1.
