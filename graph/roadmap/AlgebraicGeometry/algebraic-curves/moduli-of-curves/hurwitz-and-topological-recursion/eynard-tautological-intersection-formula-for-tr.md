# Eynard's intersection-number formula for topological recursion

Eynard's intersection theorem proves that for any regular spectral curve $(\Sigma, x, y, B)$ with simple ramification points $\mathcal{R}$, every topological recursion correlator $\omega_{g,n}$ expands explicitly as a finite sum of tautological intersection numbers of $\psi$-, $\kappa$-, and boundary classes on $\overline{\mathcal{M}}_{g,n}$.

Near each ramification point $a \in \mathcal{R}$, choose a local Airy coordinate $\zeta_a$ with $x(z) = x(a) + \frac{1}{2}\zeta_a^2$ and Laplace-transform the local expansion of $dy$ and $B(z_1, z_2)$ to extract formal power series $t_a(u) = \sum_{k \ge 1} t_{a,k} u^k$ and edge-propagator series $\check{B}_{a,b}(u, v) = \sum_{k, l \ge 0} \check{B}_{a,b;k,l} u^k v^l$. Define the basis of auxiliary $1$-forms $\xi_{a,d}(z) := \operatorname{Res}_{z'=a} B(z, z') \frac{(2d-1)!!}{\zeta_a(z')^{2d+1}} d\zeta_a(z')$ ($d \ge 0$).

**Theorem (Eynard 2014).** For every regular spectral curve $(\Sigma, x, y, B)$ and all $2g - 2 + n > 0$,

$$\omega_{g,n}(z_1, \dots, z_n) = \sum_{a_1, \dots, a_n \in \mathcal{R}} \sum_{d_1, \dots, d_n \ge 0} \left( \int_{\overline{\mathcal{M}}_{g,n}} \Lambda_{g,n}^{(\Sigma,x,y,B)}(a_1, \dots, a_n) \prod_{i=1}^n \psi_i^{d_i} \right) \prod_{i=1}^n \xi_{a_i, d_i}(z_i),$$

where $\Lambda_{g,n}^{(\Sigma,x,y,B)} \in R^*(\overline{\mathcal{M}}_{g,n})$ is an explicit tautological class constructed as a sum over stable graphs $\Gamma \in G_{g,n}$ decorated by vertex $\kappa$-exponentials $\exp(\sum t_{a,k} \kappa_k)$ and edge propagators $\check{B}_{a,b}(\psi', \psi'')$.

## Depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)
- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](../tautological-ring/decorated-strata-additive-generators.md)
- [Normalized Laplace times at a branch point](normalized-laplace-times-at-a-branch-point.md)
- [Bergman edge series at two branch points](bergman-edge-series-at-two-branch-points.md)

## Proof depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)
- [Airy spectral curve topological recursion and Witten–Kontsevich correlators](airy-spectral-curve-and-witten-kontsevich-correlators.md)
- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](../tautological-ring/decorated-strata-additive-generators.md)
- [Finite branch-point expansion of topological recursion correlators](finite-branch-point-expansion-of-topological-recursion-correlators.md)

## Expansion


The [normalized Laplace times](normalized-laplace-times-at-a-branch-point.md) and the [Bergman edge series](bergman-edge-series-at-two-branch-points.md) specify the local vertex and edge data in Eynard's normalization. The [finite branch-point expansion](finite-branch-point-expansion-of-topological-recursion-correlators.md) gives the external residue forms and bounds the indices of the coefficients to be identified. The remaining steps are to relate the normalized leg and kernel factors to the recursion residues, organize those residues into ramification-labeled stable graphs, and identify the vertex and gluing contributions with tautological intersections. Eynard's Theorem 3.1 (p. 549) treats the one-branch-point case, not the several-branch-point graph argument.

## Sources

- B. Eynard, *Invariants of spectral curves and intersection theory of moduli spaces of complex curves*, Commun. Number Theory Phys. 8 (2014), Theorem 3.1, pp. 541–588, [https://doi.org/10.4310/CNTP.2014.v8.n3.a4](https://doi.org/10.4310/CNTP.2014.v8.n3.a4).
- B. Eynard, *Counting Surfaces*, Birkhäuser, 2016, Chapter 5, §5.4, pp. 231–246, [https://doi.org/10.1007/978-3-7643-8797-6](https://doi.org/10.1007/978-3-7643-8797-6).
