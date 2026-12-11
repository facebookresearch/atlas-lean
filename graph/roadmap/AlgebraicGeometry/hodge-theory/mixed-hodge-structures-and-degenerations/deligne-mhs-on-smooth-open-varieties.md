# Deligne's mixed Hodge structure on smooth quasi-projective varieties

For every smooth quasi-projective complex algebraic variety $U$, the singular cohomology $H^k(U, \mathbb{Z})$ carries a canonical functorial mixed Hodge structure with weights in $[k, 2k]$, independent of the choice of smooth projective compactification $\bar X$ with simple normal crossing boundary.

Let $U$ be a smooth quasi-projective complex algebraic variety. By Hironaka's resolution of singularities applied to a projective closure of $U$, there exists an open immersion $j : U \hookrightarrow \bar X$ into a smooth projective complex variety $\bar X$ whose complement $D = \bar X \setminus U = \bigcup_{i=1}^N D_i$ is a reduced simple normal crossing divisor. (The same construction applies to any Zariski-open subset $U$ of a compact Kähler manifold $\bar X$ with simple normal crossing complement; general smooth separated varieties are covered via hyperresolutions in Deligne's Hodge III.)

**Theorem (Deligne 1971, Theorem 3.2.5).**

1. **Logarithmic mixed Hodge complex.** Equipping $\mathbf{R}j_* \mathbb{Q}_U$ with the canonical truncation filtration $\tau_{\le m}$ and $\Omega^\bullet_{\bar X}(\log D)$ with the pole-order filtration $W_\bullet$ and brutal Hodge filtration $F^p \Omega^\bullet_{\bar X}(\log D) = \Omega^{\ge p}_{\bar X}(\log D)$ defines a cohomological mixed Hodge complex on $\bar X$, whose weight-graded piece $\mathrm{Gr}^W_m$ is quasi-isomorphic via the Poincaré residue to $(a_m)_* \mathbb{Q}_{D^{(m)}}(-m)[-m]$.
2. **Weights and spectral sequences.** For every $k \ge 0$, $H^k(U, \mathbb{Z})$ inherits a mixed Hodge structure whose weights lie in the range $[k, 2k]$:

$$0 = W_{k-1} H^k(U, \mathbb{Q}) \subseteq W_k H^k(U, \mathbb{Q}) \subseteq \cdots \subseteq W_{2k} H^k(U, \mathbb{Q}) = H^k(U, \mathbb{Q}),$$

where the lowest weight piece $W_k H^k(U, \mathbb{Q})$ equals $\operatorname{im}(j^* : H^k(\bar X, \mathbb{Q}) \to H^k(U, \mathbb{Q}))$. The Hodge spectral sequence $E_1^{p,q} = H^q(\bar X, \Omega^p_{\bar X}(\log D)) \Rightarrow H^{p+q}(U, \mathbb{C})$ degenerates at $E_1$, and the weight spectral sequence $E_1^{-m, k+m} = H^{k-m}(D^{(m)}, \mathbb{Q})(-m) \Rightarrow H^k(U, \mathbb{Q})$ degenerates at $E_2$.
3. **Independence and functoriality.** The resulting mixed Hodge structure on $H^k(U, \mathbb{Z})$ is independent of the choice of smooth projective compactification $(\bar X, D)$ and is functorial under all morphisms $f : U \to U'$ of smooth quasi-projective complex algebraic varieties.

## Depends on

- [Deligne's cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Logarithmic de Rham complex and Poincaré residue](logarithmic-de-rham-complex-and-residue.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md)

## Proof depends on

- [Deligne's cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Logarithmic de Rham complex and Poincaré residue](logarithmic-de-rham-complex-and-residue.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Strictness of morphisms of mixed Hodge structures](strictness-of-morphisms-of-mixed-hodge-structures.md)
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md)

## Sources

- P. Deligne, *Théorie de Hodge, II*, [Publ. Math. IHÉS 40 (1971), 5–57](https://doi.org/10.1007/BF02684692), §3.2, Theorem 3.2.5 and Corollary 3.2.13.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §4.2, Theorem 4.2 and Corollary 4.5.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §8.3.3, Theorem 8.24 and Corollary 8.28.
