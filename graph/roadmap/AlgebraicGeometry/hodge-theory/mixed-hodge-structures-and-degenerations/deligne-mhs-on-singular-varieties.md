# Deligne's mixed Hodge structure on singular complex algebraic varieties

For every separated complex algebraic variety $X$ (possibly singular, reducible, or non-compact), the singular cohomology $H^k(X, \mathbb{Z})$ carries a canonical functorial mixed Hodge structure with weights in $[0, 2k]$, narrowing to $[0, k]$ when $X$ is compact and $[k, 2k]$ when $X$ is smooth.

Let $X$ be any separated scheme of finite type over $\mathbb{C}$ (in particular, any complex algebraic variety, possibly singular or non-compact).

**Theorem (Deligne 1974, Theorem 8.2.2 and Theorem 8.2.4).**

1. **Existence and functoriality.** For every integer $k \ge 0$, $H^k(X, \mathbb{Z})$ carries a canonical mixed Hodge structure $(H^k(X, \mathbb{Z}), W_\bullet, F^\bullet)$ that agrees with the classical pure Hodge structure when $X$ is smooth and projective and with the logarithmic mixed Hodge structure when $X$ is smooth, and is functorial under all morphisms $f : X \to Y$ of complex algebraic varieties.
2. **Weight bounds.** The non-zero weight-graded pieces $\mathrm{Gr}^W_m H^k(X, \mathbb{Q})$ satisfy:
   - $0 \le m \le 2k$ in general (and $m \le 2 \dim X$);
   - $0 \le m \le k$ whenever $X$ is proper (compact);
   - $k \le m \le 2k$ whenever $X$ is smooth;
   - pure of weight $k$ whenever $X$ is smooth and proper.
3. **Compatibility with algebraic topology.** Cup products, Künneth isomorphisms, relative cohomology long exact sequences for closed subvarieties $Z \subset X$, and Mayer–Vietoris sequences for Zariski-open or closed algebraic covers are morphisms (and exact sequences) in the category of mixed Hodge structures.

## Expansion

A full expansion should decompose Deligne's Hodge III construction (or Guillén–Navarro Aznar's cubical simplification) into:

- Cohomological descent for proper surjective morphisms and simplicial / cubical hyperresolutions $\epsilon : X_\bullet \to X$ by smooth varieties with compactifications $(\bar X_\bullet, D_\bullet)$ having normal crossing boundaries.
- Construction of the diagonal weight filtration on the total complex of a simplicial (or cubical) cohomological mixed Hodge complex (Deligne 1974, §5–§6 and §8.1.15).
- Verification that the resulting mixed Hodge structure on $H^k(X, \mathbb{Z}) \cong \mathbb{H}^k(X_\bullet, \mathbb{Z})$ is independent of the choice of hyperresolution and compactification, and satisfies weight bounds and Künneth/Mayer–Vietoris compatibility.

## Depends on

- [Deligne's mixed Hodge structure on smooth quasi-projective varieties](deligne-mhs-on-smooth-open-varieties.md)
- [Deligne's cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md)

## Proof depends on

- [Deligne's mixed Hodge structure on smooth quasi-projective varieties](deligne-mhs-on-smooth-open-varieties.md)
- [Deligne's cohomological mixed Hodge complexes](deligne-mixed-hodge-complexes.md)
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md)

## Sources

- P. Deligne, *Théorie de Hodge, III*, [Publ. Math. IHÉS 44 (1974), 5–77](https://doi.org/10.1007/BF02685881), §8.2, Theorem 8.2.2 and Proposition 8.2.5.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §5.3–§5.4, Theorem 5.39 and Corollary 5.42.
- F. Guillén, V. Navarro Aznar, P. Pascual-Gainza, and F. Puerta, [*Hyperrésolutions cubiques et descente cohomologique*](https://doi.org/10.1007/BFb0085054), Lecture Notes in Mathematics 1335, Springer, 1988, Ch. IV.
