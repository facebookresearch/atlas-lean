# Relative Fukaya category and first-order Hochschild deformation

The relative Fukaya category $\mathcal F(X, D)$ of a compact symplectic manifold relative to an anticanonical divisor $D$ is a formal $A_\infty$-deformation over $\mathbb K[[q]]$ of the exact affine Fukaya category $\mathcal F(X \setminus D)$, weighting each holomorphic polygon by $q^{u \cdot D}$ and governed to first order by a Hochschild class in $HH^2(\mathcal F(X \setminus D))$.

Let $(X, \omega)$ be a closed $2n$-dimensional symplectic Calabi–Yau manifold (or polarized Kähler manifold) and let $D \subset X$ be a smooth (or normal-crossings) symplectic divisor representing the symplectic class $[\omega]$ (or supporting an ample/anticanonical divisor) such that $M = X \setminus D$ is an exact Liouville manifold with $2c_1(M) = 0$.

1. **Relative Fukaya category $\mathcal F(X, D)$:** Its objects are compact exact graded Spin Lagrangian branes $L \subset M = X \setminus D$. Its morphism spaces are $CF^*(L_0, L_1) \otimes_{\mathbb K} \mathbb K[[q]]$ (or $\mathbb K[[q_1, \dots, q_r]]$ for a normal-crossings divisor $D = \bigcup_{i=1}^r D_i$), and its $A_\infty$-operations $\mu^d_{\mathrm{rel}}$ count rigid perturbed pseudoholomorphic $(d+1)$-gons $u : S \to X$ weighted by the nonnegative intersection multiplicity $u \cdot D \in \mathbb Z_{\ge 0}$:

$$
\mu^d_{\mathrm{rel}} = \sum_{k=0}^{\infty} q^k \mu^d_k,
$$

where $\mu^d_k$ counts polygons $u$ with $u \cdot D = k$. Positivity of intersections with $D$ ensures every term has $k \ge 0$.

2. **Exact specialization and first-order Hochschild class:** Setting $q = 0$ retains only polygons disjoint from $D$, recovering the exact affine Fukaya category $\mathcal F(X \setminus D)$. Consequently, $\mathcal F(X, D)$ is a formal $A_\infty$-deformation of $\mathcal F(X \setminus D)$ over $\mathbb K[[q]]$ whose order-$q^1$ term $\alpha_1 = \{\mu^d_1\}_{d \ge 1}$ is a Hochschild $2$-cocycle defining a canonical deformation class $[\alpha_1] \in HH^2(\mathcal F(X \setminus D))$.

3. **Base change to the Novikov field (Seidel 2015, §8, Proposition 8.8):** In the setting of a smooth projective Calabi–Yau variety $X$ with smooth ample hyperplane divisor $D = X_\infty$ and rational exact branes disjoint from $X_\infty$, extending scalars from $\Lambda_{\mathbb N} = \mathbb K[[q]]$ to the Novikov field $\Lambda_{\mathbb Q}$ embeds $\mathcal F(X, X_\infty) \otimes_{\Lambda_{\mathbb N}} \Lambda_{\mathbb Q}$ into the closed Fukaya category $\mathcal F(X, \omega)$.

## Depends on

- [The exact Fukaya $A_\infty$-category and Stasheff relations](../exact-and-wrapped-fukaya-categories/exact-fukaya-category-and-a-infinity-relations.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Novikov rings, valuation convergence, and non-exact Fukaya weighting](novikov-ring-and-non-exact-fukaya-weighting.md)

## Proof depends on

- [The exact Fukaya $A_\infty$-category and Stasheff relations](../exact-and-wrapped-fukaya-categories/exact-fukaya-category-and-a-infinity-relations.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)

## Sources

- P. Seidel, *Homological mirror symmetry for the quartic surface*, Mem. Amer. Math. Soc. 236 (2015), no. 1116, §8 (Relative Fukaya categories), [doi:10.1090/memo/1116](https://doi.org/10.1090/memo/1116).
- N. Sheridan, *Homological mirror symmetry for Calabi–Yau hypersurfaces in projective space*, Invent. Math. 199 (2015), 1–186, §1.5 and §3, [doi:10.1007/s00222-014-0507-2](https://doi.org/10.1007/s00222-014-0507-2).
