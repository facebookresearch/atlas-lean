# Seidel's homological mirror symmetry for the genus-$2$ curve

The split-closed derived Fukaya category of a closed oriented symplectic surface of genus $2$ is triangulated-equivalent to the split-closed singularity category of the zero fiber of a Landau–Ginzburg superpotential on a crepant resolution of $\mathbb C^3/(\mathbb Z/5)$.

Let $(\Sigma_2, \omega)$ be a closed oriented surface of genus $2$ equipped with an area form $\omega$, and let $\mathcal F(\Sigma_2)$ be its $\mathbb Z/2$-graded Fukaya category over $\mathbb C$ (defined over $\mathbb C$ without Novikov completion by choosing balanced exact-type Lagrangians and area-zero perturbations, or over $\Lambda_{\mathbb C}$).

On the B-side, let $V = \mathbb C^3$ with dual coordinates $(v_1, v_2, v_3)$, let $Z = \mathbb Z/5 \subset \operatorname{SL}(V)$ act diagonally by $\operatorname{diag}(\zeta, \zeta, \zeta^3)$ with $\zeta = e^{2\pi i/5}$, let $X \to \bar X = V / Z$ be the crepant resolution given by the $Z$-Hilbert scheme, and let $H \subset X$ be the inverse image of the zero locus of the $Z$-invariant superpotential

$$
W = -v_1 v_2 v_3 + v_1^5 + v_2^5 + v_3^5 \in \mathbb C[v_1, v_2, v_3]^Z.
$$

**Theorem (Seidel 2011):** There is an equivalence of $\mathbb Z/2$-graded triangulated categories

$$
D^\pi \mathcal F(\Sigma_2) \xrightarrow{\;\sim\;} D^\pi_{\mathrm{sing}}(H),
$$

identifying the split-closed derived Fukaya category of the genus-$2$ surface with the split-closed triangulated category of singularities of the mirror Landau–Ginzburg fiber $H$.

## Depends on

- [Orlov's equivalence for singularity categories and matrix factorizations](orlov-derived-category-of-singularities-and-matrix-factorizations.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)
- [Seidel's long exact triangle for Lagrangian Dehn twists](../exact-and-wrapped-fukaya-categories/seidel-long-exact-triangle-for-lagrangian-dehn-twists.md)

## Proof depends on

- [Orlov's equivalence for singularity categories and matrix factorizations](orlov-derived-category-of-singularities-and-matrix-factorizations.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Seidel's long exact triangle for Lagrangian Dehn twists](../exact-and-wrapped-fukaya-categories/seidel-long-exact-triangle-for-lagrangian-dehn-twists.md)

## Expansion

Decomposing Seidel's genus-$2$ HMS theorem into intermediate results requires:

- **Five-fold branched cover and $Z$-equivariant Fukaya category:** presenting $\Sigma_2$ as a $\mathbb Z/5$-cover of the $3$-punctured sphere (pair of pants) and constructing a single split-generating immersed/covering Lagrangian whose endomorphism algebra is a $Z$-equivariant $A_\infty$-deformation of the exterior algebra $\Lambda(\mathbb C^3)$;
- **Kontsevich formality and finite determinacy (Seidel §2–4):** classifying $Z$-equivariant $A_\infty$-structures on $\Lambda(\mathbb C^3)$ via Hochschild cohomology and proving that the cubic term $-v_1 v_2 v_3$ and degree-$5$ terms $v_1^5 + v_2^5 + v_3^5$ uniquely pin down the $A_\infty$-structure up to quasi-isomorphism;
- **Matrix factorizations and derived McKay correspondence (Seidel §10–11):** computing the endomorphism $A_\infty$-algebra of the skyscraper sheaf $\mathcal O_0 \in D^\pi_{\mathrm{sing}, Z}(W^{-1}(0))$ via Koszul duality and matching $D^\pi_{\mathrm{sing}, Z}(W^{-1}(0)) \simeq D^\pi_{\mathrm{sing}}(H)$.

## Sources

- P. Seidel, *Homological mirror symmetry for the genus two curve*, J. Algebraic Geom. 20 (2011), 727–769, Theorem 1.1, [doi:10.1090/S1056-3911-10-00550-3](https://doi.org/10.1090/S1056-3911-10-00550-3).
