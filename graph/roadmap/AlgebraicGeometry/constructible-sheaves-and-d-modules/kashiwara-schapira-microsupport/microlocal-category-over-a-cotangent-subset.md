# The microlocal category over a subset of the cotangent bundle

Let $X$ be a smooth real manifold and $\mathbf{k}$ a commutative ring with identity and finite global dimension. Write $D^b(\mathbf{k}_X)$ for the bounded derived category of sheaves of $\mathbf{k}$-modules on $X$ and $\operatorname{SS}(F)$ for the microsupport of an object $F$.

Fix any subset $\Omega$ of the cotangent bundle $T^*X$. Use the full triangulated subcategory $\mathcal N_\Omega$ on the objects $F$ with $\operatorname{SS}(F)\cap\Omega=\varnothing$. The **microlocal category over $\Omega$** is the Verdier quotient

$$
D^b(\mathbf{k}_X;\Omega):=D^b(\mathbf{k}_X)/\mathcal N_\Omega.
$$

In this localization the objects stay the same. Invert the arrows $u:F\to G$ that fit into a distinguished triangle

$$
F\xrightarrow{u}G\longrightarrow H\longrightarrow F[1]
$$

with $\operatorname{SS}(H)\cap\Omega=\varnothing$, where $F[1]$ is the shift of $F$ by one.

## Depends on

- [Global dimension of a ring](../../../RingTheory/syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [The pretriangulated axioms](../../../CategoryTheory/triangulated-categories/pretriangulated-structures/the-pretriangulated-axioms.md)
- [Localization functors](../../../CategoryTheory/localization-of-categories/localization-functors/statement.md)

## Proof depends on

- [Microsupport avoidance defines a thick subcategory](microsupport-avoidance-is-thick.md)
- [Local cohomology tests for microlocal arrows](local-cohomology-tests-for-microlocal-arrows.md)

## Expansion

Construct the bounded derived category of sheaves and its local cohomology functors. In the pinned Mathlib, use `ObjectProperty.trW` for the arrows whose cones lie in $\mathcal N_\Omega$. Use `MorphismProperty.Localization` and `MorphismProperty.Q` for the path localization, with `Localization.Construction.lift`, `Localization.Construction.fac` and `Localization.Construction.uniq` for its universal property.

Once $\mathcal N_\Omega$ is triangulated, its arrow class admits a left calculus of fractions and is compatible with the triangulation. Apply `Triangulated.Localization.pretriangulated` and `Triangulated.Localization.isTriangulated`. Check the quotient and shift conventions against the two references, including the case of a subset that is not open.

## Sources

- Stéphane Guillermou and Pierre Schapira, *Microlocal theory of sheaves and Tamarkin’s non displaceability theorem*, arXiv:1106.1576v2 (15 February 2012), introduction, pp. 1–2, and §1, Localization, pp. 14–15.
- Stéphane Guillermou, Masaki Kashiwara and Pierre Schapira, *Sheaf quantization of Hamiltonian isotopies and applications to non-displaceability problems*, arXiv:1005.1517v4 (22 June 2011), §§1.2–1.3, pp. 5–6.
