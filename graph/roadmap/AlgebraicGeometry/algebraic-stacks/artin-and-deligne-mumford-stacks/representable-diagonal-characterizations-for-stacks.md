# Characterizations of representable diagonals for categories fibered in groupoids

For a category fibered in groupoids $\mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$, the diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is representable by algebraic spaces if and only if every $\underline{\mathrm{Isom}}(x, y)$ is an algebraic space, equivalently every 1-morphism from a scheme to $\mathcal{X}$ is representable by algebraic spaces.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids.

**Lemma.** The following conditions on $\mathcal{X}$ are equivalent:

1. the diagonal $1$-morphism $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ is representable by algebraic spaces;
2. for every scheme $U$ over $S$ and any objects $x, y \in \operatorname{Ob}(\mathcal{X}_U)$, the presheaf $\underline{\mathrm{Isom}}_U(x, y)$ on $(\mathrm{Sch}/U)_{\mathrm{fppf}}$ is an algebraic space over $U$;
3. for every scheme $U$ over $S$ and every $x \in \operatorname{Ob}(\mathcal{X}_U)$, the associated $1$-morphism $x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$ is representable by algebraic spaces;
4. for every pair of schemes $T_1, T_2$ over $S$ and any $x_i \in \operatorname{Ob}(\mathcal{X}_{T_i})$ ($i = 1, 2$), the $2$-fiber product $T_1 \times_{x_1, \mathcal{X}, x_2} T_2$ is representable by an algebraic space; and
5. for every category fibered in groupoids $\mathcal{U}$ representable by an algebraic space over $S$, every $1$-morphism $\mathcal{U} \to \mathcal{X}$ is representable by algebraic spaces.

## Depends on

- [The 2-Yoneda lemma for fibered categories](../fibered-categories-and-stacks/two-yoneda-lemma-for-fibered-categories.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Has Representable Diagonal](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/has-representable-diagonal.md)
- [Isom Presheaf](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/isom-presheaf.md)

## Proof depends on

- [The 2-Yoneda lemma for fibered categories](../fibered-categories-and-stacks/two-yoneda-lemma-for-fibered-categories.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Characterizations of representable diagonals for sheaves on schemes](../algebraic-spaces/representable-diagonal-equivalences-for-sheaves.md)
- [Has Representable Diagonal](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/has-representable-diagonal.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 045G](https://stacks.math.columbia.edu/tag/045G)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Proposition 8.1.4.
