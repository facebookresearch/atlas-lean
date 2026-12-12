# Abelian structure, flat pullback, and higher direct images of quasi-coherent sheaves on stacks

For any algebraic stack $\mathcal{X}$, $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$ is an abelian category with exact flat pullback, cokernels computed in $\mathrm{Mod}(\mathcal{O}_{\mathcal{X}})$, and kernels recovered via the coherator $Q = g_! g^{-1}$; for any qcqs morphism $f \colon \mathcal{X} \to \mathcal{Y}$, higher direct images $R^i f_*$ preserve locally quasi-coherent modules.

Let $\mathcal{X}$ be an algebraic stack over a base scheme $S$.

**Lemma (Exactness and pushforward properties of $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$).**

**Abelian structure and coherator (`Tag 0GQL`, `Tag 0778`).** The category $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$ is abelian. The inclusion into $\mathrm{Mod}(\mathcal{O}_{\mathcal{X}})$ is right exact (preserving cokernels, images, and colimits) but not exact in general because kernels in $\mathrm{Mod}(\mathcal{O}_{\mathcal{X}})$ can carry parasitic submodules. The coherator functor

$$Q = g_! g^{-1} \colon \mathrm{LQCoh}^{\mathrm{fbc}}(\mathcal{O}_{\mathcal{X}}) \longrightarrow \mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$$

is right adjoint to the inclusion and kills parasitic modules, yielding the kernel in $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$.

**Exactness of flat pullback (`Tag 076X`).** If $f \colon \mathcal{X} \to \mathcal{Y}$ is a flat morphism of algebraic stacks, then the pullback functor

$$f^* \colon \mathrm{QCoh}(\mathcal{O}_{\mathcal{Y}}) \longrightarrow \mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$$

is exact.

**Higher direct images under qcqs morphisms (`Tag 075Z`).** If $f \colon \mathcal{X} \to \mathcal{Y}$ is a quasi-compact and quasi-separated morphism of algebraic stacks and $\mathcal{F}$ is a locally quasi-coherent $\mathcal{O}_{\mathcal{X}}$-module on $\mathcal{X}_{\mathrm{et}}$, then $R^i f_* \mathcal{F}$ is locally quasi-coherent on $\mathcal{Y}_{\mathrm{et}}$ for every $i \ge 0$ (and has the flat base change property when $\mathcal{F} \in \mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$, so $Q(R^i f_* \mathcal{F}) \in \mathrm{QCoh}(\mathcal{O}_{\mathcal{Y}})$).

## Depends on

- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Properties of morphisms of algebraic stacks smooth-local on source and target](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md)

## Proof depends on

- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Functoriality and non-functoriality of the lisse-étale site](lisse-etale-functoriality-and-non-functoriality.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 075Z](https://stacks.math.columbia.edu/tag/075Z)), Lemma ([Tag 076X](https://stacks.math.columbia.edu/tag/076X)), Lemma ([Tag 0778](https://stacks.math.columbia.edu/tag/0778)), and Remark ([Tag 0GQL](https://stacks.math.columbia.edu/tag/0GQL)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Ch. 9.
