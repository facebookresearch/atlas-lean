# Algebraicity of the Picard stack as an open substack of coherent sheaves

For a flat, proper, finitely presented morphism $f \colon X \to B$ of algebraic spaces, the Picard stack $\mathcal{P}ic_{X/B}$ is an open substack of $\mathcal{C}oh_{X/B}$ and is therefore an algebraic stack, and when $\mathcal{O}_T \xrightarrow{\sim} f_{T,*}\mathcal{O}_{X_T}$ holds universally, the fppf Picard sheaf $\mathrm{Pic}_{X/B}$ is an algebraic space.

Let $S$ be a scheme and let $f \colon X \to B$ be a flat, proper, finitely presented morphism of algebraic spaces over $S$. The **Picard stack** $\mathcal{P}ic_{X/B} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ has objects over an $S$-scheme $T$ given by pairs $(T \to B, \mathcal{L})$ where $\mathcal{L}$ is an invertible $\mathcal{O}_{X_T}$-module, and morphisms given by isomorphisms of invertible sheaves. The **Picard functor** $\mathrm{Pic}_{X/B}$ is the fppf sheafification of $(T \to B) \mapsto \mathrm{Pic}(X_T)$.

**Theorem (Artin, Stacks Project).**

1. (**Openness in $\mathcal{C}oh_{X/B}$**) The natural inclusion $1$-morphism $\mathcal{P}ic_{X/B} \to \mathcal{C}oh_{X/B}$ is representable by open immersions (`Tag 0D03`).
2. (**Algebraicity of the Picard stack**) Consequently, $\mathcal{P}ic_{X/B}$ is an algebraic stack (`Tag 0D04`).
3. (**Representability of the Picard space**) If in addition $\mathcal{O}_T \to f_{T,*} \mathcal{O}_{X_T}$ is an isomorphism for every $B$-scheme $T$ (cohomologically flat in dimension $0$), then the Picard functor $\mathrm{Pic}_{X/B}$ is representable by an algebraic space over $B$ (`Tag 0D2C`).

## Depends on

- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)

## Proof depends on

- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Fpqc descent of finiteness and flatness of quasi-coherent sheaves](../flat-descent/fpqc-descent-of-quasi-coherent-module-properties.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0D03](https://stacks.math.columbia.edu/tag/0D03)), Proposition ([Tag 0D04](https://stacks.math.columbia.edu/tag/0D04)), and Proposition ([Tag 0D2C](https://stacks.math.columbia.edu/tag/0D2C)).
- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of K. Kodaira)*, Univ. Tokyo Press, 1969, Theorem 7.3.
- S. L. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, pp. 235–321.
