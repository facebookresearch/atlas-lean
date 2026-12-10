# Functoriality and non-functoriality of the lisse-étale site

The inclusion of $\mathcal{X}_{\mathrm{lis\text{-}et}}$ into $\mathcal{X}_{\mathrm{et}}$ and any smooth morphism $f \colon \mathcal{X} \to \mathcal{Y}$ induce genuine morphisms of ringed topoi commuting with higher direct images, whereas a general morphism of schemes or stacks need not induce a morphism of lisse-étale topoi.

Let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of algebraic stacks over a base scheme $S$.

**Theorem (Comparison morphism, smooth functoriality, and non-functoriality in general).**

**Inclusion into the big site (`Tag 0788`, `Tag 0789`, `Tag 078A`).** The inclusions

$$\mathcal{X}_{\mathrm{lis\text{-}et}} \hookrightarrow \mathcal{X}_{\mathrm{et}}, \qquad \mathcal{X}_{\mathrm{flat,fppf}} \hookrightarrow \mathcal{X}_{\mathrm{fppf}}$$

are fully faithful, continuous, and cocontinuous, inducing a flat morphism of ringed topoi

$$g \colon \bigl(\mathrm{Sh}(\mathcal{X}_{\mathrm{lis\text{-}et}}), \mathcal{O}_{\mathcal{X}_{\mathrm{lis\text{-}et}}}\bigr) \longrightarrow \bigl(\mathrm{Sh}(\mathcal{X}_{\mathrm{et}}), \mathcal{O}_{\mathcal{X}}\bigr)$$

whose pullback $g^{-1} = g^*$ is restriction and admits a left adjoint $g_!$ on abelian sheaves and modules satisfying $g^* g_! = \mathrm{id}$ and

$$g_! \mathcal{O}_{\mathcal{X}_{\mathrm{lis\text{-}et}}} = \mathcal{O}_{\mathcal{X}}.$$

**Smooth functoriality (`Tag 07AT`, `Tag 0GR3`).** If $f \colon \mathcal{X} \to \mathcal{Y}$ is smooth, then $f$ restricts to a continuous and cocontinuous functor between lisse-étale sites, defining a morphism of ringed topoi

$$f' \colon \mathrm{Sh}(\mathcal{X}_{\mathrm{lis\text{-}et}}) \longrightarrow \mathrm{Sh}(\mathcal{Y}_{\mathrm{lis\text{-}et}})$$

compatible with the big étale topos morphism $f$, and the base-change map $g^{-1} R f_* \mathcal{F} \to R f'_* (g')^{-1} \mathcal{F}$ is an isomorphism for every abelian sheaf $\mathcal{F}$ on $\mathcal{X}_{\mathrm{et}}$. The analogous statement holds for flat morphisms and $\mathcal{X}_{\mathrm{flat,fppf}}$.

**Failure of functoriality for non-smooth morphisms (`Tag 07BF`, `Tag 07BG`).** A general morphism $f \colon X \to Y$ of schemes need not induce a morphism of lisse-étale topoi because the pullback $u_s$ induced by $V \mapsto V \times_Y X$ on lisse-étale sites is not left exact in general. Explicitly, for the closed immersion

$$f \colon \mathrm{Spec}(\mathbb{F}_p) \hookrightarrow \mathrm{Spec}(\mathbb{Z})$$

and the two smooth maps $a(x) = x$, $b(x) = x + p$ on $\mathbb{A}^1_{\mathbb{Z}}$, the equalizer of $h_a$ and $h_b$ on the lisse-étale site of $\mathrm{Spec}(\mathbb{Z})$ is empty, whereas after base change to $\mathbb{F}_p$ the maps coincide and have nonempty equalizer $h_{\mathbb{A}^1_{\mathbb{F}_p}}$.

## Depends on

- [Lisse-étale and flat-fppf sites of an algebraic stack](lisse-etale-and-flat-fppf-sites-of-an-algebraic-stack.md)

## Proof depends on

- [Lisse-étale and flat-fppf sites of an algebraic stack](lisse-etale-and-flat-fppf-sites-of-an-algebraic-stack.md)
- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](../artin-and-deligne-mumford-stacks/two-fiber-products-of-algebraic-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemmas ([Tag 0788](https://stacks.math.columbia.edu/tag/0788), [Tag 0789](https://stacks.math.columbia.edu/tag/0789), [Tag 078A](https://stacks.math.columbia.edu/tag/078A)), Lemma ([Tag 07AT](https://stacks.math.columbia.edu/tag/07AT)), Lemma ([Tag 0GR3](https://stacks.math.columbia.edu/tag/0GR3)), Section ([Tag 07BF](https://stacks.math.columbia.edu/tag/07BF)), and Lemma ([Tag 07BG](https://stacks.math.columbia.edu/tag/07BG)).
- M. C. Olsson, [*Sheaves on Artin stacks*](https://doi.org/10.1515/CRELLE.2007.012), J. Reine Angew. Math. 603 (2007), §3.4–§4.
