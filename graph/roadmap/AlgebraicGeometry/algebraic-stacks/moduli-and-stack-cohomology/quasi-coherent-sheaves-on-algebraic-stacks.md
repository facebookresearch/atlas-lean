# Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence

A sheaf of $\mathcal{O}_{\mathcal{X}}$-modules on an algebraic stack $\mathcal{X}$ is quasi-coherent if and only if it restricts to a quasi-coherent module on every scheme over $\mathcal{X}$ with invertible transition maps, giving an equivalence between big-site and lisse-étale quasi-coherent sheaves.

Let $\mathcal{X}$ be an algebraic stack over $S$ and let $\mathcal{F}$ be a sheaf of $\mathcal{O}_{\mathcal{X}}$-modules on $\mathcal{X}_{\mathrm{fppf}}$ (or $\mathcal{X}_{\mathrm{et}}$). Recall that $\mathcal{F}$ is **quasi-coherent** if it locally admits a presentation

$$\bigoplus_{j \in J} \mathcal{O} \longrightarrow \bigoplus_{i \in I} \mathcal{O} \longrightarrow \mathcal{F} \longrightarrow 0$$

on the site.

**Theorem (Cartesian and lisse-étale characterizations of $\mathrm{QCoh}(\mathcal{X})$).**

**Cartesian characterization.** A sheaf of $\mathcal{O}_{\mathcal{X}}$-modules $\mathcal{F}$ on $\mathcal{X}_{\mathrm{et}}$ (or $\mathcal{X}_{\mathrm{fppf}}$) is quasi-coherent if and only if for every object $x \in \mathrm{Ob}(\mathcal{X}_U)$ the restriction $\mathcal{F}|_{U_{\mathrm{Zar}}}$ is a quasi-coherent $\mathcal{O}_U$-module and for every morphism $f \colon x' \to x$ over $g \colon U' \to U$ the comparison map $g^*(\mathcal{F}|_U) \to \mathcal{F}|_{U'}$ is an isomorphism (i.e., $\mathcal{F}$ is cartesian). Equivalently, for a smooth presentation $(U, R, s, t, c)$ of $\mathcal{X}$, $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$ is equivalent to the category of quasi-coherent $\mathcal{O}_U$-modules equipped with a descent isomorphism $s^* \mathcal{G} \xrightarrow{\sim} t^* \mathcal{G}$ satisfying the cocycle condition on $R \times_U R$.

**Equivalence with lisse-étale and flat-fppf quasi-coherent sheaves.** The restriction and extension functors $g^{-1}$ and $g_!$ induce mutually inverse equivalences of categories

$$\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}}) \;\simeq\; \mathrm{QCoh}(\mathcal{X}_{\mathrm{lis\text{-}et}}, \mathcal{O}_{\mathcal{X}_{\mathrm{lis\text{-}et}}}) \;\simeq\; \mathrm{QCoh}(\mathcal{X}_{\mathrm{flat,fppf}}, \mathcal{O}_{\mathcal{X}_{\mathrm{flat,fppf}}}).$$

**Comparison for algebraic spaces.** When $\mathcal{X}$ is representable by an algebraic space $F$, restriction gives an equivalence

$$\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}}) \xrightarrow{\;\sim\;} \mathrm{QCoh}(\mathcal{O}_F)$$

compatible with pullback.

## Depends on

- [Lisse-étale and flat-fppf sites of an algebraic stack](lisse-etale-and-flat-fppf-sites-of-an-algebraic-stack.md)
- [Functoriality and non-functoriality of the lisse-étale site](lisse-etale-functoriality-and-non-functoriality.md)
- [Fpqc descent for quasi-coherent sheaves](../flat-descent/fpqc-descent-for-quasi-coherent-sheaves.md)
- [Unit cartesian](../quasi-coherent-sheaves-and-vector-bundles-on-stacks/cartesian-stack-modules/unit-cartesian.md)

## Proof depends on

- [Lisse-étale and flat-fppf sites of an algebraic stack](lisse-etale-and-flat-fppf-sites-of-an-algebraic-stack.md)
- [Functoriality and non-functoriality of the lisse-étale site](lisse-etale-functoriality-and-non-functoriality.md)
- [Fpqc descent for quasi-coherent sheaves](../flat-descent/fpqc-descent-for-quasi-coherent-sheaves.md)
- [Smooth groupoid presentation of an algebraic stack](../artin-and-deligne-mumford-stacks/smooth-groupoid-presentation-of-an-algebraic-stack.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 06WG](https://stacks.math.columbia.edu/tag/06WG)), Lemma ([Tag 06WI](https://stacks.math.columbia.edu/tag/06WI)), Lemma ([Tag 0EM8](https://stacks.math.columbia.edu/tag/0EM8)), Lemma ([Tag 0GQD](https://stacks.math.columbia.edu/tag/0GQD)), and Lemma ([Tag 07B1](https://stacks.math.columbia.edu/tag/07B1)).
- M. C. Olsson, [*Sheaves on Artin stacks*](https://doi.org/10.1515/CRELLE.2007.012), J. Reine Angew. Math. 603 (2007), §6.
