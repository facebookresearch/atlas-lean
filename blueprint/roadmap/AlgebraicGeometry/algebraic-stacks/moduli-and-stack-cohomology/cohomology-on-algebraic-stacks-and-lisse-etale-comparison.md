# Cohomology on algebraic stacks and lisse-étale comparison

For any abelian sheaf or $\mathcal{O}_{\mathcal{X}}$-module $\mathcal{F}$ on an algebraic stack $\mathcal{X}$, cohomology on $\mathcal{X}_{\mathrm{et}}$ agrees canonically with lisse-étale cohomology (and $\mathcal{X}_{\mathrm{fppf}}$ with $\mathcal{X}_{\mathrm{flat,fppf}}$), and is computed by the Čech-to-derived spectral sequence of a smooth presentation.

Let $\mathcal{X}$ be an algebraic stack over a base scheme $S$, and let

$$g \colon \mathrm{Sh}(\mathcal{X}_{\mathrm{lis\text{-}et}}) \longrightarrow \mathrm{Sh}(\mathcal{X}_{\mathrm{et}})$$

be the canonical morphism of topoi (and analogously for the flat-fppf site inside $\mathcal{X}_{\mathrm{fppf}}$).

**Theorem (Cohomology comparison and Čech-to-derived spectral sequence).**

**Lisse-étale and flat-fppf cohomology comparison (`Tag 0GR0`).** For every abelian sheaf (or $\mathcal{O}_{\mathcal{X}}$-module) $\mathcal{F}$ on $\mathcal{X}_{\mathrm{et}}$, every integer $p \ge 0$, and every object $x$ of $\mathcal{X}_{\mathrm{lis\text{-}et}}$, restriction induces canonical isomorphisms

$$H^p(\mathcal{X}_{\mathrm{et}}, \mathcal{F}) \xrightarrow{\;\sim\;} H^p(\mathcal{X}_{\mathrm{lis\text{-}et}}, g^{-1} \mathcal{F}), \qquad H^p(x, \mathcal{F}) \xrightarrow{\;\sim\;} H^p(\mathcal{X}_{\mathrm{lis\text{-}et}}/x, g^{-1} \mathcal{F}).$$

The analogous isomorphisms hold comparing $\mathcal{X}_{\mathrm{fppf}}$ and $\mathcal{X}_{\mathrm{flat,fppf}}$.

**Čech-to-derived spectral sequence of a presentation (`Tag 06XG`).** Let $f \colon \mathcal{U} \to \mathcal{X}$ be a faithful $1$-morphism from a category fibered in groupoids with equalizers (for example a smooth surjective presentation $U \to \mathcal{X}$ from a scheme $U$), and let $\mathcal{U}_p$ be the $(p+1)$-fold $2$-fiber product of $\mathcal{U}$ over $\mathcal{X}$ with projection $f_p \colon \mathcal{U}_p \to \mathcal{X}$. For any standard topology $\tau$ (Zariski, étale, smooth, syntomic, or fppf) such that $f$ covers objects $\tau$-locally and any $\mathcal{O}_{\mathcal{X}}$-module $\mathcal{F}$ on $\mathcal{X}_\tau$, there is a first-quadrant spectral sequence of $\Gamma(\mathcal{X}, \mathcal{O}_{\mathcal{X}})$-modules

$$E_1^{p, q} = H^q\bigl((\mathcal{U}_p)_\tau, f_p^* \mathcal{F}\bigr) \;\Longrightarrow\; H^{p+q}(\mathcal{X}_\tau, \mathcal{F}).$$

## Depends on

- [Lisse-étale and flat-fppf sites of an algebraic stack](lisse-etale-and-flat-fppf-sites-of-an-algebraic-stack.md)
- [Functoriality and non-functoriality of the lisse-étale site](lisse-etale-functoriality-and-non-functoriality.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Smooth groupoid presentation of an algebraic stack](../artin-and-deligne-mumford-stacks/smooth-groupoid-presentation-of-an-algebraic-stack.md)

## Proof depends on

- [Lisse-étale and flat-fppf sites of an algebraic stack](lisse-etale-and-flat-fppf-sites-of-an-algebraic-stack.md)
- [Functoriality and non-functoriality of the lisse-étale site](lisse-etale-functoriality-and-non-functoriality.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Smooth groupoid presentation of an algebraic stack](../artin-and-deligne-mumford-stacks/smooth-groupoid-presentation-of-an-algebraic-stack.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0GR0](https://stacks.math.columbia.edu/tag/0GR0)) and Lemma ([Tag 06XG](https://stacks.math.columbia.edu/tag/06XG)).
- M. C. Olsson, [*Sheaves on Artin stacks*](https://doi.org/10.1515/CRELLE.2007.012), J. Reine Angew. Math. 603 (2007), §2–§6.
