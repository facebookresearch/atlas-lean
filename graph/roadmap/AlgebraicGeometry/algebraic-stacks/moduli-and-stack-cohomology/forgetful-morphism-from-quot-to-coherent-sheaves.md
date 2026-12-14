# Forgetful morphism from Quot to coherent sheaves

**Definition.** Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented separated morphism of algebraic spaces over $S$, and let $\mathcal F$ be a quasi-coherent $\mathcal O_X$-module. Let $\mathit{Quot}_{\mathcal F/X/B}$ be the associated [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md) over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ for [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md), and let $\mathcal C oh_{X/B}$ be the stack of coherent sheaves relative to $X \to B$.

Define the forgetful $1$-morphism of stacks in groupoids on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$

$$
\Phi \colon \mathit{Quot}_{\mathcal F/X/B} \longrightarrow \mathcal C oh_{X/B}
$$

by associating to a quotient $\mathcal F_T \twoheadrightarrow \mathcal Q$ over $h \colon T \to B$ the module $\mathcal Q$ (as an object $(h,\mathcal Q)$ of $\mathcal C oh_{X/B}(T)$).

## Depends on

- [Definition of the Quot functor](definition-of-the-quot-functor.md)
- [Associated category in setoids of the Quot functor](associated-category-in-setoids-of-the-quot-functor.md)
- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md)

## Proof depends on

None; this is a definition.

## Expansion

Verify that sending a quotient class $\mathcal F_T \twoheadrightarrow \mathcal Q$ to its target module $\mathcal Q$ defines a $1$-morphism of categories fibred in groupoids from the split stack $\mathcal S_{\mathrm{Quot}_{\mathcal F/X/B}}$ of Algebraic Stacks, Section Tag 04SU to $\mathcal C oh_{X/B}$ (canonical choices of quotient representatives and induced transition isomorphisms on pullbacks).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section [Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ), proof of Proposition [Tag 09TU](https://stacks.math.columbia.edu/tag/09TU), forgetful $1$-morphism to $\mathcal C oh_{X/B}$.
