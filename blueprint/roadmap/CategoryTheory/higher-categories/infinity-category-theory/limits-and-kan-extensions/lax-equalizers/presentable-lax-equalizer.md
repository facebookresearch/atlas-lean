# A presentability criterion for lax equalizers

Assume $C$ is presentable, $D$ accessible, $F:C\to D$ preserves all small colimits, and $G:C\to D$ is accessible. Then $\operatorname{LEq}(F,G)$ is presentable, and its forgetful functor to $C$ preserves all small colimits. No colimit-preservation hypothesis on $G$ is imposed.

## Proof sketch

Accessible products, arrow categories and pullbacks give accessibility. For a small inserter diagram, form its underlying colimit $c$ in $C$. Since $F$ preserves that colimit, the diagram of arrows extends uniquely up to its coherent universal choice to an arrow $F(c)\to G(c)$. The mapping-space equalizer formula proves that this extension is a colimit in the inserter. Thus all small colimits exist and are created in $C$.

## Depends on

- [The lax equalizer of infinity-functors](lax-equalizer-infinity-category.md)
- [Colimit in an infinity-category](../infinity-colimit.md)
- [Accessible infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/accessible-infinity-category.md)
- [Accessible functor of infinity-categories](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/accessible-infinity-functor.md)
- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)

## Proof depends on

- [Mapping spaces in a lax equalizer](lax-equalizer-mapping-space.md)
- [Pullbacks of accessible categories](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/accessible-category-pullbacks.md)

## Expansion

- Represent accessibility of the arrow infinity-category and its endpoint functors at a common cardinal. The source uses HTT Proposition5.4.4.3; the generic accessible pullback and direct colimit construction are separate inputs.


## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionII.1.5(iv), pp243–244; accessibility and direct colimit-extension argument.
