# Mapping spaces in a lax equalizer

For $X=(c_X,\alpha_X)$ and $Y=(c_Y,\alpha_Y)$ in $\operatorname{LEq}(F,G)$, there is a natural homotopy equalizer

$$\operatorname{Map}_{\operatorname{LEq}}(X,Y)\simeq\operatorname{Eq}\!\left(\operatorname{Map}_{C}(c_X,c_Y)\;\overset{\alpha_Y\circ F(-)}{\underset{G(-)\circ\alpha_X}{\rightrightarrows}}\;\operatorname{Map}_{D}(F(c_X),G(c_Y))\right).$$

The equalizer includes a specified path between the two composites.

## Proof sketch

Mapping into the arrow infinity-category gives a homotopy pullback over the two endpoint mapping spaces. Pulling back this square along the mapping space in $C$ identifies the remaining square-homotopy datum with the displayed homotopy equalizer. The right mapping-space restriction is a Kan fibration, so the strict quasi-category construction computes this homotopy formula.

## Depends on

- [The lax equalizer of infinity-functors](lax-equalizer-infinity-category.md)

## Proof depends on

- [The inserter square is a homotopy pullback](lax-equalizer-homotopy-pullback.md)


## Expansion

- Construct the right-mapping-space comparison for the inserter and prove the arrow-endpoint restriction is a Kan fibration. Transfer that actual model pullback to the full derived mapping-space equalizer.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionII.1.5(ii), pp242–243, complete mapping-space pullback proof.
