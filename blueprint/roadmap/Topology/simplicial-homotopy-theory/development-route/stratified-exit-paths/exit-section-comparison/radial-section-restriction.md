# Sections on a radial neighbourhood restrict to the vertex

Let $V_g$ be a radial conical neighbourhood in a poset-stratified space $X$, with vertex section $Z$ and its inclusion $\operatorname{Sing}(Z)\to S_X=\operatorname{Sing}_P(X)$. For any left fibration $M\to S_X$, the literal restriction

$$\operatorname{Map}_{/S_X}(\operatorname{Sing}_P(V_g),M)\longrightarrow\operatorname{Map}_{/S_X}(\operatorname{Sing}(Z),M)$$

is a trivial Kan fibration, in particular an equivalence of spaces. It is natural in $M$; no compactness condition on $Z$ or $Y$ is needed for this statement with a supplied $V_g$.

## Depends on

- [Section spaces of a left fibration on exit-path simplices](exit-section-spaces.md)
- [Mapping Over Map](../../../../not-yet-classified/simplicial-covariant-models/mapping-over-map.md)
- [Radial neighbourhoods of a cone vertex section](../constructible-sheaf-inputs/radial-cone-neighbourhoods.md)

## Proof

Write $L=\operatorname{Sing}(Z)$ and $K=\operatorname{Sing}_P(V_g)$. The comparison of exponentials $M^K\to M^L\times_{S_X^L}S_X^K$ is a trivial Kan fibration by left anodyneness of $L\hookrightarrow K$. Pull it back by the map from $\operatorname{Map}_{/S_X}(L,M)$ to that target which pairs a section on $L$ with the specified structure map $K\to S_X$. Its pullback is exactly the displayed restriction of section simplicial sets. This argument uses an underlying left anodyne inclusion over the specified base; it does not require the homotopy that proves it left anodyne to be constant over the base.

## Proof depends on

- [The cone vertex inclusion is left anodyne](radial-vertex-left-anodyne.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, proof of Lemma A.9.9, for the radial restriction on the actual section objects.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Corollary 2.1.2.9, for the trivial Kan fibration of exponentials, which is stable under this pullback.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Corollary 2.1.2.7 and Proposition 2.1.2.11 for the left anodyne input, used with Corollary 2.1.2.9 on the actual relative mapping object, not on a model of the sheaf inverse image.
