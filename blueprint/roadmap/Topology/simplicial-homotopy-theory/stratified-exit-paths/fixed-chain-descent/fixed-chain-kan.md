# Kan lifting for fixed-label mapping spaces

Let $X\to P$ be conically stratified and write $S_X=\operatorname{Sing}_P(X)$. For every simplicial set $K\to N(P)$, the relative mapping simplicial set $\operatorname{Map}_{/N(P)}(K,S_X)$ is Kan. For an inclusion $L\hookrightarrow K$ over $N(P)$, restriction is a Kan fibration, a trivial Kan fibration if the inclusion is inner anodyne. In particular the fixed-chain spaces $D_X(\mathbf a)$ are Kan, and evaluating such a space at a vertex is a Kan fibration to the singular complex of the indicated stratum.

## Depends on

- [Fixed-chain exit simplex space](fixed-chain-space.md)
- [Kan complex](../../kan-complex.md)

## Proof

Use the Joyal–Kan model structure on simplicial sets over the given poset. Its cofibrations are monomorphisms. The actual projection $S_X\to N(P)$ is an inner fibration with Kan fibres, by the exit-path and stratum-fibre results. It is therefore fibrant by the simplicial fibrancy criterion. The simplicial tensor with a parameter is the ordinary product with that parameter, projected back to the given base from the first factor. Thus its mapping simplicial sets are the literal relative mapping objects in the statement. Apply the simplicial model category lifting axiom to the inclusion and the fibrant target. An inner anodyne inclusion over $N(P)$ is a Joyal trivial cofibration in the slice and remains trivial in the Joyal–Kan localization. At a vertex, use the literal stratum fibre. No identification of the Joyal–Kan model with the covariant model over $S_X$ is used.

## Proof depends on

- [The exit-path inner fibration](../exit-path-inner-fibration.md)
- [Fibres of the exit-path simplicial set](../exit-path-stratum-fibre.md)

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, §§2.1–2.2, Remark 2.4.1, Theorem 2.5.10 and Corollary 3.1.2, for this localization, its simplicial structure and the fibrancy of the actual stratified singular set.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Remark A.7.4, for the claimed Kan property on chains.
