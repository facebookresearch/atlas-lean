# Bounded sets in strict LF spaces lie in a stage

For a strict LF presentation E=ind_n E_n, a subset B⊆E is bounded if and only if it is contained in one E_n and is bounded in that stage.

## Proof sketch

If B escaped every stage, select increasing stages and points x_n∈B that enter strictly after stage n. Extend compatible disk neighborhoods while excluding x_n/n. Their union is a zero-neighborhood whose every scalar multiple misses some point of B, contradicting boundedness. Once B lies in a stage, the embedding identifies its boundedness.

## Depends on

- [Strict LF spaces](strict-lf-space.md)
- [Von Neumann bounded subsets](../foundations/von-neumann-bounded-set.md)

## Proof depends on

- [Extend convex neighborhoods from a closed subspace](convex-neighborhood-extension.md)
- [Stages embed in a strict LF space](strict-lf-stage-embeddings.md)

## Sources

- Jean Dieudonné and Laurent Schwartz, La dualité dans les espaces (F) et (LF), Annales de l’Institut Fourier 1 (1949), 61–101 — [source edition](https://www.numdam.org/item/AIF_1949__1__61_0.pdf), Proposition4, p.70, complete exclusion-neighborhood proof.
