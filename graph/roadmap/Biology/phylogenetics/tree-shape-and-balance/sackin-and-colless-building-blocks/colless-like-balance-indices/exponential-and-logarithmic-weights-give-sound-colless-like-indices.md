# Exponential and logarithmic weights give sound Colless-like indices

Let $C_{D,f}$ be the [Colless-like balance index](colless-like-balance-index.md) for a dissimilarity $D$ and a weight $f$.

For $f(n) = e^n$ and for $f(n) = \ln(n + e)$, $C_{D,f}$ is sound for every dissimilarity $D$.

## Depends on

- [Colless-like balance index](colless-like-balance-index.md)

## Proof depends on

- [Hermite–Lindemann theorem](../../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/hermite-lindemann.md)
- [Soundness criterion for Colless-like indices](soundness-of-colless-like-indices.md)
- The library theorems `Domains.Biology.Phylogenetics.CollessLikeIndices.isSound_exp` and `Domains.Biology.Phylogenetics.CollessLikeIndices.isSound_log` in `library/Domains/Biology/Phylogenetics/CollessLikeIndices.lean`, which supply the step that the $f$-size of a fully symmetric tree determines the sequence of its levels (not a relink of this page)

## Expansion

For $e^n$ and $\ln(n+e)$ the $f$-size of a fully symmetric tree $FS_{n_1,\dots,n_k}$ (root degree $n_1$, then $n_2$, ...) determines the sequence $(n_1, \dots, n_k)$, because $e$ is transcendental (Hermite–Lindemann): for $f(n) = e^n$ the $f$-size is $P(e)$ for a polynomial $P$ with non-negative integer coefficients, and for $f(n) = \ln(n+e)$ it is $\ln Q(e)$ for a product $Q$ of linear factors $x + n$; distinct polynomials with integer coefficients take distinct values at a transcendental number. That $P$, respectively $Q$, determines the ordered sequence $(n_1, \dots, n_k)$ is a separate injectivity step, which the library proofs named under Proof depends on supply.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
