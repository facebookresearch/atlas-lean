# Colless-like indices on bifurcating trees reduce to the Colless index

Let $C_{D,f}$ be the [Colless-like balance index](colless-like-balance-index.md).

On bifurcating trees these indices reduce to the classical Colless index $C(T) = \sum_v |\kappa(v_1) - \kappa(v_2)|$ (with $\kappa$ the number of descendant leaves): $C_{\mathrm{MDM},f} = \frac{f(0)+f(2)}{2}\, C$, $C_{\mathrm{sd},f} = \frac{f(0)+f(2)}{\sqrt 2}\, C$ and $C_{\mathrm{var},f} = \frac{(f(0)+f(2))^2}{2}\, C^{(2)}$, where $C^{(2)}$ sums squared differences.

## Depends on

- [Colless-like balance index](colless-like-balance-index.md)
- [Colless index](../../tree-balance-indices/colless-index.md)

## Proof depends on

- The library theorem `Domains.Biology.Phylogenetics.CollessLikeIndices.collessLike_ofPlaneTree` in `library/Domains/Biology/Phylogenetics/CollessLikeIndices.lean`, for the three formulas, with $f(0) + f(2) \ge 0$ (not a relink of this page)
- [Dissimilarity of a finite sequence](dissimilarity-of-a-finite-sequence.md), for the formulas of MDM, sd and var with two entries

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
