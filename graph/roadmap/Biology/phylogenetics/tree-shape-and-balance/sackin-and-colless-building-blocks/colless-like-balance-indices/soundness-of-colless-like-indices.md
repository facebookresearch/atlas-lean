# Soundness criterion for Colless-like indices

Let $\mathcal T^*$, the [$f$-size](f-size-of-a-rooted-tree.md) $\delta_f$, a [dissimilarity](dissimilarity-of-a-finite-sequence.md) $D$ and the [Colless-like index](colless-like-balance-index.md) $C_{D,f}$, with fully symmetric trees and soundness, be as on their pages.

$C_{D,f}$ is sound if and only if $\delta_f(T_1) \ne \delta_f(T_2)$ for every pair of non-isomorphic fully symmetric trees $T_1, T_2$.

## Remarks

The source's claims beyond the statement above. If $D$ costs $O(k)$ on $k$ values and each $f(k)$ costs $O(k)$, then $C_{D,f}(T)$ is computable in $O(n)$ time for $T$ with $n$ leaves.

## Depends on

- [The f-size of a rooted tree](f-size-of-a-rooted-tree.md)
- [Dissimilarity of a finite sequence](dissimilarity-of-a-finite-sequence.md)
- [Colless-like balance index](colless-like-balance-index.md)

## Proof depends on

None.

## Expansion

If two different fully symmetric trees had equal $f$-size, joining them under a common root gives a non-symmetric tree with balance value $0$ at the root and $0$ elsewhere; conversely, if all fully symmetric trees have distinct $f$-sizes, induction from the leaves shows that a zero index forces equal child shapes at each node. Naive choices fail: with the leaf count as size, a node whose children are the star with four leaves and $FS_{2,2}$ can have zero dissimilarity.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
