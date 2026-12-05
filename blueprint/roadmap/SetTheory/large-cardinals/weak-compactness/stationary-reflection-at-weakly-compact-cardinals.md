# Stationary reflection at a weakly compact cardinal

Let $\kappa$ be a [weakly compact cardinal](../is-weakly-compact.md) and let $S$ be a [stationary](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/is-stationary.md) subset of $\kappa$. Then there is a regular uncountable cardinal $\lambda < \kappa$ such that $S \cap \lambda$ is stationary in $\lambda$.

Monk's Lemma 26.10 gives a regular $\lambda$. Applied to $S \cap [\omega, \kappa)$, which is stationary because $[\omega, \kappa)$ is a club and which misses $\omega$, it gives an uncountable $\lambda$, and $S \cap \lambda$ contains the stationary set $S \cap [\omega, \kappa) \cap \lambda$. Monk's proof argues by contradiction. Intersecting with the club of infinite cardinals below $\kappa$, one may assume that $S$ consists of infinite cardinals, so that $S \cap \omega = \emptyset$ and any $\lambda$ with $S \cap \lambda$ stationary is uncountable; enumerate $S$ increasingly as $\langle \lambda_\xi : \xi < \kappa \rangle$. If $S \cap \lambda$ is nonstationary for every regular $\lambda < \kappa$, then for every $\xi$ there is a one-to-one regressive function on $S \cap \lambda_\xi$. These functions, as one-to-one members of $\prod_{\eta < \xi} \lambda_\eta$, form a tree of height $\kappa$ with levels of size less than $\kappa$; a branch of size $\kappa$, given by the tree property, is a one-to-one regressive function on $S$, which Fodor's lemma excludes.

## Depends on

- [Weakly compact cardinal](../is-weakly-compact.md)
- [Stationary set](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/is-stationary.md)

## Proof depends on

- [Characterizations of weakly compact cardinals](characterizations-of-weakly-compact-cardinals.md), for inaccessibility and the tree property
- [Fodor's pressing-down lemma](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/fodor-pressing-down-lemma.md)

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 26, Lemma 26.9 and Lemma 26.10 with its proof.
