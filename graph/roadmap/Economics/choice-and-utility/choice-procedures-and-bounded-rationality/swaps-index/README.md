# Swaps index

The swaps index measures how far choice data are from maximizing a single strict preference: for each candidate preference it counts, for every observed choice weighted by its frequency, the alternatives in the menu that the preference ranks above the chosen one, and it takes the minimum over preferences. The minimizers, the swaps preferences, serve as welfare preferences.

## Idea

Each inconsistent choice is charged by how many better alternatives were passed over, so inconsistency and welfare loss are measured in the same units. When the data come from a model in which, for each pair of alternatives, the better one is chosen at least as often as the worse one across the menus containing both, and strictly more often from the pair itself when that menu is observed, the true preference is a swaps preference, and the only one when every menu is observed. The proof swaps adjacent alternatives into the true order without raising the index.

## Statements

- [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md)
- [Random utility models are weakly P-monotone and tremble models are P-monotone](stochastic-choice-models-are-p-monotone.md)
- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)
- [Piecewise linear indices react to the mass of an inconsistency](piecewise-linear-indices-react-to-inconsistencies.md)
- [Seven axioms characterize the swaps index](axioms-characterize-the-swaps-index.md)
- [Four axioms characterize the general weighted indices](general-weighted-indices-are-characterized-by-four-axioms.md)
- [Six axioms characterize the nonneutral swaps indices](nonneutral-swaps-index-characterization.md)
- [Six axioms characterize the positional swaps indices](positional-swaps-index-characterization.md)
- [Five axioms characterize the Varian indices](varian-index-characterization.md)
- [Seven axioms characterize the Houtman–Maks index up to scale](houtman-maks-index-characterization.md)
- [Almost every collection has a unique swaps preference](swaps-preference-is-almost-surely-unique.md)
- [Computing a swaps preference is a linear ordering problem](swaps-preference-as-a-linear-ordering-problem.md)

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>.
