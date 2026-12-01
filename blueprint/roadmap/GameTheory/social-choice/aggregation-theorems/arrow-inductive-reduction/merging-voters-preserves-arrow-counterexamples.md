# Merging two voters preserves counterexamples to Arrow's theorem

Let $n \ge 2$ and $m \ge 3$. If there is a social welfare function for $n + 1$ voters and $m$ alternatives (a map from profiles of strict linear orders to strict linear orders) that is unanimous (Pareto), independent of irrelevant alternatives and not dictatorial, then there is a social welfare function for $n$ voters and the same $m$ alternatives with the same three properties.

In the source's proof the new function is $W_{i,j}$, obtained by deleting voter $i$ and letting voter $i$'s order equal voter $j$'s, for a suitable pair $i \ne j$.

## Depends on

- [Social welfare function](../../arrow-s-impossibility-theorem/social-welfare-function.md)
- [Pareto condition](../../arrow-s-impossibility-theorem/is-pareto.md)
- [Independence of irrelevant alternatives](../../arrow-s-impossibility-theorem/is-iia.md)
- [Dictatorial social welfare function](../../arrow-s-impossibility-theorem/is-dictatorial.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Lemma 2 checks the three conditions directly for the merged function and a suitable pair of voters.

## Sources

- F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems", *Proceedings of the 23rd AAAI Conference on Artificial Intelligence* (AAAI 2008), the version read here; journal version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems", *Artificial Intelligence* (2009), <https://doi.org/10.1016/j.artint.2009.02.005>. Lemma 2 and its proof in the AAAI 2008 paper.
