# Removing an alternative preserves counterexamples to Arrow's theorem

Let $n \ge 2$ and $m \ge 3$. Call a social welfare function for a finite set $N$ of voters and a finite set $O$ of alternatives a map from profiles of strict linear orders on $O$ (one per voter) to strict linear orders on $O$. If there is a social welfare function for $n$ voters and $m + 1$ alternatives that is unanimous (Pareto), independent of irrelevant alternatives and not dictatorial, then there is a social welfare function for the same $n$ voters and $m$ alternatives with the same three properties.

The source shows more: one such function is the restriction to $O \setminus \{a\}$ for a suitable alternative $a$: extend each voter's order on $O \setminus \{a\}$ to $O$ by inserting $a$ in the source's prescribed way, apply the given function, and delete $a$ from the social order.

## Depends on

- [Social welfare function](../../arrow-s-impossibility-theorem/social-welfare-function.md)
- [Pareto condition](../../arrow-s-impossibility-theorem/is-pareto.md)
- [Independence of irrelevant alternatives](../../arrow-s-impossibility-theorem/is-iia.md)
- [Dictatorial social welfare function](../../arrow-s-impossibility-theorem/is-dictatorial.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Lemma 1 checks unanimity and independence of the restricted function directly and chooses the deleted alternative so that no dictator appears.

## Sources

- F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems", *Proceedings of the 23rd AAAI Conference on Artificial Intelligence* (AAAI 2008), the version read here; journal version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems", *Artificial Intelligence* (2009), <https://doi.org/10.1016/j.artint.2009.02.005>. Lemma 1 and its proof in the AAAI 2008 paper.
