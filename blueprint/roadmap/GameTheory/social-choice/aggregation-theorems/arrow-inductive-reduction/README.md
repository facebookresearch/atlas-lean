# Inductive reduction of Arrow's theorem

A unanimous, independent and non-dictatorial social welfare function for $n \ge 2$ voters and $m + 1 \ge 4$ alternatives can be restricted to one for $n$ voters and $m$ alternatives, and one for $n + 1$ voters can be turned into one for $n$ voters; so a counterexample to Arrow's theorem would give one for two voters and three alternatives, a finite case a computer can check.

## Idea

Tang and Lin observe that [Arrow's impossibility theorem](../../arrow-s-impossibility-theorem/README.md) follows by induction from a single finite base case. Deleting a well-chosen alternative, or merging two voters by letting one copy the other, keeps unanimity and independence of irrelevant alternatives and, for a suitable choice, non-dictatorship. Iterating reduces every case to two voters and three alternatives, which they verify by computer; the same scheme reproves the Muller–Satterthwaite and Sen theorems.

## Statements

- [Removing an alternative preserves counterexamples to Arrow's theorem](removing-an-alternative-preserves-arrow-counterexamples.md)
- [Merging two voters preserves counterexamples to Arrow's theorem](merging-voters-preserves-arrow-counterexamples.md): the step on the number of voters

## Sources

- F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems", *Proceedings of the 23rd AAAI Conference on Artificial Intelligence* (AAAI 2008), the version read here; journal version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems", *Artificial Intelligence* (2009), <https://doi.org/10.1016/j.artint.2009.02.005>.
