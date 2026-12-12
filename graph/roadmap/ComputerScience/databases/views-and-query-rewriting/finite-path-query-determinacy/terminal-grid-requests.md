# The terminal grid has no good or ugly requests

For every positive integer $m$, no language in $\mathcal Q_{\rm good}$ or $\mathcal Q_{\rm ugly}$ generates a request in the terminal grid $G_m^+$ of the grid-to-query construction. In other words, for each of these view languages the two opposed color constraints hold. The assertion does not include $\mathcal Q_{\rm bad}$.

## Depends on

- [The two red–green grid structures](grid-gadgets.md)
- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [Red and green copies of a path query](red-green-requests.md)

## Proof depends on

None.

## Expansion

The source poses the verification as an exercise. The path queries for the good and ugly languages must be checked on the terminal grid; the forbidden-shade languages are handled separately in the finite counterexample.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Exercise 12.6, p. 15:15, invoked in the proof of Lemma 5.7(i), p. 15:17.
