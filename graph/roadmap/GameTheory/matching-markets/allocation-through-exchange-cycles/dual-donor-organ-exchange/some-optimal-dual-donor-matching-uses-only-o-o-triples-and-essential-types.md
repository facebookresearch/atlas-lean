# Some optimal dual-donor matching uses only O–O triples and essential types

Let $\bar K \ge 2$, and let the [dual-donor exchange pool](dual-donor-exchange-pools-and-exchanges.md) $E$ satisfy the [long-run assumption](dual-donor-matchings-and-the-long-run-assumption.md). Then some matching that is optimal for exchanges of size at most $\bar K$ involves only triples of types $O - O - A$ and $O - O - B$ and of the six essential types.

## Depends on

- [Dual-donor matchings and the long-run assumption](dual-donor-matchings-and-the-long-run-assumption.md)

## Proof depends on

- [Triples that can take part in dual-donor exchanges of any size](triples-that-can-take-part-in-dual-donor-exchanges-of-any-size.md): only types $O - Y - A$, $O - Y - B$, $A - Y - B$ and $B - Y - A$ with $Y \in \{O, A, B\}$ take part in exchanges.

Take an optimal matching $\mu$ for exchanges of size at most $\bar K$; one exists, since there are finitely many matchings. Suppose a triple $i$ of type $O - A - A$ or $O - A - B$ takes part in an exchange of $\mu$. By the long-run assumption some triple $j$ of type $O - O - A$ takes part in no exchange of $\mu$. Put $j$ in the place of $i$: $j$'s patient receives the two organs $i$'s patient received, which come from donors of type $O$ since only they can give to an $O$ patient. $j$'s donor of type $A$ gives to the patient who received from an $A$ donor of $i$, and $j$'s donor of type $O$ gives to the patient who received from $i$'s other donor, of type $A$ or $B$; a donor of type $O$ can give to any patient. Every other donation stays as it was. The result is a matching with exchanges of the same sizes and the same number of transplants, so it is again optimal, and it has one fewer matched triple of type $O - A - A$ or $O - A - B$. A matched triple of type $O - B - B$ is replaced by an unmatched $O - O - B$ triple in the same way. The long-run assumption applies to each new matching, so repeating this ends with an optimal matching in which every matched triple with an $O$ patient is of type $O - O - A$ or $O - O - B$. By the listed types, its other matched triples are of the six essential types.

## Sources

- Haluk Ergin, Tayfun Sönmez and M. Utku Ünver, "Dual-donor organ exchange", Econometrica 85 (2017), 1645–1671, Lemma 3 and the argument before it (Section 6); read in the copy of the published article posted on the third author's publications page. <https://doi.org/10.3982/ECTA13971>
