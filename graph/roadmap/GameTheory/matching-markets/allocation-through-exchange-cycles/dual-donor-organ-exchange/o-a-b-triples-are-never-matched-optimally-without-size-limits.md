# O–A–B triples are never matched in an optimal dual-donor matching without size limits

Let the [dual-donor exchange pool](dual-donor-exchange-pools-and-exchanges.md) $E$ satisfy the [long-run assumption](dual-donor-matchings-and-the-long-run-assumption.md). Then no triple of type $O - A - B$ takes part in an optimal matching, with no bound on exchange sizes.

The source states this also for the types $O - A - A$ and $O - B - B$; this page states the case $O - A - B$.

## Depends on

- [Dual-donor matchings and the long-run assumption](dual-donor-matchings-and-the-long-run-assumption.md)

## Proof depends on

None beyond the statement prerequisites.

Suppose an optimal matching $\mu$ matches a triple $i$ of type $O - A - B$. By the long-run assumption there are a triple $j$ of type $O - O - A$ and a triple $k$ of type $O - O - B$ that are unmatched in $\mu$. Replace $i$ by $j$ and $k$: the patient who received from $i$'s $A$ donor now receives from $j$'s $A$ donor, and the patient who received from $i$'s $B$ donor now receives from $k$'s $B$ donor. The two $O$ donors that gave to $i$'s patient now give one each to the patients of $j$ and $k$, and the $O$ donors of $j$ and $k$ give to their own patients. Every other donation stays as it was. Each patient still receives two compatible organs, so this is a matching, with no size bound to respect, and it matches one triple more than $\mu$. This contradicts the optimality of $\mu$.

## Sources

- Haluk Ergin, Tayfun Sönmez and M. Utku Ünver, "Dual-donor organ exchange", Econometrica 85 (2017), 1645–1671, Lemma 5 (Section 6.2) and its proof (Appendix A); read in the copy of the published article posted on the third author's publications page. <https://doi.org/10.3982/ECTA13971>
