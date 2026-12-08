# Only A–B triples can take part in two-way dual-donor exchanges

In any dual-donor exchange pool, every triple that takes part in a two-way exchange is of type $A - Y - B$ or $B - Y - A$ for some $Y \in \{O, A, B\}$. So each two-way exchange involves one patient of blood type $A$ and one of blood type $B$.

## Depends on

- [Dual-donor exchange pools and exchanges](dual-donor-exchange-pools-and-exchanges.md)

## Proof depends on

None beyond the statement prerequisites.

- There is no patient of type $AB$ in a pool, since every donor can give to her. So a donor of type $AB$, who can give only to an $AB$ patient, cannot take part.
- Suppose a triple $X - Y - Z$ takes part in a two-way exchange with a triple whose patient has type $O$. If the donor of type $Y$ goes to the $O$ patient, then $Y = O$; otherwise he gives to the patient of type $X$. Either way $Y \trianglerighteq X$, and likewise $Z \trianglerighteq X$, so $X - Y - Z$ is compatible, a contradiction. Hence no triple with an $O$ patient takes part in a two-way exchange.
- So patients have types in $\{A, B\}$ and donors types in $\{O, A, B\}$. An incompatible $A$-patient triple must then have a donor of type $B$, and an incompatible $B$-patient triple a donor of type $A$. This leaves the listed types. Finally, an $A$ patient's triple brings a donor of type $B$, who must give to a $B$ patient, and a $B$ patient's triple a donor of type $A$, who must give to an $A$ patient; so each two-way exchange involves one patient of each type.

## Sources

- Haluk Ergin, Tayfun Sönmez and M. Utku Ünver, "Dual-donor organ exchange", Econometrica 85 (2017), 1645–1671, Lemma 1 (Section 5) and its proof (Appendix A); read in the copy of the published article posted on the third author's publications page. <https://doi.org/10.3982/ECTA13971>
