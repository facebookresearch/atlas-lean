# A satisfying, consistent specification is consistent with the requirements

Zave and Jackson observe that their two formal completion proofs, satisfaction and consistency, together show that specification, domain knowledge and requirements are mutually consistent. The point is that consistency of the requirements need not be checked separately once both proofs exist.

**Lemma.** Let $S$, $K$, $R$ be sets of properties over a set of behaviours $\mathcal{B}$, as in the satisfaction argument. If $S \cup K \models R$ and $S \cup K$ is consistent, then $S \cup K \cup R$ is consistent.

## Depends on

- [Requirements satisfaction argument (Zave–Jackson)](requirements-satisfaction-argument.md)

## Proof depends on

- [Requirements satisfaction argument (Zave–Jackson)](requirements-satisfaction-argument.md)

## Sources

- Pamela Zave and Michael Jackson, "Four Dark Corners of Requirements Engineering", *ACM Transactions on Software Engineering and Methodology* 6(1):1–30, January 1997, [source text](https://doi.org/10.1145/237432.237434): Section 6.3, "Completion", criterion (5) and the sentence following it (the proofs of satisfaction and of consistency together show that $S$, $K$ and $R$ are jointly consistent); read in the authors' preprint of 16 July 1996, p. 30, [source text](https://www.pamelazave.com/4dc.pdf).
