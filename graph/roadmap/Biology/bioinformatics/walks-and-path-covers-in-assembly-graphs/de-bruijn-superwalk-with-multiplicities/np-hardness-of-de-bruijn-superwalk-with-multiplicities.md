# NP-hardness of the de Bruijn superwalk with multiplicities problem

Given a de Bruijn graph of order $k$ over an alphabet $\Sigma$, a multiplicity $m(e) \in \mathbb{Z}_{\ge 0}$ for every edge $e$, and a set of walks (the reads), the **de Bruijn Superwalk with Multiplicities** (DBSM) problem asks whether there is a walk that traverses every edge $e$ exactly $m(e)$ times and contains every read as a subwalk. The alphabet is $\{0, \dots, \sigma-1\}$ with $\sigma = |\Sigma|$; the vertices are the $k$-mers and the edges the $(k+1)$-mers, numbered $0, \dots, \sigma^{k+1}-1$ least-significant-digit first in base $\sigma$, with each multiplicity written in unary. A walk is recorded by the string $S$ it spells, of length at least $k$, whose consecutive $(k+1)$-mer windows are the traversed edges; a read, itself a walk of length at least $k$, is contained as a subwalk exactly when it is a substring of $S$. Instances are decoded from bitstrings with the canonical bitstring encoding; undecodable bitstrings, and bitstrings decoding to malformed instances, are no-instances.

**Theorem.** DBSM is NP-hard for every fixed $|\Sigma| \ge 2$ and every positive integer $k$ (Kapun and Tsarev 2013, Theorem 2). NP-hard means every decision problem in NP has a polynomial-time many-one reduction to the problem.

## Remarks

The source's claims beyond the statement above. Kapun and Tsarev (2013), Conclusion: together with [4], their results show that every known model of genome assembly is NP-hard; yet both the de Bruijn Shortest Superwalk problem and the de Bruijn Superwalk with Multiplicities problem have a special case, where the subwalks consist of single edges, that can be solved in polynomial time. Reference [4] there is P. Medvedev, K. Georgiou, G. Myers and M. Brudno, Computability of Models for Sequence Assembly, Algorithms in Bioinformatics, 7th International Workshop, WABI 2007, LNCS, pp. 289–301.

## Sources

- E. Kapun and F. Tsarev, *De Bruijn superwalk with multiplicities problem is NP-hard*, BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. <https://doi.org/10.1186/1471-2105-14-S5-S7> (PMCID: PMC3622630)
