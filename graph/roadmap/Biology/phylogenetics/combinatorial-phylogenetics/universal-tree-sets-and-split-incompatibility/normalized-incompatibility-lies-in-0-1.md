# Normalized incompatibility lies in (0, 1]

**Setting.** Let $X$ be a set of $n \ge 2$ taxa and let $S$ be a split system on $X$: a set of splits $A|X\setminus A$ with both sides nonempty, possibly empty. Let $k(S)$ be the least number of binary phylogenetic $X$-trees that together display every split of $S$, where, following the source, a tree set has size $k \ge 1$, so the empty system needs one tree. With $U(n)$ the [universal incompatibility](universal-incompatibility.md), the *normalized incompatibility* of $S$ is $k(S)/U(n)$.

**Proposition.** The normalized incompatibility of $S$ lies in $(0, 1]$.

## Expansion

It is positive because $k(S) \ge 1$, and at most $1$ because a universal tree set displays every split of $X$, in particular those of $S$. It compares the incompatibility of split networks built on different numbers of taxa.

## Sources

- Michael Hendriksen, Nils Kapust, "On the comparison of incompatibility of split systems across different numbers of taxa", *Bulletin of Mathematical Biology* 83 (2021), 78, <https://doi.org/10.1007/s11538-021-00911-6>; numbering of arXiv:2004.00062 (2020), the same in both: Sections 2 and 5 define the incompatibility $\kappa(N)$ and the normalized incompatibility $\mathrm{Norm}(N) = \kappa(N)/U(|N|)$; the bound follows from them, since $\kappa \ge 1$ (Section 2) and $\kappa \le U(n)$, <https://doi.org/10.48550/arXiv.2004.00062>.
