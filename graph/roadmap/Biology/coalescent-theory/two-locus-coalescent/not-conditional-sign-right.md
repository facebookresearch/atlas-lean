# Not conditional Sign right

Let $N > 0$ and $w > 0$ be real numbers. Sample $m$ haploid gene copies from a population of $N$
haploid gene copies ($2D$ for $D$ diploid individuals). Their genealogy at a fixed locus is a
Kingman tree, in which one unit of time is $N$ generations. Given the tree, crossovers occur on its
branches independently, at rate $1$ per Morgan and generation. Fix $n \ge 3$ of the $m$ copies. For
a pair $i$ of them let $X_i = 1$ if the nearest crossover to the right of the locus, on the path
between the two copies in the tree, is at least $w$ Morgans away, and $X_i = 0$ otherwise. Let $R_i$
be the sum of $X_j - \mathbb{E} X_j$ over the other pairs $j$ of the $n$ copies.

The sign condition of Temple and Thompson for these right-sided indicators asks that
$\mathbb{E}[(X_i - \mathbb{E} X_i) R_i \mid R_i] \ge 0$ almost surely for every pair $i$. If
$N w > 1/(n - 1)$, it fails: for some pair $i$ this conditional expectation is negative with
positive probability.

The bound $1/(n - 1)$ and the failure above it for every $n \ge 4$ are derived here. The statement
does not cover the same condition for the whole stretch between the nearest crossovers on the left
and on the right of the locus.

## Remarks

The source's claims beyond the statement above. The sign condition is a hypothesis of the normal limit law that Temple and Thompson
prove for the centered and scaled sum of the $X_i$ (Section 3, Theorem 3.1), which the ATLAS page
*Asymptotic normality of the detectable IBD rate at a locus* states. They say in Section 3, without
a bound on $N w$, that the condition fails for $n = 3$, and refer to their Lemma A.6 (not read;
unverified). From a simulation in their Appendix A.2 (not read; unverified) they conclude in Section
3 that the condition probably holds for large $n$. The statement above rules this out for
$N w > 1/(n - 1)$, but it does not decide whether the sum has this limit.

## Sources

- S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*, Theoretical Population Biology (2025), Sections 2.1–2.3 (model and indicators) and Section 3 (condition 3 of Theorem 3.1), <https://doi.org/10.1016/j.tpb.2025.06.003>.
