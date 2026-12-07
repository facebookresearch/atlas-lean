# Lower bound on Pr[X ≥ Y] for i.i.d. variables

This page concerns two independent random variables with the same distribution on a set of $w$ values. It asks how likely it is that the first is at least as large as the second. This is the probabilistic step in the density lower bound for forward schemes.

Fix $w \ge 1$. Here $\Pr$ denotes probability, and i.i.d. means independent and identically distributed.

**Lemma.** If $X, Y$ are independent, identically distributed random variables with values in $\{0, \dots, w-1\}$, then $\Pr[X \ge Y] \ge \tfrac12 + \tfrac{1}{2w}$.

## Expansion

The lemma follows from $\Pr[X > Y] = \Pr[X < Y]$ and $\Pr[X = Y] = \sum_j p_j^2 \ge 1/w$ by Cauchy–Schwarz, where $p_j = \Pr[X = j]$ for $j \in \{0, \dots, w-1\}$.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", Bioinformatics 34(13) (2018) i13–i22, Section 3.3, Lemma 2, <https://doi.org/10.1093/bioinformatics/bty258>, PMCID PMC6037127.
