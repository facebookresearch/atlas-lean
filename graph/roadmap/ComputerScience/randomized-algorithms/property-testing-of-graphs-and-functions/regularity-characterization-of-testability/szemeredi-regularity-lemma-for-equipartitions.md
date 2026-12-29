# Szemerédi's regularity lemma for equipartitions

For every integer $m \ge 1$ and every $\gamma > 0$ there is an integer $T = T(m, \gamma)$ with the following property. Let $G$ be a finite simple graph with $n \ge T$ vertices and let $\mathcal A$ be an equipartition of its vertex set of order at most $m$. Then $\mathcal A$ has a refinement $\mathcal B$ that is a $\gamma$-regular equipartition of order $k$ with $m \le k \le T$.

Taking for $\mathcal A$ the equipartition of order $1$ gives the special case: every graph with at least $T(m, \gamma)$ vertices has a $\gamma$-regular equipartition whose order lies between $m$ and $T(m, \gamma)$.

## Depends on

- [Regular pairs and regular equipartitions](regular-pairs-and-regular-equipartitions.md): $\gamma$-regular equipartitions, their order and refinements.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The constants of the lemma depend on $\gamma$ as a tower of exponentials, a fact the source attributes to Gowers (Section 2.2, the paragraph after Theorem 2).

## Background

- [Weak regularity lemma (Frieze–Kannan)](../../../../GraphTheory/random-graphs/graph-limits/exists-cut-norm-sub-partition-average-le.md): a weaker regularity statement in the cut-norm setting.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Lemma 2.3, both parts, which that paper attributes to Szemerédi. The requirement $m \ge 1$ is this page's reading.
- E. Szemerédi, "Regular partitions of graphs", in *Problèmes combinatoires et théorie des graphes* (Proc. Colloque Inter. CNRS, J.-C. Bermond, J.-C. Fournier, M. Las Vergnas and D. Sotteau, eds.), 1978, pp. 399–401 (not read; unverified).
- W. T. Gowers, "Lower bounds of tower type for Szemerédi's uniformity lemma", *Geometric and Functional Analysis* 7(2):322–337, 1997, <https://doi.org/10.1007/PL00001621> (not read; unverified).
