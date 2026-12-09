# Expected richness lost when a sample is reduced

Fix a community with $k\ge1$ possible species and probabilities $p_i>0$ summing to one. The observation unit is one individual at a single survey occasion. Model its species label as a draw from $p$, independently for each of $n$ individuals. For a sample of $r$ such individuals, let $S(r)$ count the [distinct labels](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/retained-alleles.md) present. Its expectation is the [expected richness](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness.md) of $r$ independent draws from $p$, with the species as the labels.

**Expected loss.** For integers $0\le m\le n$, retain $n-m$ individuals uniformly without replacement from the $n$ labeled individuals, independently of their species labels, and let $S(n-m)$ here count the distinct labels among the retained individuals. Taking expectation over both the original sample and the choice of retained individuals gives

$$
\mathbb E[S(n)-S(n-m)]
=\sum_{i=1}^k \bigl(1-(1-p_i)^m\bigr)(1-p_i)^{n-m}.
$$

The sum is zero for $m=0$. For $m=n$ the retained sample is empty, so the loss is the original richness. A factor raised to the zeroth power is one, including when $p_i=1$.

## Expansion

This is a derived proof, not part of the statement. The retained individuals are chosen independently of the labels, and the labels are independent and identically distributed, so given which individuals are retained, their $n-m$ labels are independent draws from $p$. The [expected richness formula](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness-eq.md) at $r=n-m$ and at $r=n$ then gives

$$
\mathbb E[S(n)-S(n-m)]=\sum_{i=1}^k\bigl((1-p_i)^{n-m}-(1-p_i)^n\bigr),
$$

and each term equals $\bigl(1-(1-p_i)^m\bigr)(1-p_i)^{n-m}$. The source proves Proposition 1 the same way: it evaluates equation (6) at $j=0$ for samples of $n$ and of $n-m$ individuals.

Statement prerequisites:

- [Alleles retained in a founder sample](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/retained-alleles.md), for the set of distinct labels in a sample.
- [Expected allelic richness of a founder sample](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness.md), for the expected number of distinct labels among $r$ independent draws.

Proof prerequisites:

- [Expected allelic richness under founder sampling](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness-eq.md), which gives $\mathbb E[S(r)]=\sum_{i=1}^k\bigl(1-(1-p_i)^r\bigr)$ for $r$ independent draws, including $r=0$.

## Sources

- H. Shimadzu, [“On species richness and rarefaction: size- and coverage-based techniques quantify different characteristics of richness change in biodiversity”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018), 1363–1381: Section 2, Definition 2 and equation (2), p. 1365 (richness of a pooled sample); Section 3.2, equation (3), pp. 1366–1367 (fixed-total multinomial law); Section 3.4, equations (5) and (6), p. 1368 (expected richness of a pooled sample); Section 4, “Size-based rarefaction,” p. 1369 (a rarefied sample is a simple random subsample of $n-m$ of the $n$ individuals); Proposition 1, equation (10) and its proof, p. 1370 (expected rarefaction loss).
