# Expected richness lost when a sample is reduced

Fix a community with $k\ge1$ possible species and probabilities $p_i>0$ summing to one. The observation unit is one individual at a single survey occasion. Model its species label as a draw from $p$, independently for each of $n$ individuals. For a sample of size $r$, let $S(r)$ count the [distinct labels](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/retained-alleles.md) present. Its expectation is the [expected richness](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness.md) of $r$ independent draws from $p$, with the species as the labels.

**Expected loss.** For integers $0\le m\le n$, retain $n-m$ individuals uniformly without replacement from the $n$ labeled individuals, independently of their species labels. Taking expectation over both the original sample and the choice of retained individuals gives

$$
\mathbb E[S(n)-S(n-m)]
=\sum_{i=1}^k \bigl(1-(1-p_i)^m\bigr)(1-p_i)^{n-m}.
$$

The retained labels have the same joint distribution as the first $n-m$ independent draws. A species contributes to the loss if it is absent from those draws but present in the other $m$. The sum is zero for $m=0$. For $m=n$ the retained sample is empty, so the loss is the original richness. A factor raised to the zeroth power is one, including when $p_i=1$.

This is not a formula conditional on observed species counts. With two equally likely species, $n=2$ and $m=1$, the expected loss is $1/2$. After observing two distinct labels the conditional loss is one; after observing two identical labels it is zero.

## Depends on

- [Alleles retained in a founder sample](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/retained-alleles.md), for the set of distinct labels in a sample.
- [Expected allelic richness of a founder sample](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness.md), for the expected number of distinct labels among $r$ independent draws.

## Proof depends on

- [Expected allelic richness under founder sampling](../../../../population-genetics/allelic-diversity-and-sampling-formulas/founder-sampling-and-allelic-richness/expected-richness-eq.md), which gives $\mathbb E[S(r)]=\sum_{i=1}^k\bigl(1-(1-p_i)^r\bigr)$ for every $r$. The loss is its value at $r=n$ minus its value at $r=n-m$, because the retained labels have the law of $n-m$ independent draws.

## Sources

- H. Shimadzu, [“On species richness and rarefaction: size- and coverage-based techniques quantify different characteristics of richness change in biodiversity”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018), 1363–1381: Definition 2 and equation (2) (richness in a pooled sample), “The distribution of observed abundances,” equation (3) (fixed-total multinomial law), “Rarefaction techniques,” the paragraph just before Proposition 1 (a rarefied sample is a simple random subsample of $n-m$ of the $n$ individuals), and Proposition 1, equation (10) (expected rarefaction loss).
