# Expected richness lost when a sample is reduced

Fix a community with $k\ge1$ possible species and probabilities $p_i>0$ summing to one. The observation unit is one individual at a single survey occasion. Model its species label as a draw from $p$, independently for each of $n$ individuals. For a sample of size $r$, let $S(r)$ count the different labels present: it is $k$ minus the [number of species seen zero times](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/freq-of-freq.md).

**Expected loss.** For integers $0\le m\le n$, retain $n-m$ individuals uniformly without replacement from the $n$ labeled individuals, independently of their species labels. Taking expectation over both the original sample and the choice of retained individuals gives

$$
\mathbb E[S(n)-S(n-m)]
=\sum_{i=1}^k \bigl(1-(1-p_i)^m\bigr)(1-p_i)^{n-m}.
$$

The retained labels have the same joint distribution as the first $n-m$ independent draws. A species contributes to the loss if it is absent from those draws but present in the other $m$. The sum is zero for $m=0$. For $m=n$ the retained sample is empty, so the loss is the original richness. A factor raised to the zeroth power is one, including when $p_i=1$.

This is not a formula conditional on observed species counts. With two equally likely species, $n=2$ and $m=1$, the expected loss is $1/2$. After observing two distinct labels the conditional loss is one; after observing two identical labels it is zero.

## Depends on

- [Frequencies of frequencies](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/freq-of-freq.md), for the number of unrepresented species.
- [Independent-label sample probabilities](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/sample-prob.md) and [finite-sample expectation](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/expect.md).

## Proof depends on

- [Independent-label sample probabilities](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/sample-prob.md), for the probability of missing a given label in a block of draws.
- [Frequencies of frequencies](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/freq-of-freq.md) and [finite-sample expectation](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/expect.md), for summing the loss indicators.

## Sources

- H. Shimadzu, [“On species richness and rarefaction: size- and coverage-based techniques quantify different characteristics of richness change in biodiversity”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018), 1363–1381: Definition 2 and equation (2) (richness in a pooled sample), “The distribution of observed abundances,” equation (3) (fixed-total multinomial law), and Proposition 1, equation (10) (expected rarefaction loss).
