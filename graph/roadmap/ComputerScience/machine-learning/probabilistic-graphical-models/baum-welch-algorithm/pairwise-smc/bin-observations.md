# PSMC observations from a diploid consensus

For the pairwise sequentially Markovian coalescent (PSMC), divide the
filtered diploid consensus into disjoint bins of 100 bases. Let $c$ be the
number of bases with a retained call in a bin and let $h$ of those calls
be heterozygous (the two copies differ), so $0\le h\le c\le 100$.
The observation supplied to the hidden Markov model is

$$
x(c,h)=
\begin{cases}
\mathtt{.} & c\le 10,\\
1 & c>10,\ h\ge 1,\\
0 & c>10,\ h=0.
\end{cases}
$$

The dot denotes missing data. Its emission weight is $1$ for every hidden
state, not a third probability to add to the binary emission law.

## Depends on

- [Hidden Markov model](../../hidden-markov-models/hmm.md)

## Proof depends on

None.

## Sources

- H. Li and R. Durbin, [*Inference of Human Population History From Whole Genome Sequence of A Single Individual*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/), PMC author manuscript, Online Methods, [consensus calling](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S5), last paragraph (bin scores), and [PSMC overview](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S7), first paragraph (missing weight); published version: *Nature* 475 (2011), 493–496 (not read; unverified).
