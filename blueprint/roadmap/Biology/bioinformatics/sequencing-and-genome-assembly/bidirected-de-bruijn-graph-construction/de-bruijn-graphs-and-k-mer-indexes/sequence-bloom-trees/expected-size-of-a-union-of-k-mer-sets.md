# Expected size of a union of k-mer sets

This page considers a collection of sequencing experiments, each a set of distinct $k$-mers, whose $k$-mers overlap at random with one uniform probability. It asks how many distinct $k$-mers the union of all the experiments contains on average.

**Overlap model.** Let $S = \{S_1,\dots,S_r\}$ be $r$ sequencing experiments, each containing $n$ distinct $k$-mers (length-$k$ subsequences of its reads), and suppose each $k$-mer of $S_i$ is absent from each earlier experiment $S_j$ ($j<i$) independently with probability $1-p$, where $p \in (0,1]$ is the overlap probability.

**Notation.** The union $\bigcup_{i=1}^r S_i = S_1 \cup S_2 \cup \dots \cup S_r$ is the set of $k$-mers that belong to at least one of the experiments $S_1,\dots,S_r$. For a finite set $A$, $|A|$ is its number of elements. $\mathbb{E}[X]$ is the expected value of a random quantity $X$ under the overlap model. The sum $\sum_{i=1}^{r} a_i$ is $a_1 + a_2 + \dots + a_r$.

**Lemma.** The expected number of distinct $k$-mers in the union $U = \bigcup_{i=1}^r S_i$ is

$$\mathbb{E}[|U|] = \sum_{i=1}^{r} n(1-p)^{i-1} = \frac{n\,(1-(1-p)^r)}{p}.$$

## Depends on

None.

## Proof depends on

None.

## Expansion

$\mathbb{E}[|U|] = \mathbb{E}|S_1| + \mathbb{E}|S_2 \setminus S_1| + \cdots$, where $A \setminus B$ is the set of elements of $A$ that are not in $B$. A $k$-mer of $S_i$ is new to the union $\bigcup_{j<i} S_j$ of the earlier experiments $S_1,\dots,S_{i-1}$ with probability $(1-p)^{i-1}$, and this gives the geometric sum. As $p \to 1$ the union has about as many elements as one experiment.

## Sources

- B. Solomon, C. Kingsford, "Fast search of thousands of short-read sequencing experiments", Nature Biotechnology 34(3) (2016) 300–302, Online Methods, Setting the bloom filter size, Lemma 1, <https://doi.org/10.1038/nbt.3442>, PMCID PMC4804353.
