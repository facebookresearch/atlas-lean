# Golomb code is prefix-free and self-delimiting

Fix a positive integer parameter $b \ge 1$, and let $G_b$ and $\mathrm{golombDecodeOne}_b$ be the single-integer encoder and decoder of the [Golomb code](golomb-code.md) over $\{0, 1\}$, with $\cdot$ denoting concatenation.

1. For every positive integer $x \ge 1$, the codeword $G_b(x)$ is nonempty (it has length at least $1$ bit).
2. For every positive integer $x \ge 1$ and every bit list $t \in \{0, 1\}^*$,

    $$
    \mathrm{golombDecodeOne}_b(G_b(x) \cdot t) = \mathrm{some}(x, t).
    $$

3. The map $G_b$ is a [prefix-free code](../../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md) on the positive integers, and its image $\{G_b(x) : x \ge 1\} \subseteq \{0, 1\}^*$ is a prefix-free set of nonempty bit lists.

## Depends on

- [Golomb code](golomb-code.md)
- [Prefix-free code](../../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.4, p. 8 (and Section 2.2, p. 6 for $b = 1$) (<https://arxiv.org/pdf/1908.10598v2>).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 21, and Table III, p. 21 (not read; unverified).
