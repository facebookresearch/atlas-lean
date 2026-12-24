# Elias gamma code is prefix-free and self-delimiting

Let $\gamma$ and $\mathrm{gammaDecodeOne}$ be the single-integer encoder and decoder of the [Elias gamma code](elias-gamma-code.md) over $\{0, 1\}$, with $\cdot$ denoting concatenation.

1. For every positive integer $x \ge 1$, the codeword $\gamma(x)$ has length $2\lfloor \log_2 x \rfloor + 1$ bits (in particular, $\gamma(x)$ is nonempty).
2. For every positive integer $x \ge 1$ and every bit list $t \in \{0, 1\}^*$,

    $$
    \mathrm{gammaDecodeOne}(\gamma(x) \cdot t) = \mathrm{some}(x, t).
    $$

3. The map $\gamma$ is a [prefix-free code](../../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md) on the positive integers, and its image $\{\gamma(x) : x \ge 1\} \subseteq \{0, 1\}^*$ is a prefix-free set of nonempty bit lists.

## Depends on

- [Elias gamma code](elias-gamma-code.md)
- [Prefix-free code](../../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2, p. 3, and Section 2.3, p. 7 (<https://arxiv.org/pdf/1908.10598v2>; codeword length $2\lfloor \log_2 x \rfloor + 1$, decoding, and prefix-free unique decodability).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, pp. 19–20, and Table II, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.2, pp. 99–100 (not read; unverified).
