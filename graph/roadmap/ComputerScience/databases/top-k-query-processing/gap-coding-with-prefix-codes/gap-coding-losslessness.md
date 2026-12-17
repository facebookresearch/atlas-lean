# Gap coding with prefix codes is lossless

Let $L = (d_1, \dots, d_m)$ ($m \ge 0$, empty list included) be a strictly increasing finite list of positive document identifiers ($1 \le d_1 < d_2 < \dots < d_m$), and let $\mathrm{gaps}(L)$ and $\mathrm{prefixSums}$ be the [d-gap and prefix-sum transforms](d-gaps-and-prefix-sums.md). Consider each of the following three stream codecs on finite lists of positive integers:

1. the [variable-byte code](variable-byte-code.md) ($\mathrm{vbEncodeList}$, $\mathrm{vbDecodeList}$ over $\mathcal{B} = \{0, \dots, 255\}$),
2. the [Elias gamma code](elias-gamma-code.md) ($\mathrm{gammaEncodeList}$, $\mathrm{gammaDecodeList}$ over $\{0, 1\}$), and
3. the [Golomb code](golomb-code.md) with parameter $b \ge 1$ ($\mathrm{golombEncodeList}_b$, $\mathrm{golombDecodeList}_b$ over $\{0, 1\}$).

For each of these three codecs, define the gap-coded encoder $\mathrm{encode}(L) = \mathrm{encodeList}(\mathrm{gaps}(L))$ and the gap-coded decoder $\mathrm{decode}(w)$, which runs $\mathrm{decodeList}(w)$ and returns $\mathrm{some}(\mathrm{prefixSums}(G))$ when $\mathrm{decodeList}(w) = \mathrm{some}(G)$ and $\mathrm{none}$ when $\mathrm{decodeList}(w) = \mathrm{none}$. Then:

1. $\mathrm{decode}(\mathrm{encode}(L)) = \mathrm{some}(L)$ for every strictly increasing finite list $L$ of positive integers.
2. The codeword set on the positive integers is uniquely decodable (every finite concatenation of codewords factors uniquely into a list of codewords), and $\mathrm{encode}$ is injective on strictly increasing finite lists of positive integers.

## Depends on

- [d-gap and prefix-sum transforms](d-gaps-and-prefix-sums.md)
- [Variable-byte code](variable-byte-code.md)
- [Elias gamma code](elias-gamma-code.md)
- [Golomb code](golomb-code.md)

## Proof depends on

- [Prefix sums invert the d-gap transform](prefix-sums-of-d-gaps.md)
- [Variable-byte code is prefix-free and self-delimiting](variable-byte-code-is-prefix-free.md)
- [Elias gamma code is prefix-free and self-delimiting](elias-gamma-code-is-prefix-free.md)
- [Golomb code is prefix-free and self-delimiting](golomb-code-is-prefix-free.md)
- [A prefix-free set of nonempty codewords is uniquely decodable](prefix-free-code-is-uniquely-decodable.md)

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, pp. 19–22 (unary, Elias gamma, bytewise and Golomb codes; d-gaps of sorted document identifiers).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.1, p. 87 (lossless compression), and Section 5.3, pp. 96–100 (gaps, variable-byte coding in Figure 5.8, and prefix-free $\gamma$ codes).
- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021; arXiv:1908.10598v2, 3 August 2020), Section 2, pp. 3 and 6–8 (prefix-free codes and unique decodability; unary, minimal binary, gamma and Golomb codes).
