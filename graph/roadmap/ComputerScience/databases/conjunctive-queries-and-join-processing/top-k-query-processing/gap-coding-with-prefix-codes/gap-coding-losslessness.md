# Gap coding with prefix codes is lossless

Let $L = (d_1, \dots, d_m)$ ($m \ge 0$, empty list included) be a strictly increasing finite list of positive document identifiers ($1 \le d_1 < d_2 < \dots < d_m$), and let $\mathrm{gaps}(L)$ and $\mathrm{prefixSums}$ be the [d-gap and prefix-sum transforms](d-gaps-and-prefix-sums.md). Consider each of the following three stream codecs on finite lists of positive integers:

1. the [variable-byte code](variable-byte-code.md) ($\mathrm{vbEncodeList}$, $\mathrm{vbDecodePosList}$ over $\mathcal{B} = \{0, \dots, 255\}$),
2. the [Elias gamma code](elias-gamma-code.md) ($\mathrm{gammaEncodeList}$, $\mathrm{gammaDecodeList}$ over $\{0, 1\}$), and
3. the [Golomb code](golomb-code.md) with parameter $b \ge 1$ ($\mathrm{golombEncodeList}_b$, $\mathrm{golombDecodeList}_b$ over $\{0, 1\}$).

For each of these three codecs, define the gap-coded encoder $\mathrm{encode}(L) = \mathrm{encodeList}(\mathrm{gaps}(L))$ and the gap-coded decoder $\mathrm{decode}(w)$, which runs the corresponding positive-gap stream decoder ($\mathrm{vbDecodePosList}$, $\mathrm{gammaDecodeList}$, or $\mathrm{golombDecodeList}_b$) and returns $\mathrm{some}(\mathrm{prefixSums}(G))$ when stream decoding returns $\mathrm{some}(G)$ and $\mathrm{none}$ otherwise. (For variable-byte, $\mathrm{vbDecodePosList}$ rejects any stream containing a zero-valued codeword, such as $(128)$ or $(129, 128)$, whereas the raw natural-number decoder $\mathrm{vbDecodeList}$ accepts them and need not yield a strictly increasing postings list after prefix sums.) Then:

1. $\mathrm{decode}(\mathrm{encode}(L)) = \mathrm{some}(L)$ for every strictly increasing finite list $L$ of positive integers.
2. Whenever $\mathrm{decode}(w) = \mathrm{some}(L)$, the list $L$ is strictly increasing with positive entries.
3. The codeword set on the positive integers is uniquely decodable (every finite concatenation of codewords factors uniquely into a list of codewords), and $\mathrm{encode}$ is injective on strictly increasing finite lists of positive integers.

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

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2, pp. 3, 6–8, 10, and 12 (<https://arxiv.org/pdf/1908.10598v2>; prefix-free codes and unique decodability; unary, minimal binary, gamma, Golomb and Variable-Byte codes; d-gaps and prefix-sum decoding).
- D. Lemire and L. Boytsov, *Decoding billions of integers per second through vectorization*, Software: Practice and Experience 45(1) (2015) (not read; unverified); read in arXiv:1209.2137v7 (30 January 2021), Section 2.4, p. 4 (<https://arxiv.org/pdf/1209.2137v7>; Variable-Byte coding).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, pp. 19–22 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.1, p. 87, and Section 5.3, pp. 96–100 (not read; unverified).
