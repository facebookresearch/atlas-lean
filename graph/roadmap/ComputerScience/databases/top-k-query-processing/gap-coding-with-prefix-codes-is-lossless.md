# Gap coding with prefix codes is lossless

Let $L = (d_1 < d_2 < \dots < d_m)$ be a strictly increasing list of positive document identifiers, with gaps $g_1 = d_1$ and $g_k = d_k - d_{k-1}$, all
positive. For each of the variable-byte code, the Elias gamma code and the Golomb code with parameter $b \ge 1$, let $\mathrm{encode}(L)$ be the concatenation
of the codewords of $g_1, \dots, g_m$ and $\mathrm{decode}$ the standard decoder, which reads codewords one at a time and returns the prefix sums. Then
$\mathrm{decode}(\mathrm{encode}(L)) = L$.

## Proof

Each code is prefix-free on the positive integers, so the decoder recovers the codeword sequence, and hence $g_1, \dots, g_m$, uniquely; prefix sums of the
gaps return $d_1, \dots, d_m$.

## Expansion

A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Statement prerequisite: the standard decoders of the variable-byte, Elias gamma and Golomb codes, which read one codeword at a time.
- Proof prerequisite: a prefix-free set of nonempty codewords is uniquely decodable.

## Depends on

- [Gaps of a strictly increasing list](gaps-of-a-strictly-increasing-list.md)
- [Variable byte code](variable-byte-code.md)
- [Elias gamma code](elias-gamma-code.md)
- [Golomb code](golomb-code.md)

## Proof depends on

- [Prefix-free code](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)
- [The variable byte code is prefix-free](variable-byte-code-is-prefix-free.md)
- [The Elias gamma code is prefix-free](elias-gamma-code-is-prefix-free.md)
- [The Golomb code is prefix-free](golomb-code-is-prefix-free.md)

## Sources

- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2) (2006), Section 8 (d-gaps; unary, Elias gamma, bytewise and Golomb codes; Figure 10, bytewise encoding and decoding), pp. 19–21.
