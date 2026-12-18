# The Golomb code is prefix-free

For every integer $b \ge 1$, the [Golomb code](golomb-code.md) with parameter $b$, as a code on the integers $x \ge 1$, is
[prefix-free](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md): for integers $x \ne x'$ with $x, x' \ge 1$, the Golomb codeword of $x$ is not a prefix of the Golomb codeword of $x'$.

## Depends on

- [Golomb code](golomb-code.md)
- [Prefix-free code](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2, p. 3 (the integer codes of the section are treated as prefix-free codes, which decode without ambiguity from left to right), and Section 2.4, p. 8 (the Golomb decoder: read the unary part, then $c - 1$ bits, and one more bit exactly when these give a value of at least $2^c - b$). <https://arxiv.org/abs/1908.10598v2>
- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, "Golomb and Rice Codes", p. 21 (not read; unverified) (Golomb codes: a unary bucket selector followed by a binary offset within the bucket). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
