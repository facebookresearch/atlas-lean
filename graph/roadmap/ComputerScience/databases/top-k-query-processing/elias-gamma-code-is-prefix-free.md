# The Elias gamma code is prefix-free

The [Elias gamma code](elias-gamma-code.md), as a code on the integers $x \ge 1$, is [prefix-free](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md): for integers $x \ne x'$ with
$x, x' \ge 1$, the gamma codeword of $x$ is not a prefix of the gamma codeword of $x'$.

## Depends on

- [Elias gamma code](elias-gamma-code.md)
- [Prefix-free code](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3.2 (γ codes are prefix free: no γ code is a prefix of another, so a sequence of γ codes decodes uniquely without delimiters). <https://nlp.stanford.edu/IR-book/html/htmledition/gamma-codes-1.html>
- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.3, p. 7 (the gamma and delta codes are uniquely decodable, with the bit-by-bit decoder of the gamma code). <https://arxiv.org/abs/1908.10598v2>
