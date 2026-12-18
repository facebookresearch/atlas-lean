# Length of an Elias gamma codeword

For every integer $x \ge 1$, the [Elias gamma codeword](elias-gamma-code.md) of $x$ has exactly $2 \lfloor \log_2 x \rfloor + 1$ bits. In particular
its length is odd.

## Depends on

- [Elias gamma code](elias-gamma-code.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.3, p. 7 (the gamma codeword of $x$ has $2|\mathrm{bin}(x)| - 1$ bits, where by Section 2.2, p. 6, $|\mathrm{bin}(x)| = \lceil \log_2(x+1) \rceil$ is the bit length of $x$). <https://arxiv.org/abs/1908.10598v2>
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3.2 (the γ code of a gap is its length part followed by its offset, and γ codes are always of odd length). <https://nlp.stanford.edu/IR-book/html/htmledition/gamma-codes-1.html>
