# Elias gamma code

For an integer $x \ge 1$ let $e = \lfloor \log_2 x \rfloor$, so that $x = 2^e + r$ with $0 \le r < 2^e$. The Elias gamma codeword of $x$ is the bit
string made of $e$ ones, then a zero, then $r$ written in binary with exactly $e$ bits, leading zeros included. The last $e$ bits are thus the binary
representation of $x$ with its leading $1$ removed.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3.2 (the γ code of a gap is its length part, the length of the offset in unary, followed by its offset, the binary representation of the gap with the leading 1 removed; for example 13 is coded 1110101). <https://nlp.stanford.edu/IR-book/html/htmledition/gamma-codes-1.html>
- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.3, p. 7 (the gamma code of $x$ is the unary representation of the bit length of $x$ followed by the remaining low-order bits of the binary representation of $x$; Table 3). <https://arxiv.org/abs/1908.10598v2>
