# Golomb code

Fix an integer $b \ge 1$ and let $c = \lceil \log_2 b \rceil$. For an integer $x \ge 1$ put $q = \lfloor (x - 1)/b \rfloor$ and
$r = x - 1 - q b$, so that $0 \le r \le b - 1$. The Golomb codeword of $x$ with parameter $b$ is the bit string made of $q$ ones, then a zero, then
the minimal binary codeword of $r$: the binary representation of $r$ with $c - 1$ bits if $r < 2^c - b$, and the binary representation of
$r + 2^c - b$ with $c$ bits otherwise. When $b = 2^k$ the last part is $r$ written with exactly $k$ bits, and the code is called the Rice code with
parameter $k$; for $b = 1$ the last part is empty, and the codeword of $x$ is $x - 1$ ones followed by a zero.

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.2, p. 6 (unary codes, and the minimal binary codeword of $x \in [0, b-1]$), Section 2.4, p. 8 (the Golomb code: the quotient $q = \lfloor (x-1)/b \rfloor$ plus one in unary, followed by the minimal binary codeword of the remainder $r = x - qb - 1$), and Section 2.5, p. 8 (the Rice code, $b = 2^k$, with the remainder in $k$ bits). <https://arxiv.org/abs/1908.10598v2>
- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, "Golomb and Rice Codes", p. 21 (not read; unverified) (a unary bucket selector followed by a binary offset within a bucket, all buckets of the same size $b$; for $b = 2^k$ the suffix has exactly $k$ bits, the Rice codes). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
