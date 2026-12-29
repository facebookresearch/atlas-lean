# Unary code on positive integers

Write $\{0, 1\}^*$ for the set of finite bit lists, with $\varepsilon$ for the empty bit list and $\cdot$ for concatenation.

- **Encoder.** For each positive integer $x \ge 1$, the unary codeword $U(x) \in \{0, 1\}^*$ consists of $x - 1$ copies of $1$ followed by a single terminating $0$:

    $$
    U(x) = 1^{x-1} 0.
    $$

- **Single-codeword decoder.** For a bit list $s \in \{0, 1\}^*$, define $\mathrm{unaryDecodeOne}(s)$ as follows: if $s$ begins with $k \ge 0$ copies of $1$ immediately followed by a $0$ bit and a remaining suffix $t \in \{0, 1\}^*$ (that is, $s = 1^k 0 \cdot t$), return $\mathrm{some}(k + 1, t)$; if $s$ contains no $0$ bit (in particular if $s = \varepsilon$), return $\mathrm{none}$.

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.2, p. 6, and Table 3, p. 7 (<https://arxiv.org/pdf/1908.10598v2>).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 19, and Table II, p. 20 (not read; unverified).
