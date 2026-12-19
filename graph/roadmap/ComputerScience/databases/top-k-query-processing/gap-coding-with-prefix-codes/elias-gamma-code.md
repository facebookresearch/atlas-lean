# Elias gamma code

Write $\{0, 1\}^*$ for the set of finite bit lists, with $\varepsilon$ for the empty bit list and $\cdot$ for concatenation. For an integer width $w \ge 0$ and an integer $n$ with $0 \le n < 2^w$, let $\mathrm{bin}(n, w) \in \{0, 1\}^w$ denote the $w$-bit big-endian (most-significant-bit-first) binary expansion of $n$, with $\mathrm{bin}(0, 0) = \varepsilon$; conversely, for a bit list $p = (b_{w-1}, \dots, b_0) \in \{0, 1\}^w$, write $\mathrm{val}(p) = \sum_{j=0}^{w-1} b_j 2^j$ (with $\mathrm{val}(\varepsilon) = 0$).

- **Single-integer encoder.** For each positive integer $x \ge 1$, let $e = \lfloor \log_2 x \rfloor \ge 0$ be the unique nonnegative integer satisfying $2^e \le x < 2^{e+1}$, and let $d = x - 2^e \in \{0, \dots, 2^e - 1\}$. The Elias gamma codeword $\gamma(x) \in \{0, 1\}^*$ is the concatenation of the [unary codeword](unary-code.md) $U(e + 1) = 1^e 0$ and the $e$-bit big-endian binary expansion of $d$:

    $$
    \gamma(x) = U(e + 1) \cdot \mathrm{bin}(d, e).
    $$

    In particular, for $x = 1$ (where $e = 0$ and $d = 0$), $\gamma(1) = 0$.

- **Single-codeword decoder.** Given a bit list $s \in \{0, 1\}^*$, define $\mathrm{gammaDecodeOne}(s)$ using the [unary decoder](unary-code.md):
    - if $\mathrm{unaryDecodeOne}(s) = \mathrm{none}$, return $\mathrm{none}$;
    - if $\mathrm{unaryDecodeOne}(s) = \mathrm{some}(\ell, s')$ with $\ell \ge 1$, let $e = \ell - 1$: if $|s'| < e$, return $\mathrm{none}$; otherwise write $s' = p \cdot s''$ with $|p| = e$ and return $\mathrm{some}(2^e + \mathrm{val}(p), s'')$.

- **Stream encoder and decoder.** For a finite list $G = (g_1, \dots, g_m)$ of positive integers ($m \ge 0$), define

    $$
    \mathrm{gammaEncodeList}(G) = \gamma(g_1) \cdots \gamma(g_m) \in \{0, 1\}^*,
    $$

    with $\mathrm{gammaEncodeList}(()) = \varepsilon$. Define the stream decoder $\mathrm{gammaDecodeList}(s)$ by recursion on the length of $s \in \{0, 1\}^*$: $\mathrm{gammaDecodeList}(\varepsilon) = \mathrm{some}(())$; for nonempty $s$, if $\mathrm{gammaDecodeOne}(s) = \mathrm{some}(x, t)$ (where $|t| < |s|$ because the unary prefix consumes at least its terminating $0$ bit) and $\mathrm{gammaDecodeList}(t) = \mathrm{some}(xs)$, return $\mathrm{some}(x :: xs)$, and otherwise return $\mathrm{none}$.

## Depends on

- [Unary code on positive integers](unary-code.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.3, p. 7, and Table 3, p. 7 (<https://arxiv.org/pdf/1908.10598v2>).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, pp. 19–20, and Table II, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.2, Table 5.5, pp. 98–99 (not read; unverified).
