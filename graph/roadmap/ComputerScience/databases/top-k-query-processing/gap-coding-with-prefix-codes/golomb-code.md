# Golomb code

Write $\{0, 1\}^*$ for the set of finite bit lists, with $\varepsilon$ for the empty bit list and $\cdot$ for concatenation. Fix a positive integer parameter $b \ge 1$.

- **Single-integer encoder.** For each positive integer $x \ge 1$, let $q = \lfloor (x - 1) / b \rfloor \ge 0$ and $r = (x - 1) \bmod b \in \{0, \dots, b - 1\}$, so $x = q b + r + 1$. The Golomb codeword $G_b(x) \in \{0, 1\}^*$ is the concatenation of the [unary codeword](unary-code.md) $U(q + 1) = 1^q 0$ and the [minimal binary codeword](minimal-binary-code.md) $M_b(r)$:

    $$
    G_b(x) = U(q + 1) \cdot M_b(r).
    $$

    In particular, $b = 1$ is the unary boundary case, where $M_1(0) = \varepsilon$ and $G_1(x) = U(x)$; for $b = 2^m$ with $m \ge 1$ (the Rice code of parameter $m$), $M_b(r)$ is the $m$-bit big-endian binary expansion of $r$.

- **Single-codeword decoder.** Given a bit list $s \in \{0, 1\}^*$, define $\mathrm{golombDecodeOne}_b(s)$ using the [unary decoder](unary-code.md) and the [minimal binary decoder](minimal-binary-code.md):
    - if $\mathrm{unaryDecodeOne}(s) = \mathrm{none}$, return $\mathrm{none}$;
    - if $\mathrm{unaryDecodeOne}(s) = \mathrm{some}(q_1, s')$ with $q_1 \ge 1$, evaluate $\mathrm{minBinDecodeOne}_b(s')$: if that returns $\mathrm{some}(r, s'')$, return $\mathrm{some}((q_1 - 1) b + r + 1, s'')$, and otherwise return $\mathrm{none}$.

- **Stream encoder and decoder.** For a finite list $G = (g_1, \dots, g_m)$ of positive integers ($m \ge 0$), define

    $$
    \mathrm{golombEncodeList}_b(G) = G_b(g_1) \cdots G_b(g_m) \in \{0, 1\}^*,
    $$

    with $\mathrm{golombEncodeList}_b(()) = \varepsilon$. Define the stream decoder $\mathrm{golombDecodeList}_b(s)$ by recursion on the length of $s \in \{0, 1\}^*$: $\mathrm{golombDecodeList}_b(\varepsilon) = \mathrm{some}(())$; for nonempty $s$, if $\mathrm{golombDecodeOne}_b(s) = \mathrm{some}(x, t)$ (where $|t| < |s|$ because the unary prefix consumes at least its terminating $0$ bit) and $\mathrm{golombDecodeList}_b(t) = \mathrm{some}(xs)$, return $\mathrm{some}(x :: xs)$, and otherwise return $\mathrm{none}$.

## Depends on

- [Unary code on positive integers](unary-code.md)
- [Minimal binary code](minimal-binary-code.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.4, p. 8 (Golomb codes for $b > 1$), Section 2.5, p. 8 (Rice codes for $b = 2^m$ with $m > 0$), and Table 3, p. 7 (<https://arxiv.org/pdf/1908.10598v2>; the unary boundary case $b = 1$ uses the $0$-bit minimal binary codeword from Section 2.2, p. 6).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 21, and Table III, p. 21 (not read; unverified); author erratum for $x = 2, b = 3$ (<https://people.eng.unimelb.edu.au/ammoffat/abstracts/zm06compsurv.html>) (not read; unverified).
