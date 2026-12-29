# Minimal binary code

Write $\{0, 1\}^*$ for the set of finite bit lists, with $\varepsilon$ for the empty bit list and $\cdot$ for concatenation. For an integer width $w \ge 0$ and an integer $n$ with $0 \le n < 2^w$, let $\mathrm{bin}(n, w) \in \{0, 1\}^w$ denote the $w$-bit big-endian (most-significant-bit-first) binary expansion of $n$, that is, the bit list $(b_{w-1}, b_{w-2}, \dots, b_0)$ satisfying $n = \sum_{j=0}^{w-1} b_j 2^j$, with $\mathrm{bin}(0, 0) = \varepsilon$. Conversely, for a bit list $p = (b_{w-1}, \dots, b_0) \in \{0, 1\}^w$, write $\mathrm{val}(p) = \sum_{j=0}^{w-1} b_j 2^j$ (with $\mathrm{val}(\varepsilon) = 0$).

Fix a positive integer $b \ge 1$. Let $k = \lfloor \log_2 b \rfloor \ge 0$ be the unique nonnegative integer satisfying $2^k \le b < 2^{k+1}$, and set $t = 2^{k+1} - b$. (Equivalently, with $c = \lceil \log_2 b \rceil$, when $b = 2^m$ is a power of two one has $k = c = m$ and $t = b$, whereas when $2^m < b < 2^{m+1}$ one has $k = c - 1 = m$ and $t = 2^c - b$.)

- **Encoder.** For each integer $r \in \{0, \dots, b - 1\}$, the minimal (truncated) binary codeword $M_b(r) \in \{0, 1\}^*$ is defined by

    $$
    M_b(r) = \begin{cases} \mathrm{bin}(r, k) & \text{if } r < t, \\ \mathrm{bin}(r + t, k + 1) & \text{if } t \le r < b. \end{cases}
    $$

    In particular, for $b = 1$ (where $k = 0$, $t = 1$, and $r = 0$), $M_1(0) = \varepsilon$; for $b = 2^m$, $M_b(r) = \mathrm{bin}(r, m)$ for every $0 \le r < b$.

- **Single-codeword decoder.** For a bit list $s \in \{0, 1\}^*$, define $\mathrm{minBinDecodeOne}_b(s)$ as follows:
    - if $|s| < k$, return $\mathrm{none}$;
    - otherwise write $s = p \cdot s'$ with $|p| = k$ and let $u = \mathrm{val}(p)$;
    - if $u < t$, return $\mathrm{some}(u, s')$;
    - if $u \ge t$ and $s' = \varepsilon$, return $\mathrm{none}$;
    - if $u \ge t$ and $s' = \beta \cdot s''$ with $\beta \in \{0, 1\}$, return $\mathrm{some}(2u + \beta - t, s'')$.

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.2, p. 6 (minimal binary code for $b > 0$), and Section 2.4, p. 8 (decoding procedure) (<https://arxiv.org/pdf/1908.10598v2>).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 21, and Table III, p. 21 (not read; unverified); author erratum for $x = 2, b = 3$ (<https://people.eng.unimelb.edu.au/ammoffat/abstracts/zm06compsurv.html>) (not read; unverified).
