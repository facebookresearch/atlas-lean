# Variable-byte code

Let $\mathcal{B} = \{0, \dots, 255\}$ be the alphabet of 8-bit bytes, with $\varepsilon$ for the empty byte list and $\cdot$ for concatenation. For a byte $c \in \mathcal{B}$, the high bit ($c \ge 128$) is the termination flag and the low 7 bits ($c \bmod 128 \in \{0, \dots, 127\}$) carry a base-128 payload digit.

- **Single-integer encoder.** For any natural number $n \ge 0$, define its big-endian base-128 digit list $\mathrm{digits}_{128}(n)$ recursively by $\mathrm{digits}_{128}(n) = (n)$ if $n < 128$ and $\mathrm{digits}_{128}(n) = \mathrm{digits}_{128}(\lfloor n / 128 \rfloor) \cdot (n \bmod 128)$ if $n \ge 128$. For each positive integer $x \ge 1$, writing $\mathrm{digits}_{128}(x) = (d_0, \dots, d_{k-1})$ with $k \ge 1$, the variable-byte codeword $\mathrm{vbEncode}(x) \in \mathcal{B}^*$ is the $k$-byte list

    $$
    \mathrm{vbEncode}(x) = (d_0, \dots, d_{k-2}, d_{k-1} + 128),
    $$

    whose non-final bytes lie in $\{0, \dots, 127\}$ (leading bit $0$) and whose final byte lies in $\{128, \dots, 255\}$ (leading bit $1$).

- **Single-codeword decoder.** Given a byte list $w \in \mathcal{B}^*$, define $\mathrm{vbDecodeOne}(w)$ using an auxiliary accumulator function $\mathrm{vbDecodeAux}(n, w)$ starting at $n = 0$:
    - $\mathrm{vbDecodeAux}(n, \varepsilon) = \mathrm{none}$;
    - if $c < 128$, $\mathrm{vbDecodeAux}(n, c \cdot w') = \mathrm{vbDecodeAux}(128n + c, w')$;
    - if $c \ge 128$, $\mathrm{vbDecodeAux}(n, c \cdot w') = \mathrm{some}(128n + (c - 128), w')$.

    Then $\mathrm{vbDecodeOne}(w) = \mathrm{vbDecodeAux}(0, w)$.

- **Stream encoder and decoder.** For a finite list $G = (g_1, \dots, g_m)$ of positive integers ($m \ge 0$), define

    $$
    \mathrm{vbEncodeList}(G) = \mathrm{vbEncode}(g_1) \cdots \mathrm{vbEncode}(g_m) \in \mathcal{B}^*,
    $$

    with $\mathrm{vbEncodeList}(()) = \varepsilon$. Define the stream decoder $\mathrm{vbDecodeList}(w)$ by recursion on the length of $w \in \mathcal{B}^*$: $\mathrm{vbDecodeList}(\varepsilon) = \mathrm{some}(())$; for nonempty $w$, if $\mathrm{vbDecodeOne}(w) = \mathrm{some}(x, t)$ (where $|t| < |w|$ because at least the terminating byte is consumed) and $\mathrm{vbDecodeList}(t) = \mathrm{some}(xs)$, return $\mathrm{some}(x :: xs)$, and otherwise return $\mathrm{none}$.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98.
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (which presents a related little-endian 1-based bytewise variant with leading bit $0$ marking termination).
