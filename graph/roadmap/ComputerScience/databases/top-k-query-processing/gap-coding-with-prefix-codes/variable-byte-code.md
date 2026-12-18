# Variable-byte code

Let $\mathcal{B} = \{0, \dots, 255\}$ be the alphabet of 8-bit bytes, with $\varepsilon$ for the empty byte list and $\cdot$ for concatenation. For a byte $c \in \mathcal{B}$, the high bit ($c \ge 128$) is the termination flag and the low 7 bits ($c \bmod 128 \in \{0, \dots, 127\}$) carry a base-128 payload digit.

- **Single-integer encoder.** For any natural number $n \ge 0$, define its big-endian base-128 digit list $\mathrm{digits}_{128}(n)$ recursively by $\mathrm{digits}_{128}(n) = (n)$ if $n < 128$ and $\mathrm{digits}_{128}(n) = \mathrm{digits}_{128}(\lfloor n / 128 \rfloor) \cdot (n \bmod 128)$ if $n \ge 128$. For each positive integer $x \ge 1$, writing $\mathrm{digits}_{128}(x) = (d_0, \dots, d_{k-1})$ with $k \ge 1$, the variable-byte codeword $\mathrm{vbEncode}(x) \in \mathcal{B}^*$ is the canonical minimal-length $k$-byte list

    $$
    \mathrm{vbEncode}(x) = (d_0, \dots, d_{k-2}, d_{k-1} + 128),
    $$

    whose non-final bytes lie in $\{0, \dots, 127\}$ (leading bit $0$), whose final byte lies in $\{128, \dots, 255\}$ (leading bit $1$), and whose first byte satisfies $d_0 \ge 1$ whenever $k \ge 2$ (no leading zero byte).

- **Raw single-codeword decoder.** Given a byte list $w \in \mathcal{B}^*$, define the raw decoder $\mathrm{vbDecodeOne}(w) \in \mathrm{Option}(\mathbb{N} \times \mathcal{B}^*)$ using an auxiliary accumulator function $\mathrm{vbDecodeAux}(n, w)$ starting at $n = 0$:
    - $\mathrm{vbDecodeAux}(n, \varepsilon) = \mathrm{none}$;
    - if $c < 128$, $\mathrm{vbDecodeAux}(n, c \cdot w') = \mathrm{vbDecodeAux}(128n + c, w')$;
    - if $c \ge 128$, $\mathrm{vbDecodeAux}(n, c \cdot w') = \mathrm{some}(128n + (c - 128), w')$.

    Then $\mathrm{vbDecodeOne}(w) = \mathrm{vbDecodeAux}(0, w)$. Its output domain is $\mathbb{N}$ (not restricted to positive integers), and it imposes no canonicality check on leading zero bytes: in particular, $\mathrm{vbDecodeOne}((128)) = \mathrm{some}(0, \varepsilon)$ and $\mathrm{vbDecodeOne}((0, 129)) = \mathrm{some}(1, \varepsilon)$.

- **Stream encoder and decoders.** For a finite list $G = (g_1, \dots, g_m)$ of positive integers ($m \ge 0$), define

    $$
    \mathrm{vbEncodeList}(G) = \mathrm{vbEncode}(g_1) \cdots \mathrm{vbEncode}(g_m) \in \mathcal{B}^*,
    $$

    with $\mathrm{vbEncodeList}(()) = \varepsilon$. Define the raw stream decoder $\mathrm{vbDecodeList}(w) \in \mathrm{Option}(\mathrm{List}\,\mathbb{N})$ by recursion on the length of $w \in \mathcal{B}^*$: $\mathrm{vbDecodeList}(\varepsilon) = \mathrm{some}(())$; for nonempty $w$, if $\mathrm{vbDecodeOne}(w) = \mathrm{some}(x, t)$ (where $|t| < |w|$ because at least the terminating byte is consumed) and $\mathrm{vbDecodeList}(t) = \mathrm{some}(xs)$, return $\mathrm{some}(x :: xs)$, and otherwise return $\mathrm{none}$. Because $\mathrm{vbDecodeList}$ has codomain $\mathrm{Option}(\mathrm{List}\,\mathbb{N})$, arbitrary terminating byte streams can yield zero entries (for example, $\mathrm{vbDecodeList}((129, 128)) = \mathrm{some}((1, 0))$).

    Define the positive-gap stream decoder $\mathrm{vbDecodePosList}(w) \in \mathrm{Option}(\mathrm{List}\,\mathbb{N}_{>0})$ to return $\mathrm{some}(G)$ when $\mathrm{vbDecodeList}(w) = \mathrm{some}(G)$ and every entry of $G$ satisfies $g \ge 1$, and $\mathrm{none}$ otherwise (rejecting any stream containing a zero-valued codeword, such as $(128)$ or $(129, 128)$). Overlong byte runs with leading zero bytes for positive integers (such as $(0, 129)$) are still accepted unless a separate leading-zero check is imposed on each decoded codeword.

## Sources

- D. Lemire and L. Boytsov, *Decoding billions of integers per second through vectorization*, Software: Practice and Experience 45(1) (2015) (not read; unverified); read in arXiv:1209.2137v7 (30 January 2021), Section 2.4, p. 4 (<https://arxiv.org/pdf/1209.2137v7>; 7-bit payloads with high bit $0$ on non-final bytes and $1$ on the final byte; the paper's worked example writes the two bytes in little-endian order).
- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.9, p. 10 (<https://arxiv.org/pdf/1908.10598v2>; describes Variable-Byte with 7-bit payloads and reversed continuation-bit polarity, $1$ to continue and $0$ to terminate).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98 (not read; unverified).
