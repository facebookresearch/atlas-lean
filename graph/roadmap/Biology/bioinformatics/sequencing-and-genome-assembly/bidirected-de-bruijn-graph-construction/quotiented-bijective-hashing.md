# Quotiented bijective hashing of canonical k-mers

Encode nucleotides as letters of
`Fin 4` (`A`, `C`, `G`, `T` as `0`, `1`, `2`, `3`), read a word $x_1 \cdots x_n$ as the base-4
integer $\sum_i x_i 4^{n-i}$, and let the canonical code of a k-mer (`canonicalCode`) be the
larger of the codes of the k-mer and of its reverse complement. Then:

* for odd $k$, no word of length $k$ equals its reverse complement, the canonical codes of the
  words of length $k$ are exactly $4^k / 2$ numbers, and each is less than $4^k$;
* $\mathrm{rot}_k(x) = (x \bmod 2^k) \cdot 2^k + \lfloor x / 2^k \rfloor$ rotates a $2k$-bit word
  cyclically by $k$ bits: for $x < 4^k$ and $i < 2k$, bit $i$ of $\mathrm{rot}_k(x)$ is bit
  $(i + k) \bmod 2k$ of $x$;
* for natural numbers $k$, $b < 4^k$ and odd $a < 4^k$, the map
  $g_{a,b}(x) = (a \cdot (\mathrm{rot}_k(x) \oplus b)) \bmod 4^k$ (`affineHash`), where
  $\oplus$ is bitwise exclusive or, maps $K = \{0, \dots, 4^k - 1\}$ bijectively onto
  itself; some $a'$ satisfies $a a' \equiv 1 \pmod{4^k}$, and for every such $a'$ the map
  $y \mapsto \mathrm{rot}_k((a' y \bmod 4^k) \oplus b)$ is the inverse of $g_{a,b}$ on $K$;
* for such $a$, $b$ and $a'$ and $p \ge 1$ buckets, every $x \in K$, with bucket
  $f(x) = g_{a,b}(x) \bmod p$ and quotient $q(x) = \lfloor g_{a,b}(x) / p \rfloor$, satisfies
  $g_{a,b}(x) = p \, q(x) + f(x)$, is recovered from $f(x)$ and $q(x)$ as
  $x = \mathrm{rot}_k((a' (p \, q(x) + f(x)) \bmod 4^k) \oplus b)$, and has $q(x) < 2^m$ for
  $m = \max(0, \lceil 2k - \log_2 p \rceil)$, so the quotient fits in $m$ bits;
* for every $h$, each of the $h + 1$ numbers $0, \dots, h$ (which of $h$ hash functions placed
  a key, or $0$ for an empty slot) is less than $2^{\lceil \log_2 (h + 1) \rceil}$, so it fits
  in $\lceil \log_2 (h + 1) \rceil$ bits;
* for $k = 2\ell + 1$, two words of length $k$ at Hamming distance 1 (differing in exactly one
  position) share their $(\ell+1)$-prefix and have $\ell$-suffixes at Hamming distance 1, or
  their reverse complements do, or they share their $\ell$-prefix and their $\ell$-suffix and
  differ in their middle letter;
* for a list $T$ of words of length $2\ell + 1$ with values host, graft or both, the marking by
  sorting `weakEntries` returns exactly the weak entries of $T$ (`IsWeak`).

## Sources

- J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for Molecular Biology 16 (2021), 2, Methods: "Key-value stores of canonical k-mers", "Bijective hash functions and quotienting" (Lemma 1) and "Annotating weak k-mers" (Observation 1).
