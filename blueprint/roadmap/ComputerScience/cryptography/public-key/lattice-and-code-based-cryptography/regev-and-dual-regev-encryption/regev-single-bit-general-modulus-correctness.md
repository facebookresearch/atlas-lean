# Single-bit Regev LWE decryption over a general modulus

Over any modulus $q \ge 2$, single-bit LWE encryption $(u, v) = (a, b + m\lfloor q/2 \rfloor \bmod q)$ with $b = \langle a, s \rangle + e \bmod q$ uniquely recovers $m \in \{0, 1\}$ whenever the centered error satisfies $|e| < \lfloor q/2 \rfloor / 2$.

Let $q \ge 2$ and $n \ge 1$ be integers, and set $h = \lfloor q/2 \rfloor$. Let $s \in \mathbb{Z}_q^n$ be a secret key, $a \in \mathbb{Z}_q^n$ a public sample, $e \in \mathbb{Z}$ an integer error, and $b \equiv \langle a, s \rangle + e \pmod q$. For a message bit $m \in \{0, 1\}$, form the single-sample Regev ciphertext

$$
(u, v) = \bigl(a,\; (b + m \lfloor q/2 \rfloor) \bmod q\bigr) \in \mathbb{Z}_q^n \times \mathbb{Z}_q.
$$

Define the circular distance on $\mathbb{Z}_q$ by

$$
d_q(x, y) = \min\bigl((x - y) \bmod q,\, (y - x) \bmod q\bigr) \in \{0, \dots, h\}.
$$

Decryption computes the residual $r = (v - \langle u, s \rangle) \bmod q$, outputs $0$ if $d_q(r, 0) < d_q(r, h)$, outputs $1$ if $d_q(r, h) < d_q(r, 0)$, and outputs $\bot$ on an exact tie $d_q(r, 0) = d_q(r, h)$.

**Theorem.** The decryption residual satisfies $r \equiv e + m h \pmod q$. If the integer error satisfies $|e| < h / 2$, then nearest-codeword decoding uniquely recovers $m$ for both $m = 0$ and $m = 1$.

**Worked instantiation ($q = 17$, $n = 2$).** Take $q = 17$ (so $h = \lfloor 17/2 \rfloor = 8$), $s = (3, 5)$, $a = (4, 7)$, and $e = 1$. Then $\langle a, s \rangle = 4 \cdot 3 + 7 \cdot 5 = 47$ and $b = 47 + 1 = 48 \equiv 14 \pmod{17}$. The ciphertext is $(u, v) = ((4, 7), (14 + 8m) \bmod 17)$, giving $v = 14$ for $m = 0$ and $v = 5$ for $m = 1$. Decryption computes $r = (v - 47) \bmod 17 \equiv 1 + 8m \pmod{17}$:

- For $m = 0$: $r = 1$, with $d_{17}(1, 0) = 1 < 7 = d_{17}(1, 8)$, recovering $0$.
- For $m = 1$: $r = 9$, with $d_{17}(9, 8) = 1 < 8 = d_{17}(9, 0)$, recovering $1$.

Because $q = 17$ is odd, the strict threshold is $|e| < 8/2 = 4$ (i.e. $|e| \le 3$); at the boundary $e = 4 < 17/4$, $m = 0$ yields $r = 4$ with an equidistant tie $d_{17}(4, 0) = d_{17}(4, 8) = 4$.

## Proof sketch

By definition of $b$ and $v$, canceling $\langle a, s \rangle$ gives $v - \langle u, s \rangle \equiv e + m h \pmod q$. Since $0 \le |e| < h/2 \le h$, the circular distance from $e + m h \bmod q$ to $m h$ is $|e|$. Because $d_q(0, h) = \min(h, q - h) = h$ (as $h = \lfloor q/2 \rfloor \le q - h$), the triangle inequality for $d_q$ gives

$$
d_q(r, (1 - m)h) \ge d_q(0, h) - d_q(r, m h) = h - |e| > h/2 > |e| = d_q(r, m h).
$$

Thus $m$ is strictly closer than $1 - m$ for both message bits. For multi-sample public-key encryption with $r \in \{0, 1\}^m$, the same bound applies to the accumulated error $e = \langle r, e_{\mathrm{pk}} \rangle$.

## Expansion

Derived here, not stated in the cited sources: the condition $|e| < h / 2$ is equivalent to $4|e| < q$ when $q$ is even and to $|e| \le \lfloor (q - 2)/4 \rfloor$ when $q$ is odd, and decoding has the strict margin $d_q(r, mh) = |e| < h - |e| \le d_q(r, (1 - m)h)$.

## Depends on

- [Half-modulus encoding of a bit tolerates errors below $q/4$](../lattice-trapdoors/half-modulus-bit-decoding.md)
- [Correctness of Regev bit encryption](regev-encryption-correctness.md)

## Proof depends on

- [Half-modulus encoding of a bit tolerates errors below $q/4$](../lattice-trapdoors/half-modulus-bit-decoding.md)
- [Correctness of Regev bit encryption](regev-encryption-correctness.md)

## Sources

- O. Regev, "On lattices, learning with errors, random linear codes, and cryptography", *Journal of the ACM* 56(6), 2009, Section 5 ([DOI 10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324)).
- C. Peikert, "A Decade of Lattice Cryptography", *Foundations and Trends in Theoretical Computer Science* 10(4), 2016, Section 4.2 ([DOI 10.1561/0400000074](https://doi.org/10.1561/0400000074)).
