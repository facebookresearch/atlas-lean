# Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding

When $t < n/3$, the $n$ shares of a degree-$t$ Shamir sharing form a Reed–Solomon codeword of minimum distance $n - t > 2t$, so unique Reed–Solomon decoding recovers the exact secret despite up to $t$ arbitrary malicious share corruptions.

Let $\mathbb{F}$ be a finite field with $|\mathbb{F}| > n$, let $n \ge 1$ and $0 \le t < n/3$ be integers (equivalently $n \ge 3t + 1$, so $n \ge 4$ whenever $t \ge 1$), and fix $n$ distinct nonzero evaluation points $\alpha_1, \dots, \alpha_n \in \mathbb{F}^\times$. Let $f \in \mathbb{F}[X]$ be a polynomial of degree at most $t$ encoding secret $s = f(0)$, and let $y = (y_1, \dots, y_n) \in \mathbb{F}^n$ be the vector of shares broadcast during reconstruction, where at most $t$ corrupted parties $i \in C$ ($|C| \le t$) submit arbitrary values $y_i \in \mathbb{F}$ while every honest party $i \notin C$ submits $y_i = f(\alpha_i)$.

**Theorem (Ben-Or–Goldwasser–Wigderson; Asharov–Lindell).** The honest share vector $(f(\alpha_1), \dots, f(\alpha_n))$ belongs to the $[n, t + 1, n - t]$ Reed–Solomon code over $\mathbb{F}$. Since $n \ge 3t + 1$ implies $2t < n - t$, any unique bounded-distance Reed–Solomon decoder (such as Berlekamp–Welch) run on $y$ in polynomial time recovers the exact polynomial $f$ and secret $s = f(0)$ with probability $1$.

## Proof sketch

The space of evaluations $(f(\alpha_1), \dots, f(\alpha_n))$ for $\deg f \le t$ is a linear Reed–Solomon code of length $n$, dimension $t + 1$, and minimum Hamming distance $d = n - t$. The corrupted vector $y$ differs from the codeword $c = (f(\alpha_i))_{i=1}^n$ in at most $t$ positions. Because $n \ge 3t + 1$, $t \le \lfloor (n - t - 1)/2 \rfloor = \lfloor (d - 1)/2 \rfloor$, so $c$ is the unique codeword within Hamming distance $t$ of $y$, and Reed–Solomon decoding recovers $f$ and $f(0)$ deterministically.

## Depends on

- [Shamir threshold secret sharing](../secret-sharing-schemes/shamir-secret-sharing.md)
- [Reed-Solomon code](../../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/reed-solomon-codes/code.md)
- [Berlekamp-Welch corrects every error of weight at most $\lfloor (n-k)/2 \rfloor$](../../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/reed-solomon-codes/decode-encode-add.md)

## Proof depends on

- [Shamir threshold secret sharing](../secret-sharing-schemes/shamir-secret-sharing.md)
- [Reed-Solomon code](../../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/reed-solomon-codes/code.md)
- [Berlekamp-Welch corrects every error of weight at most $\lfloor (n-k)/2 \rfloor$](../../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/reed-solomon-codes/decode-encode-add.md)

## Sources

- M. Ben-Or, S. Goldwasser, and A. Wigderson, "Completeness theorems for non-cryptographic fault-tolerant distributed computation", *STOC 1988*, Section 4 ([DOI 10.1145/62212.62213](https://doi.org/10.1145/62212.62213)).
- G. Asharov and Y. Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1), 2017; Section 5.2 (Theorem 5.1) in the numbering of the full version, Cryptology ePrint Archive 2011/136 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
