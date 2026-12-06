# Chen–Han lifting polynomials for homomorphic digit extraction

For any prime $p$ and exponent $e \ge 1$, there exists an explicit integer polynomial of degree at most $(e - 1)(p - 1) + 1$ that isolates the lowest base-$p$ digit modulo $p^e$, yielding depth $v \log_2 p + \log_2 e$ lower-digit removal.

Let $p$ be a prime and let $e \ge 1$ and $1 \le v \le e$ be integers. Consider integers $x = u_0 + p u_1$ with lowest base-$p$ digit $u_0 = x \bmod p$ (taking least-residue or balanced representatives $|u_0| \le (p - 1)/2$ when $p$ is odd) and $u_1 \in \mathbb{Z}$.

**Lemma (Chen–Han, Lemma 3 and Theorem 5).**

1. (*Lowest-digit-removal polynomial*) For every prime $p$ and integer $e \ge 1$, there exists a polynomial $f_e(X) \in \mathbb{Z}[X]$ of degree at most $(e - 1)(p - 1) + 1$ such that for every integer $0 \le x < p^e$,

    $$
    f_e(x) \equiv x - (x \bmod p) \pmod{p^e},
    $$

    equivalently $F_e(x) = x - f_e(x)$ retains the lowest base-$p$ digit $u_0 \pmod{p^e}$ while clearing the higher $e - 1$ digits (for $p = 2$ and $e = 2$, $F_2(X) = X^2$; for $p = 2$ and $e \ge 3$, degree greater than $2$ is necessary).

2. (*Lower-digit removal complexity*) Composing $f_e$ with degree-$p$ Hensel lifting polynomials removes the lowest $v$ base-$p$ digits modulo $p^e$ with multiplicative depth bounded above by

    $$
    \log_2(e p^v) = v \log_2(p) + \log_2(e)
    $$

    and asymptotically $\sqrt{2 p e v}$ nonconstant ciphertext multiplications using Paterson–Stockmeyer evaluation.

## Proof sketch

Chen and Han define the formal binomial-coefficient series

$$
\hat{f}(x) = p \sum_{j \ge 1} F_{j p - 1}(x) = \sum_{m \ge p} a(m) \binom{x}{m},
$$

where $F_A(M) = \mathbf{1}_{M > A}$ on integers (so $F_{jp - 1}(x) = \mathbf{1}_{x \ge jp}$), giving $\hat{f}(x) = x - (x \bmod p)$ for every integer $x \ge 0$. Because $p^e$ divides $a(m) \binom{x}{m}$ whenever $m > (e - 1)(p - 1) + 1$ (from a Hasse-derivative viewpoint, it suffices that $F_e^{[j]}(u_0) \equiv 0 \pmod{p^{e - j}}$ for $1 \le j < e$), truncating the series at degree $(e - 1)(p - 1) + 1$ preserves the congruence modulo $p^e$. Evaluating the $v$-digit removal tree with Paterson–Stockmeyer gives depth $v \log_2 p + \log_2 e$ and $\sim \sqrt{2 p e v}$ multiplications.

## Depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [CRT packing of plaintext slots](crt-plaintext-slots.md)

## Proof depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)

## Sources

- H. Chen and K. Han, "Homomorphic Lower Digits Removal and Improved FHE Bootstrapping", *EUROCRYPT 2018*, LNCS 10820, Section 3, Lemma 3 and Theorem 5 ([DOI 10.1007/978-3-319-78381-9_12](https://doi.org/10.1007/978-3-319-78381-9_12)).
- S. Halevi and V. Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, 2021, Section 5 ([DOI 10.1007/s00145-020-09368-7](https://doi.org/10.1007/s00145-020-09368-7)).
