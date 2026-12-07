# McEliece public-key encryption scheme

The McEliece cryptosystem hides an irreducible binary Goppa code behind a random invertible scrambler and column permutation, encrypting a $k$-bit message by encoding it and adding a random weight-$t$ error vector.

Fix parameters $m \ge 1$, $t \ge 1$, and $n \le 2^m$ such that $k = n - mt \ge 1$. The *McEliece public-key encryption scheme* consists of three polynomial-time algorithms:

- $\mathsf{KeyGen}$: sample a support $L = (\alpha_1, \dots, \alpha_n)$ of distinct elements of $\mathbb{F}_{2^m}$ and a random monic irreducible polynomial $g \in \mathbb{F}_{2^m}[X]$ of degree $t$ defining a $k$-dimensional binary Goppa code $\Gamma(L, g)$ with generator matrix $G \in \mathbb{F}_2^{k \times n}$. Sample a uniform invertible matrix $S \in \mathrm{GL}_k(\mathbb{F}_2)$ and a uniform $n \times n$ permutation matrix $P$. Output public key $pk = (G', t)$ where $G' = S G P \in \mathbb{F}_2^{k \times n}$, and secret key $sk = (S, L, g, P)$.
- $\mathsf{Enc}(pk, \mu)$: given $\mu \in \mathbb{F}_2^k$, sample $e \in \mathbb{F}_2^n$ uniformly with $\mathrm{wt}_H(e) = t$ and output the ciphertext

$$
c = \mu G' + e \in \mathbb{F}_2^n.
$$

- $\mathsf{Dec}(sk, c)$: compute $c' = c P^{-1} = (\mu S) G + e P^{-1}$. Since $\mathrm{wt}_H(e P^{-1}) = t$, run Patterson's decoder on $c'$ for $\Gamma(L, g)$ to recover $e P^{-1}$ and the codeword $(\mu S) G$, extract $\mu S \in \mathbb{F}_2^k$ from the full-rank generator $G$, and output $\mu = (\mu S) S^{-1}$.

Because $\Gamma(L, g)$ has minimum distance at least $2t + 1$, decryption succeeds with probability $1$ on every honestly generated ciphertext.

## Depends on

- [Binary Goppa codes](binary-goppa-codes.md)
- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)
- [Patterson's algebraic decoding theorem for binary Goppa codes](patterson-decoding-algorithm.md)

## Proof depends on

- [Binary Goppa codes](binary-goppa-codes.md)
- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)
- [Patterson's algebraic decoding theorem for binary Goppa codes](patterson-decoding-algorithm.md)

## Sources

- R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*, Springer, 2009, Chapter 4, Section 3.1 ([DOI 10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4)).
- Y. X. Li, R. H. Deng, and X. M. Wang, "On the equivalence of McEliece's and Niederreiter's public-key cryptosystems", *IEEE Transactions on Information Theory* 40(1), 1994, Section I ([DOI 10.1109/18.272496](https://doi.org/10.1109/18.272496)).
