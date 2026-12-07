# Niederreiter dual code-based cryptosystem

The Niederreiter cryptosystem is the syndrome-based dual of McEliece encryption: messages are weight-$t$ binary vectors and ciphertexts are their syndromes under a hidden parity-check matrix of a binary Goppa code.

Fix parameters $m \ge 1$, $t \ge 1$, and $n \le 2^m$ with $r = mt < n$ and $k = n - r \ge 1$. Let $W_{n, t} = \{e \in \mathbb{F}_2^n : \mathrm{wt}_H(e) = t\}$. The *Niederreiter cryptosystem* (in its binary Goppa instantiation) consists of three algorithms:

- $\mathsf{KeyGen}$: generate an irreducible binary Goppa code $\Gamma(L, g)$ of dimension $k$ with full-rank binary parity-check matrix $H \in \mathbb{F}_2^{r \times n}$, an invertible matrix $M \in \mathrm{GL}_r(\mathbb{F}_2)$, and an $n \times n$ permutation matrix $P$. Set $H' = M H P$ (in the systematic variant, $M$ is chosen uniquely so that $H' = [I_r \mid T]$ whenever the first $r$ columns of $H P$ are invertible). Output public key $pk = (H', t)$ and secret key $sk = (M, L, g, P)$.
- $\mathsf{Enc}(pk, e)$: given a message $e \in W_{n, t}$, output the syndrome ciphertext

$$
s = H' e^{\mathsf T} \in \mathbb{F}_2^r.
$$

- $\mathsf{Dec}(sk, s)$: compute $s' = M^{-1} s = H (P e^{\mathsf T})$, run Patterson's syndrome decoder on $s'$ to recover the unique weight-$t$ vector $e' = P e^{\mathsf T}$ (returning $\bot$ if decoding fails or $\mathrm{wt}_H(e') \ne t$), and output $e = P^{-1} e'$.

Because encryption is deterministic on $W_{n, t}$, the base scheme targets one-wayness (OW-CPA) rather than IND-CPA and is upgraded to IND-CCA2 key encapsulation via a Fujisaki–Okamoto transform.

## Depends on

- [Binary Goppa codes](binary-goppa-codes.md)
- [Patterson's algebraic decoding theorem for binary Goppa codes](patterson-decoding-algorithm.md)
- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)

## Proof depends on

- [Binary Goppa codes](binary-goppa-codes.md)
- [Patterson's algebraic decoding theorem for binary Goppa codes](patterson-decoding-algorithm.md)
- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)

## Sources

- R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*, Springer, 2009, Chapter 4, Section 3.2 ([DOI 10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4)).
- Y. X. Li, R. H. Deng, and X. M. Wang, "On the equivalence of McEliece's and Niederreiter's public-key cryptosystems", *IEEE Transactions on Information Theory* 40(1), 1994, Section II ([DOI 10.1109/18.272496](https://doi.org/10.1109/18.272496)).
