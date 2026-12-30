# Encryptions of 0 under a uniform public key are nearly uniform

Consider [Regev's cryptosystem](regev-lwe-cryptosystem.md) with parameters $n$, $m$, $p$ and $\chi$, and suppose that $m \ge (1 + \varepsilon)(n + 1)\log_2 p$ for a constant $\varepsilon > 0$. For $((a_i, b_i))_{i=1}^m$ uniform on $(\mathbb{Z}_p^n \times \mathbb{Z}_p)^m$, used as a public key, let $E$ be the distribution of an encryption of $0$ under it. There is a constant $c > 0$, depending only on $\varepsilon$, such that, with probability at least $1 - 2^{-cn}$ over the choice of $((a_i, b_i))_{i=1}^m$, the distance $\sum_{h} |E(h) - p^{-(n+1)}|$ between $E$ and the uniform distribution on $\mathbb{Z}_p^n \times \mathbb{Z}_p$ is at most $2^{-cn}$; for such a key, the probabilities that any given algorithm accepts on the key with an encryption of $0$ and on the key with a uniform pair differ by at most $2^{-cn}$.

## Depends on

- [Regev's LWE public-key cryptosystem](regev-lwe-cryptosystem.md)

## Proof depends on

- [Random subset sums of uniform group elements are nearly uniform](random-subset-sums-are-nearly-uniform.md): with $G = \mathbb{Z}_p^n \times \mathbb{Z}_p$ and $l = m$

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: the proof of Lemma 5.4, p. 34, for encryptions of $0$ under uniform samples. <https://arxiv.org/abs/2401.03703v1>
