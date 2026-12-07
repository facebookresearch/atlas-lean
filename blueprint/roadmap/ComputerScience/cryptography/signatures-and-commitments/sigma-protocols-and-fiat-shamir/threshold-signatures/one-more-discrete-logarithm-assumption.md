# One-more discrete logarithm (OMDL) and algebraic OMDL assumptions

The one-more discrete logarithm assumption posits that an adversary given $m + 1$ independent group challenges and at most $m$ calls to a discrete-logarithm oracle cannot compute all $m + 1$ discrete logarithms.

Let $\mathbb{G}$ be a cyclic group of prime order $q$ with generator $g$, and let $m \ge 1$ be an integer (bounded polynomially in the security parameter $\lambda$). Consider the following *One-More Discrete Logarithm ($m$-OMDL)* experiment against an adversary $\mathcal{A}$:

1. Sample $m + 1$ independent uniform exponents $x_0, x_1, \dots, x_m \leftarrow \mathbb{F}_q$ and give the challenge tuple $(g, g^{x_0}, g^{x_1}, \dots, g^{x_m})$ to $\mathcal{A}$ (or provide a challenge oracle that $\mathcal{A}$ queries $m + 1$ times).
2. Grant $\mathcal{A}$ adaptive access to a discrete-logarithm oracle $\mathsf{DLog}(\cdot)$ returning $\log_g(Y) \in \mathbb{F}_q$ for any $Y \in \mathbb{G}$, subject to making *at most $m$ queries* to $\mathsf{DLog}$.
3. $\mathcal{A}$ wins if it outputs $(x_0, x_1, \dots, x_m) \in \mathbb{F}_q^{m+1}$ matching every challenge element.

The *OMDL assumption* states that every PPT adversary wins with negligible probability. The *Algebraic One-More Discrete Logarithm (AOMDL)* variant restricts $\mathcal{A}$ to be an algebraic adversary (making AOMDL a weaker assumption directly implied by OMDL); both assumptions capture the hardness underlying concurrent two-round multi- and threshold Schnorr signatures.

## Depends on

- [Discrete-logarithm advantage](../../../lattice-post-quantum-and-advanced-encryption/hardness-assumptions/dlog-advantage.md)

## Proof depends on

- [Discrete-logarithm advantage](../../../lattice-post-quantum-and-advanced-encryption/hardness-assumptions/dlog-advantage.md)

## Sources

- M. Bellare, C. Namprempre, D. Pointcheval, and M. Semanko, "The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme", *Journal of Cryptology* 16(3), 2003, Section 2 ([DOI 10.1007/s00145-002-0120-1](https://doi.org/10.1007/s00145-002-0120-1)).
- J. Nick, T. Ruffing, and Y. Seurin, "MuSig2: Simple Two-Round Schnorr Multi-signatures", *CRYPTO 2021*, LNCS 12825, Section 2 ([DOI 10.1007/978-3-030-84242-0_8](https://doi.org/10.1007/978-3-030-84242-0_8)).
- M. Bellare, E. Crites, C. Komlo, M. Maller, S. Tessaro, and C. Zhu, "Better than Advertised Security for Non-Interactive Threshold Signatures", *CRYPTO 2022*, Section 4 ([IACR CryptoDB 32268](https://iacr.org/cryptodb/data/paper.php?pubkey=32268)).
