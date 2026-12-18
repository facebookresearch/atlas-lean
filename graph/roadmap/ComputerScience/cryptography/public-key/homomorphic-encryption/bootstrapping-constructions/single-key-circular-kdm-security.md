# Single-key circular KDM security

Let $\mathcal E$ be a public-key encryption scheme with evaluation. At each positive integer security parameter $\lambda$, let $P$ be the plaintext space shared by the keys generated at that parameter, and fix a representation of each secret key as a word of $\ell(\lambda)\ge 1$ symbols in $P$.

In the one-key circular key-dependent-message (KDM) game, the challenger generates a key pair $(sk,pk)$ at parameter $\lambda$ and independently samples a uniform bit $b\in\{0,1\}$. It gives the adversary $pk$ and an ordered tuple of ciphertexts under $pk$, one per symbol of $sk$ if $b=0$, or one per symbol of a secret key sampled by an independent run of key generation at the same parameter if $b=1$.

The adversary submits two plaintexts $m_0,m_1\in P$. In the shared-bit convention used here, the challenger uses the setup bit $b$ to select $m_b$ and returns one encryption of $m_b$ under $pk$. All encryptions use fresh independent randomness. The adversary makes no decryption queries and outputs a bit $b'$.

The scheme has single-key circular KDM security if every probabilistic polynomial-time adversary has advantage $|\Pr[b'=b]-1/2|$ negligible in $\lambda$. The probability is over the challenger's and adversary's randomness. An advantage is negligible if, for every positive integer $a$, it is smaller than $\lambda^{-a}$ for all sufficiently large $\lambda$.

## Depends on

- [Scheme](../scheme.md)
- [Spaces](../spaces.md)

## Proof depends on

None.

## Sources

- C. Gentry, "A fully homomorphic encryption scheme", PhD thesis, Stanford University (September 2009), https://crypto.stanford.edu/craig/craig-thesis.pdf, Section 4.3, KDM-Security Game, p. 52; Section 2.2, ordinary chosen-plaintext challenge and advantage, pp. 31–32.
