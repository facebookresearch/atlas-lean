# Distinguisher-based secret recovery for sparse LWE secrets

Summing $|M(a)-M(a+Ke_i)|$ over test vectors scores coordinate $i$; the $h$ largest scores give a candidate support.

Let $s$ be a sparse secret and $M$ a model trained to predict $b$ from $a$ on (possibly reduced) pairs with secret $s$, whose outputs are read as integers in $[0,q)$. Take an integer dimension $n\ge1$ and an integer modulus $q\ge2$, with $M:(\mathbb Z/q\mathbb Z)^n\to\{0,\dots,q-1\}$ supplied as input. Let $a_1,\dots,a_T$ be test vectors in $(\mathbb Z/q\mathbb Z)^n$. For each coordinate $i$,

$$
\mathrm{sc}_i=\sum_{t=1}^{T}\bigl|M(a_t)-M(a_t+K_te_i \bmod q)\bigr|,
$$

with $K_t$ drawn at random and the absolute difference taken between the integer outputs. The randomized procedure draws the test-vector batch and the offset batch independently from supplied probability mass functions. Given $h\in\{0,\dots,n\}$, the candidate support is the set of the $h$ coordinates with the largest scores, with equal scores favoring the smaller value of a user-fixed priority permutation.

**SALSA VERDE's choices.** $T=128$ held-out reduced vectors, each with the same distribution as the training vectors, and independent $K_t$ uniform on the integer representatives in $(0.3q,0.7q)$; this finite sampling set is required to be nonempty. The supplied held-out batch law need not be uniform. For a binary secret the candidate sets the support to $1$ and every other coordinate to $0$, reduced modulo $q$. Since $h$ is unknown, it is tried over a supplied finite range $H\subseteq\{0,\dots,n\}$, returning the family of candidates using the same draws.

**SALSA PICANTE's choice.** Random test vectors $a_t$ with all coordinates independent and uniform in $[0,q)$, and a supplied offset-batch law; it compares $M(a+Ke_i)$ with $M(a)$ rather than with the true label as in SALSA's Algorithm 2.

## Expansion

Statement prerequisites:

- [LWE with a prescribed secret distribution](../small-and-sparse-secret-lwe/lwe-with-a-secret-distribution.md)

## Sources

- Cathy Yuanchen Li, Emily Wenger, Zeyuan Allen-Zhu, François Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on Learning With Errors with sparse small secrets", Advances in Neural Information Processing Systems 36 (NeurIPS 2023); numbers from arXiv:2306.11641v2, Section 2 (secret recovery) and Section 3 (partial and full recovery).
- Cathy Yuanchen Li, Jana Sotáková, Emily Wenger, Mohamed Malhou, Evrard Garcelon, François Charton, Kristin Lauter, "SALSA PICANTE: a machine learning attack on LWE with binary secrets", ACM CCS 2023, https://doi.org/10.1145/3576915.3623076; numbers from arXiv:2303.04178v3, Section 4.3 (distinguisher).
- Emily Wenger, Mingjie Chen, François Charton, Kristin Lauter, "SALSA: Attacking Lattice Cryptography with Transformers", Advances in Neural Information Processing Systems 35 (NeurIPS 2022); numbers from arXiv:2207.04785v2, Section 4.3, Algorithm 2 and Appendix C.2.
