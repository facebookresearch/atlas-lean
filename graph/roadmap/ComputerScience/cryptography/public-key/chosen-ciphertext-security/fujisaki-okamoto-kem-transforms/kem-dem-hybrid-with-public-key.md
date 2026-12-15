# KEM–DEM hybrid encryption needs KEM security against distinguishers that see the public key

Let $S_n$ be KEMs with finite nonempty key spaces $K_n$, and $D_n$ DEMs with keys in $K_n$, uniform key generation, and encryption of $m$ under $k$ that draws a coin from $\rho_n$ and applies a fixed map $\mathrm{encR}_n(k, m, \cdot)$ to it. In the KEM experiment the adversary sees the public key $pk$, the encapsulation $c$ and a key $K_b$ (the encapsulated key for $b = 0$, a uniform key for $b = 1$); advantages are guessing advantages $|\Pr[b' = b] - 1/2|$. KEM–DEM hybrid encryption encrypts $m$ as $(c, \mathrm{Enc}^{\mathrm{DEM}}_K(m))$. The message spaces $M_n$ and the coin spaces $R_n$ of the adversaries against the hybrid schemes are nonempty at every parameter $n$.

- For every adversary $A$ against the hybrid scheme, the DEM reduction of $A$ makes no encryption queries, and for one of its two KEM reductions $B$ (one per bit), the IND-CPA advantage of $A$ is at most twice the KEM advantage of $B$ plus the one-time DEM advantage of the DEM reduction.
- Let $\mathcal A$, $\mathcal K$ and $\mathcal D$ be classes of families of adversaries against the hybrid schemes, the KEMs and the DEMs such that, for every family in $\mathcal A$, both families of KEM reductions are in $\mathcal K$ and the family of DEM reductions is in $\mathcal D$. If every family in $\mathcal K$ has negligible KEM advantage and every family in $\mathcal D$ that makes no encryption queries has negligible DEM advantage, then the hybrid schemes are IND-CPA secure against $\mathcal A$.

The public key in the KEM experiment is necessary. For a finite nonempty $K$, take the KEM whose public key $pk$ is uniform in $K$, whose secret key is $pk$, and whose encapsulation is the key $pk$ with the empty encapsulation. Every KEM adversary that ignores the public key has advantage $0$ against it. Yet for every DEM with keys in $K$, uniform key generation and perfect correctness, whose messages have decidable equality, for every two distinct messages and every coin distribution $\mu$, the adversary that decrypts the DEM part of the challenge under the public key has CPA advantage $1/2$, the largest possible, against the hybrid scheme. Take as DEMs the one-time pads over finite groups $G_n$ with decidable equality: the key is uniform on $G_n$, and the encryption of $m$ under $k$ is the constant $k \cdot m$ (in this order, as $G_n$ need not be commutative) drawn from a uniform one-point coin space, so the pads have the form assumed above. These KEMs are secure against every class of families of adversaries that ignore the public key, and the pads against every class of families that make no encryption queries. Yet for all nonempty coin spaces $R_n$, the hybrid schemes are not CPA secure against any class that contains a family of decrypting adversaries with messages $m_0(n) \ne m_1(n)$ at every $n$ and coin distributions $\mu_n$.

Efficiency is modelled by the classes of admissible adversaries: the statement has no running-time clause.

## Proof sketch

Hybrid 1 replaces the encapsulated key by a uniform key, at the cost of the KEM advantage; the reduction needs $pk$ to answer the adversary. In the hybrid world the DEM key is independent of the adversary's view, so the DEM's one-time security applies. The counterexample is a direct computation.

## Expansion

Statement prerequisites:

- [Key-encapsulation mechanism](../../key-encapsulation-and-hybrid-encryption/kemscheme.md)
- [CPA experiment for key encapsulation](../../key-encapsulation-and-hybrid-encryption/kem-game.md)
- [Hybrid encryption](../../key-encapsulation-and-hybrid-encryption/hybrid.md)
- [CPA security of public-key encryption families](../../../security-games/asymptotic-security/pub-cpasecure.md)

Proof prerequisites:

- [Security of hybrid encryption](../../key-encapsulation-and-hybrid-encryption/pub-cpa-advantage-hybrid-le.md)

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
- Jonathan Katz and Yehuda Lindell, "Introduction to Modern Cryptography", CRC Press, 2020.
