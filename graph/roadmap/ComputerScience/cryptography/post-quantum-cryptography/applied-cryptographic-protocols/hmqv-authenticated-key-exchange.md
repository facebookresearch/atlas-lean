# HMQV authenticated key exchange protocol and security

In a prime-order cyclic group $G = \langle g \rangle$ of order $q$, the two-message HMQV protocol computes $\sigma = (Y B^e)^{x + d a}$ using hashed ephemeral/identity challenges $d = \bar{H}(X, \hat{B})$ and $e = \bar{H}(Y, \hat{A})$, achieving authenticated key exchange security in the Canetti–Krawczyk model under the Gap Diffie–Hellman assumption in the random oracle model.

Let $G = \langle g \rangle$ be a cyclic group of prime order $q$, let $\bar{H} : \{0, 1\}^* \to \{0, 1\}^{\ell/2}$ (with $\ell = \lceil \log_2 q \rceil$) and $H : G \to \{0, 1\}^\kappa$ be hash functions modeled as random oracles. Parties $\hat{A}$ and $\hat{B}$ hold certified static public keys $A = g^a$ and $B = g^b$ ($a, b \in \mathbb{Z}_q^\times$).

In a run of **HMQV** between $\hat{A}$ and $\hat{B}$:
1. $\hat{A}$ samples $x \leftarrow \mathbb{Z}_q^\times$ and sends $X = g^x$; $\hat{B}$ samples $y \leftarrow \mathbb{Z}_q^\times$ and sends $Y = g^y$.
2. Both parties verify $X, Y \in G \setminus \{1\}$ (nonzero prime-order subgroup check), compute $d = \bar{H}(X, \hat{B})$ and $e = \bar{H}(Y, \hat{A})$, and derive the shared Diffie–Hellman value and session key

$$
\sigma_A = \bigl(Y B^e\bigr)^{x + d a} = g^{(x + da)(y + eb)} = \bigl(X A^d\bigr)^{y + e b} = \sigma_B, \qquad K = H(\sigma_A).
$$

**Theorem (Krawczyk):** Under the Gap Diffie–Hellman (GDH) assumption in $G$ and the Knowledge-of-Exponent (KEA1) assumption (or standard GDH alone when identities are bound into $H$ and prime-order subgroup validation is enforced), HMQV is a secure authenticated key exchange protocol in the Canetti–Krawczyk model (with weak perfect forward secrecy, KCI resistance, and resistance to unknown key-share attacks) in the random oracle model.

## Depends on

- [Extended Canetti–Krawczyk (eCK) security model for authenticated key exchange](extended-canetti-krawczyk-ake-model.md)
- [Authenticated key exchange with static corruptions](../../public-key/diffie-hellman-key-exchange/anonymous-and-authenticated-key-exchange/authenticated-key-exchange-static-security.md)

## Proof depends on

- [Extended Canetti–Krawczyk (eCK) security model for authenticated key exchange](extended-canetti-krawczyk-ake-model.md)

## Expansion

Break down into: (1) algebraic correctness $\sigma_A = \sigma_B = g^{(x+da)(y+eb)}$; (2) forking-lemma reduction extracting $b$ or $\mathrm{CDH}(U, V)$ from a forged HMQV session using the Gap-DH decisional oracle to answer `SessionKeyReveal` queries consistently; (3) proof of KCI resistance and weak perfect forward secrecy.

## Sources

- H. Krawczyk, "HMQV: a high-performance secure Diffie–Hellman protocol", in *CRYPTO 2005*, Lecture Notes in Computer Science 3621, Springer, 2005, pp. 546–566, [doi:10.1007/11535218_33](https://doi.org/10.1007/11535218_33), Theorem 1 and Section 4.
- A. Menezes and B. Ustaoglu, "On the importance of public-key validation in the MQV and HMQV key agreement protocols", in *INDOCRYPT 2006*, LNCS 4329, Springer, 2006, pp. 133–147, [doi:10.1007/11941378_11](https://doi.org/10.1007/11941378_11).
