# ROS concurrent forging attack on naive two-round threshold Schnorr

In a two-round Schnorr signing protocol where the signer computes its challenge from an aggregate nonce that the adversary fixes after seeing the signer's commitment, an adversary opening $\ell \ge \lceil \log p \rceil$ concurrent sessions solves the ROS problem in polynomial time and outputs $\ell + 1$ valid signatures.

Let $\mathbb{G}$ be a group of prime order $p$ with generator $g$, honest key $X = g^x$, and random oracle $H$. In the *naive two-round protocol* (as in CoSi, two-round MuSig, or the threshold scheme of Gennaro, Jarecki, Krawczyk and Rabin), in each session $k$ the honest signer sends $R_k = g^{r_k}$ in round 1; the adversary then supplies its own nonce contribution, which fixes the aggregate nonce $\tilde R_k$ and message $m_k$, and in round 2 the signer computes $c_k = H(\tilde R_k, m_k)$ itself and replies $z_k = r_k + c_k x \bmod p$. The *ROS problem* ($\ell$ dimensions; Benhamouda, Lepoint, Loss, Orrù and Raykova, Section 2) gives oracle access to a random function $H_{\mathrm{ros}} : \mathbb{Z}_p^\ell \to \mathbb{Z}_p$ and asks for $\ell + 1$ distinct vectors $\hat\rho_1, \dots, \hat\rho_{\ell+1} \in \mathbb{Z}_p^\ell$ and a vector $c \in \mathbb{Z}_p^\ell$ with $H_{\mathrm{ros}}(\hat\rho_i) = \langle \hat\rho_i, c \rangle$ for every $i$.

**Theorem (Benhamouda–Lepoint–Loss–Orrù–Raykova, Theorem 1 and Section 6).** For $\ell \ge \lceil \log p \rceil$ there is a polynomial-time algorithm that solves the ROS problem. Consequently, an adversary that opens $\ell$ concurrent sessions of the naive two-round protocol with an honest signer outputs $\ell + 1$ valid Schnorr signatures under $X$ on messages of its choice, without computing a discrete logarithm.

## Proof sketch

The algorithm fixes, for each coordinate $k$, two candidate challenges by choosing two aggregate nonces for session $k$, so that each $c_k$ can take one of two values, and builds $\ell$ vectors that select one value per coordinate. The last vector is obtained from the binary expansion of a target that depends on the first $\ell$ hash values, so all $\ell + 1$ linear relations hold. In the protocol, the adversary realizes each chosen $c_k$ through the aggregate nonce it supplies in session $k$, and each solution vector $\hat\rho_i$ combines the responses $z_k$ into a signature on the message of the $i$-th forgery.

## Depends on

- [Threshold signature schemes and the TS-UF unforgeability hierarchy](threshold-signature-syntax-and-security.md)
- [Schnorr's protocol is a proof of knowledge of discrete logarithms](../schnorr-and-chaum-pedersen-protocols/schnorr-proof-of-knowledge.md)
- [Fiat–Shamir signatures from Sigma protocols are EUF-CMA secure in the random oracle model](../identification-and-fiat-shamir/fiat-shamir-signatures.md)

## Proof depends on

- [Threshold signature schemes and the TS-UF unforgeability hierarchy](threshold-signature-syntax-and-security.md)
- [Schnorr's protocol is a proof of knowledge of discrete logarithms](../schnorr-and-chaum-pedersen-protocols/schnorr-proof-of-knowledge.md)

## Sources

- F. Benhamouda, T. Lepoint, J. Loss, M. Orrù, and M. Raykova, "On the (in)Security of ROS", *Journal of Cryptology* 35, 2022, Theorem 1 ([DOI 10.1007/s00145-022-09436-0](https://doi.org/10.1007/s00145-022-09436-0)).
- D. Wagner, "A Generalized Birthday Problem", *CRYPTO 2002*, LNCS 2442 ([DOI 10.1007/3-540-45708-9_19](https://doi.org/10.1007/3-540-45708-9_19)).
