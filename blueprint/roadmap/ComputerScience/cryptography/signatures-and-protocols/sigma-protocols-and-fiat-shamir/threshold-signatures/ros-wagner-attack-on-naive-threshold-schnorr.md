# ROS concurrent forging attack on naive two-round threshold Schnorr

Without per-session nonce binding, an adversary opening $\ell > \log_2 q$ parallel two-round Schnorr signing sessions solves the ROS problem in polynomial time and forges a signature on an arbitrary message.

Let $\mathbb{G}$ be a group of prime order $q$ with generator $g$ and random oracle $H : \mathbb{G} \times \{0, 1\}^* \to \mathbb{F}_q$. In *naive two-round threshold Schnorr* (without binding factors), in each parallel session $k \in \{1, \dots, \ell\}$ an honest signer commits to $R_k = g^{r_k}$ in round 1, and in round 2 receives a challenge $c_k \in \mathbb{F}_q$ and replies with $z_k = r_k + c_k x \bmod q$. The *Random inhomogeneities in a Overdetermined Solvable system of linear equations ($\mathrm{ROS}_\ell$)* problem asks, given oracle access to $H$, to find $\ell$ coefficients $\rho_1, \dots, \rho_\ell \in \mathbb{F}_q$ and inputs yielding $c_1, \dots, c_\ell$ and a target $c^* = H(\prod_{k=1}^\ell R_k^{\rho_k}, m^*)$ satisfying the linear relation

$$
\sum_{k=1}^\ell \rho_k c_k \equiv c^* \pmod q.
$$

**Theorem (Benhamouda–Lepoint–Loss–Orrù–Raykova; Wagner).** Let $\ell = \lceil \log_2 q \rceil + 1$. There exists a deterministic polynomial-time algorithm (using $O(\ell)$ hash evaluations, improving Wagner's $k$-tree sub-exponential attack) that solves $\mathrm{ROS}_\ell$ with probability $1$ and thereby forges a valid Schnorr signature $(R^*, z^*)$ on any target message $m^*$ after opening $\ell$ concurrent sessions with an honest signer, without solving discrete logarithm.

## Proof sketch

For each $k \in \{1, \dots, \ell\}$, pick two distinct messages or randomizations yielding distinct challenges $c_{k, 0} \ne c_{k, 1} \in \mathbb{F}_q$, and set the linear polynomial $\rho_k = (c_{k, 1} - c_{k, 0})^{-1} 2^{k-1} \bmod q$. Form the combined commitment $R^* = \prod_{k=1}^\ell R_k^{\rho_k}$ and evaluate $c^* = H(R^*, m^*)$. Compute the target residue $\Delta = (c^* - \sum_{k=1}^\ell \rho_k c_{k, 0}) \bmod q$ in $\{0, \dots, q - 1\}$ and write $\Delta = \sum_{k=1}^\ell b_k 2^{k-1}$ in binary ($b_k \in \{0, 1\}$). Query session $k$ with challenge $c_{k, b_k}$ to obtain $z_k = r_k + c_{k, b_k} x$; then $z^* = \sum_{k=1}^\ell \rho_k z_k$ satisfies $g^{z^*} = R^* (g^x)^{c^*}$, yielding a valid forgery on $m^*$.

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
