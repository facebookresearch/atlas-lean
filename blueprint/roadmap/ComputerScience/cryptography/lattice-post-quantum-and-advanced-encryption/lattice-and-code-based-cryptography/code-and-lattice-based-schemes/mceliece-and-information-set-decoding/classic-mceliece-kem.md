# Classic McEliece key encapsulation mechanism

Classic McEliece constructs an IND-CCA2 key encapsulation mechanism from systematic binary Goppa Niederreiter encryption using an implicit-rejection Fujisaki–Okamoto transform with domain-separated hashing.

Fix Classic McEliece parameters $(m, n, t, \ell)$ with $n \le 2^m$, $r = mt < n$, $k = n - r$, and hash output length $\ell$ bits, together with a hash function $H : \{0, 1\}^* \to \{0, 1\}^\ell$ modeled as a random oracle. The *Classic McEliece KEM* (23 October 2022 specification) is defined by:

- $\mathsf{KeyGen}$: sample a support $L$ of $n$ distinct elements of $\mathbb{F}_{2^m}$ and a monic irreducible degree-$t$ polynomial $g \in \mathbb{F}_{2^m}[X]$ whose systematic binary parity-check matrix $H_{\mathrm{sys}} = [I_r \mid T] \in \mathbb{F}_2^{r \times n}$ exists (retrying if the left $r \times r$ block is singular), plus a uniform rejection seed $s_{\mathrm{rej}} \in \mathbb{F}_2^n$. Output public key $pk = T \in \mathbb{F}_2^{r \times k}$ and secret key $sk = (s_{\mathrm{rej}}, g, L)$.
- $\mathsf{Encaps}(pk)$: sample $e \in \mathbb{F}_2^n$ uniformly of exact Hamming weight $t$, compute ciphertext $C = [I_r \mid T] e^{\mathsf T} \in \mathbb{F}_2^r$, and derive the session key

$$
K = H(1, e, C) \in \{0, 1\}^\ell.
$$

- $\mathsf{Decaps}(sk, C)$: run the Goppa syndrome decoder for $(L, g)$ on $C$. If decoding outputs a vector $e \in \mathbb{F}_2^n$ with $\mathrm{wt}_H(e) = t$ and $[I_r \mid T] e^{\mathsf T} = C$, output $K = H(1, e, C)$; otherwise return the implicit-rejection key $K = H(0, s_{\mathrm{rej}}, C)$.

Because the binary Goppa code $\Gamma(L, g)$ has minimum distance at least $2t + 1$, Patterson's decoder uniquely recovers every weight-$t$ error vector $e$ from its syndrome $C = [I_r \mid T] e^{\mathsf T}$, so encapsulation and decapsulation satisfy perfect correctness ($\delta = 0$).

## Depends on

- [Niederreiter dual code-based cryptosystem](niederreiter-cryptosystem.md)
- [Patterson's algebraic decoding theorem for binary Goppa codes](patterson-decoding-algorithm.md)
- [The KEM transforms $U^{\perp}$ and $U^{\not\perp}$ and the Fujisaki–Okamoto KEMs](../../../../public-key-encryption-and-key-exchange/chosen-ciphertext-security/fujisaki-okamoto-kem-transforms/transforms-u-and-fo-kems.md)

## Proof depends on

- [Niederreiter dual code-based cryptosystem](niederreiter-cryptosystem.md)
- [Patterson's algebraic decoding theorem for binary Goppa codes](patterson-decoding-algorithm.md)
- [The KEM transforms $U^{\perp}$ and $U^{\not\perp}$ and the Fujisaki–Okamoto KEMs](../../../../public-key-encryption-and-key-exchange/chosen-ciphertext-security/fujisaki-okamoto-kem-transforms/transforms-u-and-fo-kems.md)

## Sources

- D. J. Bernstein et al., *Classic McEliece: Conservative Code-Based Cryptography — Cryptosystem Specification*, 23 October 2022, Sections 2–4 ([classic.mceliece.org](https://classic.mceliece.org/mceliece-spec-20221023.pdf)).
- D. Hofheinz, K. Hövelmanns, and E. Kiltz, "A Modular Analysis of the Fujisaki–Okamoto Transformation", *TCC 2017*, LNCS 10677, Section 3 ([DOI 10.1007/978-3-319-70500-2_12](https://doi.org/10.1007/978-3-319-70500-2_12)).
