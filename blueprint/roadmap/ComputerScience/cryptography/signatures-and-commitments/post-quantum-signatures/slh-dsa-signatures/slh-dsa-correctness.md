# Correctness of SLH-DSA

For every parameter set of the [internal functions](slh-dsa-internal-functions.md) with $h = d \cdot h'$, $k \cdot 2^a \le 2^{32}$, $h' \le 32$ and $h - h' \le 96$ (all twelve sets of Table 2 of the source), every context string $\mathit{ctx}$ with $|\mathit{ctx}| \le 255$, each of the hedged and deterministic variants, and every pre-hash function $\mathrm{PH}$ with an encoded identifier as on that page, the signature schemes [Pure SLH-DSA and HashSLH-DSA](slh-dsa-pure-and-prehash-signing.md) with these choices are [correct](../../../security-games-and-reductions/generic-security-games/correct-4.md): for every key pair $(\mathrm{SK}, \mathrm{PK})$ output by slh_keygen, every message $M$ and every signature $\mathrm{SIG}$ that slh_sign (respectively hash_slh_sign) can output on $M$, slh_verify (respectively hash_slh_verify with the same $\mathrm{PH}$) accepts $(M, \mathrm{SIG})$ under $\mathrm{PK}$ and $\mathit{ctx}$.

## Proof sketch

Since $|\mathit{ctx}| \le 255$, neither signing nor verification takes the error branch, and both build the same $M'$ from $(\mathit{ctx}, M)$, or from $(\mathit{ctx}, \mathrm{PH}, M)$. Every key pair in the support of slh_keygen is slh_keygen_internal of some seeds, and every signature in the support of signing is slh_sign_internal of $M'$ with some $\mathit{addrnd}$, or the deterministic one, so the correctness of the internal functions applies.

## Depends on

- [Pure SLH-DSA and HashSLH-DSA](slh-dsa-pure-and-prehash-signing.md)
- [Correctness of a signature scheme](../../../security-games-and-reductions/generic-security-games/correct-4.md)

## Proof depends on

- [Correctness of the SLH-DSA internal functions](slh-dsa-internal-correctness.md)

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", Federal Information Processing Standards Publication 205, 2024, doi:10.6028/NIST.FIPS.205, <https://doi.org/10.6028/NIST.FIPS.205>: Section 9 (Algorithms 18–20), Section 10 (Algorithms 21–25), Section 11 (Table 2).
