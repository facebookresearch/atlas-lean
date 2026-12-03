# Correctness of the SLH-DSA internal functions

With the parameters of the [SLH-DSA internal functions](slh-dsa-internal-functions.md) ($h = d \cdot h'$, $k \cdot 2^a \le 2^{32}$, $h' \le 32$, $h - h' \le 96$), let $(\mathrm{SK}, \mathrm{PK}) = \mathrm{slh\_keygen\_internal}(\mathrm{SK.seed}, \mathrm{SK.prf}, \mathrm{PK.seed})$ for $n$-byte strings $\mathrm{SK.seed}$, $\mathrm{SK.prf}$ and $\mathrm{PK.seed}$. For every message $M$, and in the hedged variant every $n$-byte $\mathit{addrnd}$,

$$
\mathrm{slh\_verify\_internal}\big(M,\ \mathrm{slh\_sign\_internal}(M, \mathrm{SK}, \mathit{addrnd}),\ \mathrm{PK}\big) = \mathrm{true},
$$

and likewise for the deterministic variant. The honest signature has exactly $(1 + k(1 + a) + h + d \cdot \mathrm{len}) n$ bytes.

## Proof sketch

The three parts have $n$, $k(1+a)n$ and $(h + d \cdot \mathrm{len}) n$ bytes, so the length check passes and splitting returns them. The verifier hashes the same $R$, $\mathrm{PK}$ and $M$, so it obtains the signer's $md$, $\mathit{idx}_{tree} < 2^{h-h'}$ and $\mathit{idx}_{leaf} < 2^{h'}$, and fors_pkFromSig of the same arguments returns the signer's $\mathrm{PK}_{\mathrm{FORS}}$: this step needs only that the functions are deterministic, not the correctness of FORS reconstruction, because the signer itself computes $\mathrm{PK}_{\mathrm{FORS}}$ with fors_pkFromSig. Hypertree correctness for the message $\mathrm{PK}_{\mathrm{FORS}}$, with $\mathrm{PK.root} = \mathrm{root}(d-1, 0)$ from key generation, finishes the proof.

## Depends on

- [SLH-DSA internal key generation, signing and verification](slh-dsa-internal-functions.md)

## Proof depends on

- [Correctness of SLH-DSA hypertree signatures](hypertree-correctness.md)

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", Federal Information Processing Standards Publication 205, 2024, doi:10.6028/NIST.FIPS.205, <https://doi.org/10.6028/NIST.FIPS.205>: Section 9 (Algorithms 18–20).
