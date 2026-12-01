# ML-KEM key generation, encapsulation and decapsulation

Fix one FIPS 203 parameter set, with $q=3329$, $n=256$ and parameters $(k,\eta_1,\eta_2,d_u,d_v)$ as in K-PKE. Write $\mathbb B^r$ for byte strings of length $r$, and $\Vert$ for concatenation. The construction uses deterministic functions $H,J:\mathbb B^*\to\mathbb B^{32}$ and $G:\mathbb B^*\to\mathbb B^{32}\times\mathbb B^{32}$. FIPS 203 instantiates $H$ with SHA3-256, $J$ with SHAKE256 with a 256-bit output, and $G$ with SHA3-512 split into its first and last 32 bytes.

Here $\mathrm{K\text{-}PKE.KeyGen}$, $\mathrm{Encrypt}$ and $\mathrm{Decrypt}$ mean the deterministic **byte-string algorithms 13–15 of FIPS 203**, not the earlier Kyber interfaces. Key generation expands $(\rho,\sigma)=G(d\Vert\mathrm{byte}(k))$, where $k\in\{2,3,4\}$ occupies one byte. It samples the NTT-domain matrix entries from $\rho\Vert\mathrm{byte}(j)\Vert\mathrm{byte}(i)$, expands the secret and error polynomials from $\sigma$ using consecutive PRF counter bytes $0,\ldots,2k-1$, and returns

$$
ek_{\rm PKE}=\mathrm{ByteEncode}_{12}(\widehat{\mathbf t})\Vert\rho,
\qquad dk_{\rm PKE}=\mathrm{ByteEncode}_{12}(\widehat{\mathbf s}),
$$

with $\widehat{\mathbf t}=\widehat{\mathbf A}\circ\widehat{\mathbf s}+\widehat{\mathbf e}$ and the encodings applied to the $k$ vector components in order. Encryption expands its short vector and errors from the explicit 32-byte seed $r$: counters $0,\ldots,k-1$ use $\mathrm{PRF}_{\eta_1}$, and counters $k,\ldots,2k$ use $\mathrm{PRF}_{\eta_2}$. Its output is the byte encoding of the compressed $\mathbf u$ followed by that of the compressed $v$ from the K-PKE equations. Decryption uses the matching byte decodings and returns the one-bit coefficient encoding of the recovered message. These seed, NTT and serialization conventions are part of the construction; replacing $G(d\Vert\mathrm{byte}(k))$ by $G(d)$ defines a different key-generation algorithm.

The three internal algorithms are deterministic, with randomness supplied as explicit inputs:

- **Key generation.** Given $d,z\in\mathbb B^{32}$, compute $(ek_{\rm PKE},dk_{\rm PKE})=\mathrm{K\text{-}PKE.KeyGen}(d)$ and return $ek=ek_{\rm PKE}$ and $dk=dk_{\rm PKE}\Vert ek\Vert H(ek)\Vert z$. Their lengths are $384k+32$ and $768k+96$ bytes, respectively.
- **Encapsulation.** Given $ek$ and $m\in\mathbb B^{32}$, compute $(K,r)=G(m\Vert H(ek))$ and $c=\mathrm{K\text{-}PKE.Encrypt}(ek,m;r)$. Return $(K,c)$, with a 32-byte key and a $32(d_uk+d_v)$-byte ciphertext.
- **Decapsulation.** Parse $dk$ as $(dk_{\rm PKE},ek,h,z)$, with component lengths $384k$, $384k+32$, $32$, and $32$. Compute $m'=\mathrm{K\text{-}PKE.Decrypt}(dk_{\rm PKE},c)$, $(K',r')=G(m'\Vert h)$, and $c'=\mathrm{K\text{-}PKE.Encrypt}(ek,m';r')$. Return $K'$ if $c=c'$, and $J(z\Vert c)$ otherwise. The equality-test bit is not an output.

The public key-generation algorithm samples the two 32-byte seeds; public encapsulation samples the 32-byte value $m$. Each returns an error indication if its random-bit generation fails. The public encapsulation and decapsulation algorithms accept only inputs that pass the separate input checks. A ciphertext that passes those checks but fails re-encryption produces a 32-byte implicit-rejection key, not the input-validation error indication.

This specifies algorithms, not a security theorem. In particular, the internal K-PKE encryption scheme is a component of ML-KEM, not a separately approved public-key encryption interface.

## Depends on

- [K-PKE, the public-key encryption scheme inside ML-KEM](k-pke.md)
- [ML-KEM byte encoding and seed-expansion conventions](ml-kem-byte-encoding.md)
- [ML-KEM input-validation predicates](ml-kem-input-validation.md)

## Sources

- National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, FIPS 203, August 13, 2024, §4.1, Eqs. (4.4)–(4.5), §5, Algorithms 13–15, §§6–7, Algorithms 16–21, and §3.3: <https://doi.org/10.6028/NIST.FIPS.203>.
