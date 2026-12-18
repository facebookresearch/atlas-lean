# SLH-DSA hypertree signatures

The hypertree of SLH-DSA has $d \ge 1$ layers of [XMSS trees](xmss-trees.md) of height $h' \ge 1$, total height $h = d \cdot h'$, with $h' \le 32$ and $h - h' \le 96$ so that leaf and tree indices fit the key-pair and tree-address fields of a full 32-byte address. For the SHA2 instantiations, whose compressed addresses use an 8-byte tree field and a 1-byte layer field, also require $h-h'\le64$ and $d\le256$; every parameter set in FIPS 205 Table 2 satisfies these bounds. Layer $d-1$ holds one tree, and layer $\ell$ holds $2^{(d-1-\ell) h'}$ trees. For a layer $\ell < d$ and a tree address $\tau < 2^{(d-1-\ell) h'}$, let $\mathrm{ADRS}_{\ell, \tau}$ be the address with layer address $\ell$, tree address $\tau$ and every other word zero, and let $\mathrm{root}(\ell, \tau) = \mathrm{xmss\_node}(\mathrm{SK.seed}, 0, h', \mathrm{PK.seed}, \mathrm{ADRS}_{\ell, \tau})$ be the root of that XMSS tree. The *hypertree public key* is $\mathrm{PK.root} = \mathrm{root}(d-1, 0)$. Addresses are passed by value; Section 4.2 of the source allows passing them by value or by reference.

**Index sequence.** For $\mathit{idx}_{tree} < 2^{h - h'}$ and $\mathit{idx}_{leaf} < 2^{h'}$, set $t_0 = \mathit{idx}_{tree}$, $l_0 = \mathit{idx}_{leaf}$ and, for $1 \le j < d$, $l_j = t_{j-1} \bmod 2^{h'}$ and $t_j = \lfloor t_{j-1} / 2^{h'} \rfloor$. The WOTS+ key with index $l_j$ in the XMSS tree $t_j$ of layer $j$ signs at that layer.

**Signing** (ht_sign, Algorithm 12). On an $n$-byte message $M$: $\Sigma_0 = \mathrm{xmss\_sign}(M, \mathrm{SK.seed}, l_0, \mathrm{PK.seed}, \mathrm{ADRS}_{0, t_0})$ and $r_0 = \mathrm{xmss\_pkFromSig}(l_0, \Sigma_0, M, \mathrm{PK.seed}, \mathrm{ADRS}_{0, t_0})$; for $j = 1, \dots, d-1$, $\Sigma_j = \mathrm{xmss\_sign}(r_{j-1}, \mathrm{SK.seed}, l_j, \mathrm{PK.seed}, \mathrm{ADRS}_{j, t_j})$ and, if $j < d-1$, $r_j = \mathrm{xmss\_pkFromSig}(l_j, \Sigma_j, r_{j-1}, \mathrm{PK.seed}, \mathrm{ADRS}_{j, t_j})$. The signature is $\Sigma_0 \Vert \cdots \Vert \Sigma_{d-1}$, of $d (h' + \mathrm{len}) n = (h + d \cdot \mathrm{len}) n$ bytes.

**Verification** (ht_verify, Algorithm 13). Given $M$, a $(h + d \cdot \mathrm{len}) n$-byte string split into $d$ consecutive blocks $\Sigma_j$ of $(h' + \mathrm{len}) n$ bytes, $\mathrm{PK.seed}$, the two indices and $\mathrm{PK.root}$: $\nu_0 = \mathrm{xmss\_pkFromSig}(l_0, \Sigma_0, M, \mathrm{PK.seed}, \mathrm{ADRS}_{0, t_0})$ and $\nu_j = \mathrm{xmss\_pkFromSig}(l_j, \Sigma_j, \nu_{j-1}, \mathrm{PK.seed}, \mathrm{ADRS}_{j, t_j})$ for $1 \le j < d$. Accept exactly when $\nu_{d-1} = \mathrm{PK.root}$.

In SLH-DSA the message signed by the hypertree is a [FORS public key](fors-few-time-signatures.md).

## Depends on

- [XMSS trees and authentication paths in SLH-DSA](xmss-trees.md)
- [SLH-DSA addresses and tweakable hash calls](slh-dsa-addresses-and-hash-calls.md)

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", Federal Information Processing Standards Publication 205, 2024, doi:10.6028/NIST.FIPS.205, <https://doi.org/10.6028/NIST.FIPS.205>: Section 4.2 (layer and tree addresses), Section 6 (Algorithms 9–11), Section 7 (Algorithms 12 and 13), Section 9.1 (Algorithm 18, lines 1–3), Section 11 (Table 2), Section 11.2 (compressed addresses).
