# SLH-DSA addresses and tweakable hash calls

SLH-DSA separates its hash calls by an *address* $\mathrm{ADRS}$. A canonical address has one of seven types, each with its own payload of 32-bit words; the layer address is a 32-bit word and the tree address a 96-bit word, and the three FORS types carry no layer, which is taken to be zero:

| type | code | layer | payload words |
|---|---|---|---|
| WOTS+ hash | 0 | $\ell$ | key pair, chain address, hash address |
| WOTS+ public key | 1 | $\ell$ | key pair, $0$, $0$ |
| tree | 2 | $\ell$ | $0$, tree height, tree index |
| FORS tree | 3 | $0$ | key pair, tree height, tree index |
| FORS roots | 4 | $0$ | key pair, $0$, $0$ |
| WOTS+ PRF | 5 | $\ell$ | key pair, chain address, $0$ |
| FORS PRF | 6 | $0$ | key pair, $0$, tree index |

The **32-byte encoding** of an address is the bit string, most significant bits first, of its 32-bit layer address, its 96-bit tree address, its one-byte type code extended with three leading zero bytes to 32 bits, and its three payload words in the order of the table: 256 bits in all, read as 32 bytes in big-endian order.

## Remarks

The source's claims beyond the statement above have pages of their own: the [32-byte encoding is injective](../slh-dsa-addresses-and-tweakable-hash-calls/encode-injective.md) and [distinct address types have distinct codes](../slh-dsa-addresses-and-tweakable-hash-calls/code-injective.md); the SHA-2 instances use a [22-byte compressed encoding](../slh-dsa-addresses-and-tweakable-hash-calls/encode-compressed-eq.md) with an 8-bit layer, a 64-bit tree address and a one-byte type code; and the keyed functions — the tweakable hashes $\mathbf F$, $\mathbf H$ and $\mathbf T_\ell$, the secret-key PRF and the message functions $\mathrm{PRF}_{msg}$ and $H_{msg}$ — are [instantiated with SHAKE256](../slh-dsa-addresses-and-tweakable-hash-calls/shake-eq.md), with [SHA-256 and HMAC-SHA-256 for the 128-bit security parameter sets](../slh-dsa-addresses-and-tweakable-hash-calls/sha2-128-eq.md), and with [SHA-256 and SHA-512 for the 192- and 256-bit ones](../slh-dsa-addresses-and-tweakable-hash-calls/sha2-192-256-eq.md).

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", FIPS 205, 2024, <https://doi.org/10.6028/NIST.FIPS.205>, Section 4.2, Figures 2–9 (addresses), Section 4.1 and Sections 11.1–11.2.2, Figure 18 (hash calls and the compressed address).
- Andreas Hülsing and Mikhail Kudinov, "Recovering the Tight Security Proof of SPHINCS+", Cryptology ePrint Archive, Paper 2022/346, 2022.
