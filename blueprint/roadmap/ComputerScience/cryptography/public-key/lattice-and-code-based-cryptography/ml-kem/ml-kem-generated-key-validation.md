# Generated ML-KEM keys pass the input checks

Fix one ML-KEM parameter set. If internal key generation on 32-byte seeds $d,z$ returns $(ek,dk)$, then $ek$ passes the encapsulation-key check. Moreover, for every byte string $c$ of length $32(d_uk+d_v)$, the pair $(dk,c)$ passes the decapsulation-input check.

This result concerns syntactic validity of generated keys. It makes no assertion that every such $c$ encapsulates a chosen key, that decryption never fails, or that a key passing the checks must have been honestly generated.

## Proof sketch

K-PKE.KeyGen encodes each public polynomial with $\mathrm{ByteEncode}_{12}$, using canonical residues modulo $3329$, and appends a 32-byte seed. Encoding after decoding therefore leaves each block unchanged. ML-KEM.KeyGen_internal concatenates the K-PKE secret key, the encapsulation key, its hash, and the 32-byte rejection seed in exactly the layout used by the checker. The key lengths and hash equality follow from that construction; the ciphertext length is the stated hypothesis.

## Depends on

- [ML-KEM key generation, encapsulation and decapsulation](ml-kem-scheme.md)
- [ML-KEM input-validation predicates](ml-kem-input-validation.md)

## Proof depends on

- [ML-KEM byte encoding and seed-expansion conventions](ml-kem-byte-encoding.md)

## Sources

- National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, FIPS 203, August 13, 2024, §4.2.1, Algorithms 5–6, §5.1, Algorithm 13, §6.1, Algorithm 16, and §§7.2–7.3. The claim is the input-check consequence of these algorithms: <https://doi.org/10.6028/NIST.FIPS.203>.
