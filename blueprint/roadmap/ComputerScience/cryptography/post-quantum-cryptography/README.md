# Post-quantum cryptography

Post-quantum cryptography studies classical cryptographic algorithms against adversaries with quantum computation. A scheme's functional correctness, a reduction to a hardness assumption, and the assumption's resistance to quantum attacks are separate claims. Quantum communication protocols and quantum money belong to a different subject.

This reading path connects the mathematical foundations, security models and concrete schemes. The linked pages are the canonical statements; the path does not create second copies of them.

## Quantum attacks and security models

- [Quantum algorithms](../../quantum-algorithms/README.md), including Shor's order finding and Grover's search: why factoring-based and discrete-logarithm-based constructions need different assumptions, and why generic quantum search is not a blanket break of symmetric cryptography.
- [Quantum random oracle techniques](../security-games/quantum-random-oracle-techniques/README.md): superposition oracle access, quantum rewinding, measure-and-reprogram, and the distinction between classical and quantum random-oracle proofs.

## Lattice-based key establishment

- [Lattice problems, Gaussian distributions and trapdoors](../public-key/lattice-and-code-based-cryptography/README.md): LWE, Module-LWE, SIS, noise distributions and the algebra used by encryption.
- [Worst-case to average-case lattice reductions](../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/README.md): reductions with their parameter and distribution hypotheses, not unconditional hardness proofs.
- [ML-KEM](../public-key/lattice-and-code-based-cryptography/ml-kem/README.md): K-PKE, encodings, input checks, the full key-encapsulation mechanism and conditional decryption correctness, following FIPS 203.
- [Fujisaki–Okamoto KEM transforms](../public-key/chosen-ciphertext-security/fujisaki-okamoto-kem-transforms/README.md): chosen-ciphertext security and implicit rejection. A classical-ROM theorem is not automatically a QROM theorem.

## Post-quantum signatures

- [ML-DSA algorithms](../signatures-and-protocols/post-quantum-signatures/ml-dsa-signatures/README.md) and [ML-DSA security](../signatures-and-protocols/post-quantum-signatures/ml-dsa-security/README.md): module-lattice arithmetic, signing, verification, and the assumptions of the security reductions.
- [SLH-DSA](../signatures-and-protocols/post-quantum-signatures/slh-dsa-signatures/README.md): addressed hashes, WOTS+, XMSS, FORS and hypertree composition, leading to the complete FIPS 205 signature scheme. Correct reconstruction is separate from unforgeability.
- [Falcon verification](../public-key/lattice-and-code-based-cryptography/code-and-lattice-based-schemes/falcon-signature-verification.md), [oil-and-vinegar signatures](../signatures-and-protocols/post-quantum-signatures/uov-signatures/README.md), and [VOLE-in-the-head signatures](../signatures-and-protocols/post-quantum-signatures/vole-in-the-head/README.md): additional constructions, each with its own assumptions and attack surface.

## Codes and isogenies

- [HQC encryption](../public-key/lattice-and-code-based-cryptography/hqc-encryption/README.md): quasi-cyclic codes, fixed-weight sampling, error correction and decryption failure.
- [Isogeny and lattice foundations](../public-key/isogeny-and-lattice-foundations/README.md): supersingular isogenies, quaternion orders, and the distinction between a hard-problem candidate and a secure protocol. The [SIDH attack and SQIsign pages](../public-key/isogeny-and-lattice-foundations/sidh-attacks-and-sqisign/README.md) keep broken constructions and different isogeny-based protocols separate.

## Sources

- National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, FIPS 203, August 13, 2024: <https://doi.org/10.6028/NIST.FIPS.203>.
- National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature Standard*, FIPS 205, August 13, 2024: <https://doi.org/10.6028/NIST.FIPS.205>.
- Each linked mathematical page identifies the sources for its own definitions and results.
