# Perfect non-interactive zero-knowledge for NP

Groth, Ostrovsky and Sahai gave the first perfect non-interactive zero-knowledge arguments for circuit satisfiability, and perfectly sound computational NIZK proofs, from pairing assumptions with constant-size reference strings.

**Theorem (Groth–Ostrovsky–Sahai, 2012).** Assume the subgroup decision assumption holds in a composite-order bilinear group (or the decision linear assumption in a prime-order bilinear group). Then circuit satisfiability, and hence every NP language, has (a) a non-interactive zero-knowledge proof system in the common reference string model that is perfectly complete, perfectly sound and computationally zero knowledge, and (b) a non-interactive argument system that is perfectly complete, computationally sound and perfectly zero knowledge; the common reference string consists of a constant number of group elements, and proofs consist of $O(\lvert C \rvert)$ group elements for a circuit $C$. The two systems differ only in the distribution of the common reference string. Variants yield universally composable NIZK and non-interactive zaps.

## Expansion

The common reference string specifies a homomorphic commitment scheme with two indistinguishable modes: perfectly binding (when the key lies in a subgroup) and perfectly hiding (when it generates the whole group). The prover commits to every wire value and proves, using the bilinear map, that each committed value is a bit and that each NAND gate is satisfied, through algebraic relations among commitments. Perfect soundness holds in the binding mode, and perfect zero knowledge in the hiding mode, where the simulator can open commitments to both bits.

Key unstated prerequisites needed before this node is ready for formalization:

- Bilinear groups and the subgroup decision or decision linear assumptions.
- Homomorphic dual-mode commitments.
- Non-interactive zero-knowledge proofs and arguments in the common reference string model.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Pairing-based assumptions: BDH and t-SDH](../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- J. Groth, R. Ostrovsky and A. Sahai, "New Techniques for Noninteractive Zero-Knowledge", J. ACM 59(3) (2012), 1–35, [https://doi.org/10.1145/2220357.2220358](https://doi.org/10.1145/2220357.2220358) (main theorems on NIZK proofs and arguments for circuit satisfiability).
