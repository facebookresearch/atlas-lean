# Separation between classical and quantum random oracle security

Security in the classical random oracle model does not imply post-quantum security in the quantum random oracle model: there exist protocols secure against all classical-query adversaries yet broken by a polynomial-time quantum superposition query adversary.

Let $\mathcal{H}_\lambda$ be the family of all functions $H : \{0, 1\}^{n(\lambda)} \to \{0, 1\}^{m(\lambda)}$ modeled as a random oracle, and compare security against quantum polynomial-time adversaries restricted to classical oracle queries (classical ROM) versus quantum superposition query access $|x\rangle|y\rangle \mapsto |x\rangle|y \oplus H(x)\rangle$ (QROM).

**Theorem (Boneh et al.; Yamakawa–Zhandry).**

1. (*Timing-model separation, Boneh et al.*) In a synchronous timing model where the verifier enforces a response-time threshold calibrated between quantum and classical collision-finding query complexities, there exists an identification protocol secure against classical-query adversaries in the ROM yet broken in the QROM.
2. (*Separation under QLWE, Yamakawa–Zhandry*) Assuming the quantum hardness of Learning With Errors (QLWE), there exist a digital signature scheme that is EUF-CMA secure against quantum adversaries in the ROM but not 1-EUF-CMA secure in the QROM, and a public-key encryption scheme that is IND-CCA secure against quantum adversaries in the ROM but not 1-IND-CCA secure in the QROM (Corollaries 3.10 and 3.14 of the full version).

Thus no completely general lifting theorem carries arbitrary classical ROM security proofs into the QROM, even though Yamakawa–Zhandry also prove positive lifting theorems for restricted classes such as Fiat–Shamir and Full-Domain-Hash signatures.

## Proof sketch

In Boneh et al. (ASIACRYPT 2011), the protocol exploits the polynomial separation between quantum collision finding ($O(2^{m/3})$ queries) and classical collision finding ($\Omega(2^{m/2})$ queries) inside a timed challenge window that rejects classical-access provers. In Yamakawa–Zhandry (EUROCRYPT 2021), the authors introduce a *Proof of Quantum Access to a Random Oracle (PoQRO)*, show that the Brakerski et al. proof of quantumness yields a secret-key PoQRO under QLWE, and embed a PoQRO-gated trapdoor into standard post-quantum signature and PKE schemes: a QROM adversary uses superposition queries to produce a valid PoQRO proof and recover the secret, whereas soundness of PoQRO ensures any classical-query quantum adversary triggers the trapdoor with only negligible probability.

## Depends on

- [The quantum random oracle model](quantum-random-oracle-model.md)
- [Output distribution in the random-oracle model](../the-random-oracle-model/eval.md)

## Proof depends on

- [The quantum random oracle model](quantum-random-oracle-model.md)
- [Output distribution in the random-oracle model](../the-random-oracle-model/eval.md)
- [Measure-and-reprogram for quantum random oracles](measure-and-reprogram.md)

## Sources

- D. Boneh, Ö. Dagdelen, M. Fischlin, A. Lehmann, C. Schaffner, and M. Zhandry, "Random Oracles in a Quantum World", *ASIACRYPT 2011*, LNCS 7073, Section 3 ([DOI 10.1007/978-3-642-25385-0_3](https://doi.org/10.1007/978-3-642-25385-0_3)).
- T. Yamakawa and M. Zhandry, "Classical vs Quantum Random Oracles", *EUROCRYPT 2021*, LNCS 12697 ([DOI 10.1007/978-3-030-77886-6_20](https://doi.org/10.1007/978-3-030-77886-6_20)); full version, IACR ePrint 2020/1270, Section 3, Corollaries 3.10 and 3.14.
