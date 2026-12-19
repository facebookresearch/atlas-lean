# Compositional soundness of hierarchical ZK circuit compilers and gadget libraries

End-to-end zero-knowledge circuit assurance requires modular assumption-guarantee composition of sub-circuit specifications across range, lookup, and non-native gadgets, coupled with semantics-preserving compilation to R1CS/Plonkish and strong Fiat–Shamir backends.

Consider a hierarchical zero-knowledge circuit program built by composing sub-circuits $\mathcal{C}_1, \dots, \mathcal{C}_k$ (each equipped with input precondition $P_i$, output postcondition $Q_i$, and verified soundness/completeness $\mathrm{IO}_{P_i}(\mathcal{C}_i) = S_i$) into a top-level constraint system $\mathcal{C}$ compiled to R1CS, Plonkish, or CCS and proved with a Fiat–Shamir compiled polynomial IOP.

**Theorem (Modular ZK circuit composition principle).**

1. **Gadget-level assumption-guarantee composition:** If every instantiated sub-circuit $\mathcal{C}_i$ is complete and sound for its relational contract $(P_i, Q_i)$, every shared wire connection satisfies the callee's input precondition $P_i$ under the caller's upstream constraints (for example, enforcing $a, b < 2^k$ before invoking `LessThan(k)` or enforcing $n < p$ before invoking LogUp), and no witness-only assignment is left unconstrained, then the composite constraint system $\mathcal{C}$ is complete and sound for the composite specification $S$.
2. **End-to-end stack composition:** Combining circuit-level soundness ($\mathrm{IO}(\mathcal{C}) \subseteq S$) with knowledge soundness of the polynomial IOP, binding of the polynomial commitment scheme, and strong Fiat–Shamir transcript soundness yields a complete end-to-end reduction from forging an invalid statement $x \notin L_S$ to breaking either the commitment scheme or the random oracle.

## Expansion

The square-root hint relation gives a concrete example of the distinction between witness generation and constraint emission. The general development still requires wire-linking and precondition-discharge rules for components with disjoint auxiliary witnesses; preservation of soundness and completeness through lowering, including linear inlining and Plonkish layout; explicit field-parameter bounds for lookup multiplicities and non-native limbs; and a machine-checked reduction connecting circuit soundness, polynomial-IOP knowledge soundness, commitment binding, and strong Fiat–Shamir.

## Depends on

- [Determinism plus completeness implies functional circuit soundness](under-constrained-vs-over-constrained-witness-separation.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)
- [Soundness of the bounded LessThan comparison gadget over a prime field](field-comparison-and-less-than-gadget-soundness.md)
- [Soundness of CRT and schoolbook non-native modular multiplication gadgets](non-native-multiplication-gadget-soundness.md)
- [Soundness of chunked lookup-table range checks](lookup-based-range-check-soundness.md)
- [Round-by-round soundness of multi-round Fiat–Shamir transcripts](state-restoration-soundness-of-algebraic-iops.md)
- [Symbolic and SMT uniqueness verification for arithmetic circuits](symbolic-and-smt-uniqueness-verification.md)
- [Constraint relation for a square-root hint followed by scaling](square-root-hint-constraint-relation.md)

## Proof depends on

- [Determinism plus completeness implies functional circuit soundness](under-constrained-vs-over-constrained-witness-separation.md)
- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)
- [Soundness of CRT and schoolbook non-native modular multiplication gadgets](non-native-multiplication-gadget-soundness.md)
- [Soundness of chunked lookup-table range checks](lookup-based-range-check-soundness.md)
- [Round-by-round soundness of multi-round Fiat–Shamir transcripts](state-restoration-soundness-of-algebraic-iops.md)

## Sources

- S. Chaliasos, J. Ernstberger, D. Theodore, D. Wong, M. Jahanara, and B. Livshits, "SoK: What Don't We Know? Understanding Security Vulnerabilities in SNARKs", *USENIX Security Symposium 2024*, Sections 3–5 ([USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/chaliasos)).
- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 3 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
- Q. Dao, J. Miller, O. Wright, and P. Grubbs, "Weak Fiat–Shamir Attacks on Modern Proof Systems", *2023 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2023, Section VI ([DOI 10.1109/SP46215.2023.10179408](https://doi.org/10.1109/SP46215.2023.10179408)).
