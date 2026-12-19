# Incorrectness separation logic triples and rules

*Incorrectness separation logic* (ISL) combines under-approximate program logic with local heap reasoning over extended heaps, using triples $[P]\, C\, [\varepsilon : Q]$ ($\varepsilon \in \{\mathrm{ok}, \mathrm{er}\}$) to prove reachability of both normal states and memory-error states compositionally.

An ISL triple $[P]\, C\, [\varepsilon : Q]$ is *valid* if every extended store-heap pair $\sigma' \in Q$ is reachable from some $\sigma \in P$ by executing $C$ to exit condition $\varepsilon$:

$$Q \subseteq \mathrm{post}_{\varepsilon}(C)(P) = \{\sigma' : \exists \sigma \in P,\; (C, \sigma) \Downarrow (\varepsilon, \sigma')\}.$$

The proof system reverses the rule of consequence relative to Hoare logic—allowing *dropping disjuncts* in the postcondition ($Q' \models Q$) and *weakening* the precondition ($P \models P'$)—and provides local small axioms over extended heaps:

- **Disposal**: $[x \mapsto v]\, \mathrm{free}(x)\, [\mathrm{ok} : x \not\mapsto]$;
- **Use-after-free / null dereference error**: $[x \not\mapsto]\, [x] := v\, [\mathrm{er} : x \not\mapsto]$ and $[x = \mathrm{null}]\, [x] := v\, [\mathrm{er} : x = \mathrm{null}]$;
- **Under-approximate frame rule**: from $[P]\, C\, [\varepsilon : Q]$ with $\mathrm{Modifies}(C) \cap \mathrm{FV}(R) = \emptyset$, infer $[P \ast R]\, C\, [\varepsilon : Q \ast R]$.

## Depends on

- [Negative heap assertions and exact heaps](negative-heap-assertions-and-exact-heaps.md)
- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Proof depends on

None.

## Sources

- P. Maksimović, C. Cronjäger, A. Lööw, J. Sutherland and P. Gardner, "Exact Separation Logic: Towards Bridging the Gap Between Verification and Bug-Finding", *Proceedings of ECOOP 2023*, LIPIcs 263, Schloss Dagstuhl, 2023, Article 19, [DOI 10.4230/LIPIcs.ECOOP.2023.19](https://doi.org/10.4230/LIPIcs.ECOOP.2023.19), Sections 3–4.
- F. Ascari, R. Bruni, R. Gori and F. Ranzato, "Sufficient Incorrectness Logic: SIL and Separation SIL", *Proceedings of the ACM on Programming Languages* 9(POPL), 2025, Article 18, [DOI 10.1145/3704854](https://doi.org/10.1145/3704854), Sections 2 and 6.
