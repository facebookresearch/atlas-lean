# Soundness of incorrectness separation logic

Every triple $[P]\, C\, [\varepsilon : Q]$ derivable in incorrectness separation logic is semantically valid over extended heaps; in particular, whenever $[P]\, C\, [\mathrm{er} : Q]$ is derivable and $Q$ is satisfiable, there exists a concrete initial state satisfying $P$ from which $C$ triggers a genuine memory error (no false positives).

The proof proceeds by structural induction on derivations, anchored by *backward locality* of primitive heap commands on extended heaps: if $(C, s, h_1 \bullet h_2) \Downarrow (\varepsilon, s', h')$ and $(C, s, h_1)$ does not abort due to missing ownership of a cell owned by $h_2$, then $h'$ decomposes as $h'_1 \bullet h_2$ with $(C, s, h_1) \Downarrow (\varepsilon, s', h'_1)$—and crucially, because deallocation writes a tombstone $\bot$ rather than shrinking $\mathrm{dom}(h_1)$, any extended state $(s', h'_1 \bullet h_2) \models Q \ast R$ has its pre-state $(s, h_1 \bullet h_2)$ well-defined whenever $(s, h_1) \models P$ and $(s, h_2) \models R$. Sequential composition short-circuits on $\mathrm{er}$ exits, ensuring error witnesses are preserved across enclosing contexts.

## Depends on

- [Incorrectness separation logic triples and rules](incorrectness-separation-logic-triples-and-rules.md)
- [Negative heap assertions and exact heaps](negative-heap-assertions-and-exact-heaps.md)

## Proof depends on

- [Incorrectness separation logic triples and rules](incorrectness-separation-logic-triples-and-rules.md)
- [Negative heap assertions and exact heaps](negative-heap-assertions-and-exact-heaps.md)

## Sources

- P. Maksimović, C. Cronjäger, A. Lööw, J. Sutherland and P. Gardner, "Exact Separation Logic: Towards Bridging the Gap Between Verification and Bug-Finding", *Proceedings of ECOOP 2023*, LIPIcs 263, Schloss Dagstuhl, 2023, Article 19, [DOI 10.4230/LIPIcs.ECOOP.2023.19](https://doi.org/10.4230/LIPIcs.ECOOP.2023.19), Section 4, Theorem 1.
- F. Ascari, R. Bruni, R. Gori and F. Ranzato, "Sufficient Incorrectness Logic: SIL and Separation SIL", *Proceedings of the ACM on Programming Languages* 9(POPL), 2025, Article 18, [DOI 10.1145/3704854](https://doi.org/10.1145/3704854), Section 6.
