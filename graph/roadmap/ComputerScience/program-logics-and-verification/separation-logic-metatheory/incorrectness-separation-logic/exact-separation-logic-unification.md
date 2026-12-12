# Exact separation logic unification

*Exact separation logic* (ESL) establishes exact local specifications $(P)\, C\, (\mathrm{ok} : Q_{\mathrm{ok}},\, \mathrm{er} : Q_{\mathrm{er}})$ over extended heaps that simultaneously entail over-approximate separation-logic correctness and under-approximate incorrectness-separation-logic bug reachability.

An exact triple $(P)\, C\, (\mathrm{ok} : Q_{\mathrm{ok}},\, \mathrm{er} : Q_{\mathrm{er}})$ holds semantically iff the collecting post-images of $P$ match $Q_{\mathrm{ok}}$ and $Q_{\mathrm{er}}$ with equality:

$$\mathrm{post}_{\mathrm{ok}}(C)(P) = Q_{\mathrm{ok}} \qquad \text{and} \qquad \mathrm{post}_{\mathrm{er}}(C)(P) = Q_{\mathrm{er}}.$$

Under the ESL proof rules (using extended heaps, logical equivalence in consequence, and the exact frame rule), every derivable exact specification is sound and yields both views as immediate corollaries:

1. **Over-approximate projection**: if $Q_{\mathrm{er}} = \bot$, then the standard separation-logic triple $\{P\}\, C\, \{Q_{\mathrm{ok}}\}$ holds (absence of memory errors).
2. **Under-approximate projection**: both $[P]\, C\, [\mathrm{ok} : Q_{\mathrm{ok}}]$ and $[P]\, C\, [\mathrm{er} : Q_{\mathrm{er}}]$ hold in incorrectness separation logic (exact reachability of bugs whenever $Q_{\mathrm{er}}$ is satisfiable).

Consequently, a single library of exact function summaries supports both verification and no-false-positive bug finding without maintaining separate specification systems.

## Depends on

- [Incorrectness separation logic triples and rules](incorrectness-separation-logic-triples-and-rules.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Proof depends on

- [Soundness of incorrectness separation logic](soundness-of-incorrectness-separation-logic.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Sources

- P. Maksimović, C. Cronjäger, A. Lööw, J. Sutherland and P. Gardner, "Exact Separation Logic: Towards Bridging the Gap Between Verification and Bug-Finding", *Proceedings of ECOOP 2023*, LIPIcs 263, Schloss Dagstuhl, 2023, Article 19, [DOI 10.4230/LIPIcs.ECOOP.2023.19](https://doi.org/10.4230/LIPIcs.ECOOP.2023.19), Sections 3–5, Theorems 1 and 2.
