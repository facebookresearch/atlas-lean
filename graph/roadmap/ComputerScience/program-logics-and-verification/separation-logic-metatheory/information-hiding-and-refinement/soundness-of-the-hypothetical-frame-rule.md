# Soundness of the hypothetical frame rule

If the module invariant $R$ is a precise predicate whose free program variables are not modified by client command $C$, then the hypothetical frame rule is semantically sound: every valid client specification $\Gamma \vdash \{P\}\, C\, \{Q\}$ remains valid under $\Gamma \otimes R$ with pre- and postcondition framed by $R$.

Specifically, interpret $\Gamma \models \{P\}\, C\, \{Q\}$ to mean that for every procedure environment $\eta$ whose interpretations are local (safety-monotone and framing) relations satisfying every triple in $\Gamma$, the command $C$ under $\eta$ satisfies $\{P\}\, C\, \{Q\}$. Assume:

1. $R$ is a *precise* assertion (in every heap $h$, at most one subheap satisfies $R$);
2. $\mathrm{Modifies}(C) \cap \mathrm{FV}(R) = \emptyset$;
3. every concrete procedure implementation in $\eta$ satisfies the extended specification $\Gamma \otimes R$ and preserves locality.

Then $\Gamma \models \{P\}\, C\, \{Q\}$ implies $\Gamma \otimes R \models \{P \ast R\}\, C\, \{Q \ast R\}$. Precision of $R$ is essential: without it, separating conjunction fails to distribute over intersections of candidate module footprints, allowing a client that branches on heap ownership to violate framing across nested calls.

## Depends on

- [Hypothetical frame rule and module invariants](hypothetical-frame-rule-and-module-invariants.md)
- [Precise predicates](../abstract-separation-logic/precise-predicates.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Proof depends on

- [Hypothetical frame rule and module invariants](hypothetical-frame-rule-and-module-invariants.md)
- [Precise predicates](../abstract-separation-logic/precise-predicates.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Sources

- L. Birkedal, N. Torp-Smith and H. Yang, "Semantics of Separation-Logic Typing and Higher-Order Frame Rules for Algol-like Languages", *Logical Methods in Computer Science* 2(5:1), 2006, pp. 1–33, [DOI 10.2168/LMCS-2(5:1)2006](https://doi.org/10.2168/LMCS-2(5:1)2006), Theorem 18 and Section 4.
