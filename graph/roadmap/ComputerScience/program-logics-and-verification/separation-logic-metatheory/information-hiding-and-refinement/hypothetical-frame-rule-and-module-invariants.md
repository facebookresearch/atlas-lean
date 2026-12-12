# Hypothetical frame rule and module invariants

The *hypothetical frame rule* generalizes the ordinary separation-logic frame rule to higher-order procedures and modules, allowing a module's internal heap invariant $R$ to be hidden from client code while remaining preserved across every call to the module's interface.

Consider Hoare judgments $\Gamma \vdash \{P\}\, C\, \{Q\}$ relative to a procedure specification context $\Gamma = \{P_1\}\, k_1\, \{Q_1\}, \dots, \{P_n\}\, k_n\, \{Q_n\}$. For an assertion $R$ representing a module's private resource invariant, define the framed context $\Gamma \otimes R$ by conjoining $R$ spatially to every assumption in $\Gamma$:

$$\Gamma \otimes R = \{P_1 \ast R\}\, k_1\, \{Q_1 \ast R\}, \dots, \{P_n \ast R\}\, k_n\, \{Q_n \ast R\}.$$

The *hypothetical frame rule* states that whenever $\mathrm{Modifies}(C) \cap \mathrm{FV}(R) = \emptyset$ and every procedure $k_i$ respects the hidden footprint of $R$,

$$\frac{\Gamma \vdash \{P\}\, C\, \{Q\}}{\Gamma \otimes R \vdash \{P \ast R\}\, C\, \{Q \ast R\}}.$$

Intuitively, client code $C$ is verified against the abstract specification $\Gamma$ without mentioning the internal representation $R$, while each concrete module implementation $k_i$ establishes $\{P_i \ast R\}\, k_i\, \{Q_i \ast R\}$ and maintains $R$ privately across calls.

## Depends on

- [Precise predicates](../abstract-separation-logic/precise-predicates.md)
- [Frame rule soundness is equivalent to safety monotonicity and the frame property](../operational-locality/frame-rule-soundness-and-operational-locality.md)

## Proof depends on

None.

## Sources

- L. Birkedal, N. Torp-Smith and H. Yang, "Semantics of Separation-Logic Typing and Higher-Order Frame Rules for Algol-like Languages", *Logical Methods in Computer Science* 2(5:1), 2006, pp. 1–33, [DOI 10.2168/LMCS-2(5:1)2006](https://doi.org/10.2168/LMCS-2(5:1)2006), Sections 2 and 4.
- M. J. Parkinson and G. M. Bierman, "Separation Logic and Abstraction", *Proceedings of POPL 2005*, ACM, 2005, pp. 247–258, [DOI 10.1145/1040305.1040326](https://doi.org/10.1145/1040305.1040326), Sections 2–4.
