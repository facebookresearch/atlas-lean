# Argumentation semantics of logic programs are incomputable in general

A single finite first-order definite logic program already makes stable, well-founded, grounded and preferred-extension membership undecidable.

**Theorem.** There are a fixed finite first-order definite logic program $P_f$ and a set $M$ of ground atoms such that $M$ is the unique stable model of $P_f$, the well-founded model of $P_f$ is the set of ground literals $M\cup\neg C_M$, and $\mathrm{AF}_{\mathrm{pif}}(P_f)$ has a unique preferred extension. Each of the following problems is undecidable:

1. given a ground atom $a$, decide whether $a\in M$;
2. given a ground literal $\ell$, decide whether $\ell\in M\cup\neg C_M$, equivalently whether $\ell$ is the conclusion of an argument in the grounded extension of $\mathrm{AF}_{\mathrm{pif}}(P_f)$;
3. given a ground literal $\ell$, decide whether $\ell$ is the conclusion of an argument in the unique preferred extension of $\mathrm{AF}_{\mathrm{pif}}(P_f)$.

## Depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Stable models correspond to stable extensions of the program's argumentation framework](stable-models-correspond-to-stable-extensions.md)
- [Unfounded sets and the well-founded model of a logic program](unfounded-sets-and-the-well-founded-model.md)
- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A definite logic program can have an undecidable argument set](argument-set-of-a-definite-logic-program-can-be-undecidable.md)
- [Stable models correspond to stable extensions of the program's argumentation framework](stable-models-correspond-to-stable-extensions.md)
- [The well-founded model corresponds to the grounded extension](well-founded-model-corresponds-to-grounded-extension.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)
- [Least Herbrand model of a definite logic program](../../programming-language-semantics/effects-modules-and-logic-programming/least-herbrand-model-of-a-definite-logic-program.md)

## Proof outline

Use the program $P_f$ from Dung's Lemma 51. Because $P_f$ is definite, the positive arguments of $\mathrm{AF}_{\mathrm{pif}}(P_f)$ have empty support and are unattacked; they attack only the singleton negative argument for the same atom. The framework is therefore well-founded, so its grounded, preferred and stable extensions coincide and are unique. If $M$ is the least Herbrand model of $P_f$, the program's reduct is itself, so $M$ is its unique stable model and $M\cup\neg C_M$ is its well-founded model. The ground atoms used in the undecidability reduction belong to $M$ exactly when their empty-support arguments exist. The two correspondence theorems then transfer this obstruction to the well-founded, grounded and unique preferred-extension conclusion sets.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1, Theorem 52 (p. 345).
