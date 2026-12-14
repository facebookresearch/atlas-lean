# Abstract argumentation

Abstract argumentation frameworks and their preferred, stable and grounded extensions, together with the two constructions that turn a normal logic program into an argumentation framework and recover stable, well-founded, Clark-completion and Fitting semantics.

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Fundamental lemma of abstract argumentation](fundamental-lemma-of-abstract-argumentation.md)
- [The admissible sets of an argumentation framework form a complete partial order](admissible-sets-form-a-complete-partial-order.md)
- [Every argumentation framework has a preferred extension](argumentation-frameworks-have-preferred-extensions.md)
- [Stable extensions: their characterization, and stable implies preferred](stable-extensions-are-preferred-extensions.md)
- [The characteristic function of an argumentation framework is monotone](characteristic-function-of-an-argumentation-framework.md)
- [Complete extensions are the conflict-free fixed points of the characteristic function](complete-extensions-are-the-fixed-points-of-the-characteristic-function.md)
- [Preferred extensions are complete extensions](preferred-extensions-are-complete-extensions.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)
- [The complete extensions form a complete semilattice](complete-extensions-form-a-complete-semilattice.md)
- [The characteristic function of a finitary argumentation framework is $\omega$-continuous](characteristic-function-is-omega-continuous-for-finitary-frameworks.md)
- [Well-founded argumentation frameworks have exactly one complete extension](well-founded-frameworks-have-exactly-one-complete-extension.md)
- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Stable models correspond to stable extensions of the program's argumentation framework](stable-models-correspond-to-stable-extensions.md)
- [Unfounded sets and the well-founded model of a logic program](unfounded-sets-and-the-well-founded-model.md)
- [The well-founded model corresponds to the grounded extension](well-founded-model-corresponds-to-grounded-extension.md)
- [Definite logic programs represent partial recursive functions](definite-logic-programs-represent-partial-recursive-functions.md)
- [A definite logic program can have an undecidable argument set](argument-set-of-a-definite-logic-program-can-be-undecidable.md)
- [Argumentation semantics of logic programs are incomputable in general](argumentation-semantics-of-logic-programs-are-incomputable.md)
- [Logic programs as argumentation under negation as finite failure](arguments-from-logic-programs-under-finite-failure.md)
- [Models of Clark's completion correspond to stable extensions under finite failure](clark-completion-models-correspond-to-stable-extensions.md)
- [Fitting's model corresponds to the grounded extension under finite failure](fitting-model-corresponds-to-grounded-extension.md)

## Examples and limits

- In the Nixon diamond the two preferred extensions $\{A\}$ and $\{B\}$ are also the stable extensions.
- The framework of the logic program $p\leftarrow\mathrm{not}\ p$ is of the self-attacking kind, so stable semantics is undefined for it while preferred semantics is not (Dung 1995, §2.3, footnote 7, p. 331).
- For a cooperative n-person game, taking imputations as arguments and domination as attack, the von Neumann–Morgenstern solutions are exactly the stable extensions (Dung 1995, §3.1, Theorem 37); since Lucas constructed a ten-person game with no such solution, stable extensions need not exist even for meaningful frameworks, whereas preferred extensions always do. Stable extensions also capture solutions of the stable marriage problem (§3.2, Theorem 39) and, for frameworks built from default theories, Reiter's extensions (§4.1, Theorem 43, pp. 340–341).

The game-theoretic and default-logic correspondences are cited only; each would need pages of its own (n-person cooperative games and stable solutions; Reiter default extensions).
