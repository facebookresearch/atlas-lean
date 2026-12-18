# Box and diamond are dual in differential dynamic logic

Let the continuous [evolutions](../../../Logic/not-yet-classified/part-03/basic/evolution.md) of [hybrid programs](hybrid-programs-and-differential-dynamic-logic-semantics.md) be interpreted by any evolution semantics, with the discrete constructs interpreted as usual. For every [hybrid program](../../../Logic/not-yet-classified/part-03/basic/program.md) $\alpha$, every [formula](../../../Logic/not-yet-classified/part-03/basic/formula.md) $P$ of differential dynamic logic and every [state](../../../Logic/not-yet-classified/part-03/basic/state.md) $s$, $\langle \alpha \rangle P$ holds at $s$ if and only if $\neg [\alpha] \neg P$ holds at $s$.

## Related topics

- [Duality as a valid formula](../../../Logic/not-yet-classified/part-03/basic/valid-dual.md): for every evolution semantics, every hybrid program $\alpha$ and every formula $P$, the formula $\langle \alpha \rangle P \leftrightarrow \neg [\alpha] \neg P$ holds at every state.

## Sources

- A. Platzer, *Logical Foundations of Cyber-Physical Systems*, Springer, 2018. Background reference.
- A. Platzer, *Overview of Logical Foundations of Cyber-Physical Systems*, arXiv:1910.11232, Fig. 2 (the diamond axiom). The source states the axiom for the semantics of differential equations; the form for any evolution semantics is derived here.
