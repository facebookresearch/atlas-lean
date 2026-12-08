# Action-friendly modal logics

Fix the agents and letters of epistemic action logic. A base logic $L$ is *action-friendly* with respect to a class $\mathcal C$ of epistemic models and a restriction on the action models when all of the following hold:

1. $L$ is presented as a normal multi-modal calculus in the action-free language, with one operator $K_a$ per agent. Its axiom schemes are the classical propositional schemes, $K_a(F\to H)\to(K_aF\to K_aH)$ for each agent, and any further schemes specified in the presentation of $L$. Appendix D lists the optional schemes T ($K_aF\to F$), D ($\neg K_a\bot$), 4 ($K_aF\to K_aK_aF$), and 5 ($\neg K_aF\to K_a\neg K_aF$), each of which may be included for one or more agents. The only inference rules are modus ponens (from $F$ and $F\to H$, infer $H$) and modal necessitation (from $F$, infer $K_aF$ for any agent $a$). An $L$-theorem is an action-free formula derivable from instances of those schemes by these two rules.
2. $L$ is sound and complete for the pointed models $(M,w)$ with $M\in\mathcal C$ and $w$ a world of $M$: an action-free formula is an $L$-theorem exactly when it is true at all such points.
3. The restriction specifies which action models may occur in the action model extension $\mathcal L_L$ of the language. The class $\mathcal C$ is closed under product update with executable action models of the permitted form: whenever $M\in\mathcal C$ and a permitted $A$ is executable in $M$, then $M[A]\in\mathcal C$.

## Depends on

- [Formulas of epistemic action logic](formula.md)
- [Satisfaction in epistemic action logic](satisfaction.md)
- [Product update by an action model](product-update.md)
- [Validity in an epistemic model](../epistemic-logic/valid.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, [§3.3, “Action-friendly logic”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi) and [Appendix D, “Normal modal logic”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-D-normal-ML.html).
