# Fitting's model corresponds to the grounded extension under finite failure

Fitting's three-valued model agrees with grounded argumentation semantics for the framework in which each ground clause is one argument.

For a partial interpretation $I$ of a finite first-order normal logic program $P$, define

$$
F_P(I)=\{k:\text{some ground clause with head }k\text{ has body true in }I\}
\cup\{\neg k:\text{every ground clause with head }k\text{ has body false in }I\}.
$$

Fitting's model $\mathrm{FM}_P$ is the least fixed point of $F_P$.

**Theorem.** If $\mathrm{GE}$ is the grounded extension of $\mathrm{AF}_{\mathrm{ff}}(P)$, then

$$
\mathrm{FM}_P=\{h:(K,h)\in\mathrm{GE}\text{ for some }K\}.
$$

## Depends on

- [Logic programs as argumentation under negation as finite failure](arguments-from-logic-programs-under-finite-failure.md)
- [Unfounded sets and the well-founded model of a logic program](unfounded-sets-and-the-well-founded-model.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)

## Proof depends on

- [Logic programs as argumentation under negation as finite failure](arguments-from-logic-programs-under-finite-failure.md)
- [Unfounded sets and the well-founded model of a logic program](unfounded-sets-and-the-well-founded-model.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)

## Proof outline

Let $F$ be the characteristic function of $\mathrm{AF}_{\mathrm{ff}}(P)$. Transfinite induction shows that, at every ordinal stage, the conclusions of the arguments in $F^\alpha(\emptyset)$ are exactly $F_P^\alpha(\emptyset)$. The equality is immediate at zero, preserved at successor stages by the definitions of attack and body truth, and preserved at limit stages by unions. The least fixed points therefore agree.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.2, p. 346: the operator $F_P$, the definition of Fitting's model, and Theorem 56 with its transfinite-induction proof.
