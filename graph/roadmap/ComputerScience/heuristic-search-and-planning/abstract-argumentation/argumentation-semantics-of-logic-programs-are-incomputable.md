# Argumentation semantics of logic programs are incomputable in general

The argumentation framework for negation as possibly infinite failure of a finite first-order normal logic program can have an undecidable set of arguments, preventing one algorithm from computing its extension semantics for every program.

**Lemma.** There is a fixed finite first-order definite logic program $P_f$ for which membership in $\mathrm{AR}_{\mathrm{pif}}(P_f)$ is undecidable.

**Theorem.** For this program $P_f$, each of the following problems is undecidable for a given ground literal: membership in the unique stable model, which is also the well-founded model; membership among the conclusions of the grounded extension of $\mathrm{AF}_{\mathrm{pif}}(P_f)$; and membership among the conclusions of a preferred extension of $\mathrm{AF}_{\mathrm{pif}}(P_f)$.

This is a statement about a finite first-order program with possibly infinite grounding. It does not contradict decision procedures for finite ground programs.

## Depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Stable models correspond to stable extensions of the program's argumentation framework](stable-models-correspond-to-stable-extensions.md)
- [The well-founded model corresponds to the grounded extension](well-founded-model-corresponds-to-grounded-extension.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)

## Proof depends on

- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)
- [Definite logic programs represent partial recursive functions](definite-logic-programs-represent-partial-recursive-functions.md)
- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Choose the partial recursive function $f(x)=0$ when the program numbered $x$ halts on input $x$, and leave $f(x)$ undefined otherwise. Represent $f$ by a finite definite program $P_f$. Then

$$
(\emptyset,p_f(s^x(0),0))\in\mathrm{AR}_{\mathrm{pif}}(P_f)
$$

exactly when program $x$ halts on input $x$, so the argument set is undecidable. The source's proof chooses only a non-total partial recursive function; that is insufficient because such a function can have a decidable graph, and the choice above supplies the required undecidable graph. For the definite program $P_f$, its stable model is unique and equals its well-founded model. The stable-model, grounded-extension and preferred-extension correspondences transfer the same membership obstruction to the three stated semantics.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1, Lemma 51 and Theorem 52 (p. 345). Lemma 51's proof reduces from a non-total partial recursive function; the reduction above makes the needed stronger choice of a function with undecidable graph. The representation theorem for definite programs used there is cited as Lloyd, *Foundations of Logic Programming*, Theorem 9.6.
