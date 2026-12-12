# Argumentation semantics of logic programs are incomputable in general

The argumentation framework for negation as possibly infinite failure can have an undecidable set of arguments, preventing an algorithm from computing its extension semantics for every logic program.

**Lemma.** There is no algorithm that, for every normal logic program $P$ and pair $(K,k)$, always terminates and decides whether $(K,k)$ belongs to $\mathrm{AR}_{\mathrm{pif}}(P)$.

**Theorem.** The stable, well-founded and preferred-extension semantics induced by $\mathrm{AF}_{\mathrm{pif}}(P)$ are, in general, incomputable.

This is a statement about arbitrary first-order programs with possibly infinite grounding. It does not contradict decision procedures for finite ground programs.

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

Choose a partial recursive function that is not total. By the representation of partial recursive functions by definite logic programs, there is a definite program whose computed answers encode exactly the defined values of that function. Membership of the corresponding empty-support arguments would therefore decide those values and, in particular, whether the computation terminates. Hence the argument set is not decidable in general. The three incomputability conclusions follow from their correspondences with stable, grounded and preferred extensions.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1, Lemma 51 and its reduction from a non-total partial recursive function, and Theorem 52 (p. 345). The representation theorem for definite programs used in that proof is cited there as Lloyd, *Foundations of Logic Programming*, Theorem 9.6.
