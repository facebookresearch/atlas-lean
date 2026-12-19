# Counter machines and b-commutative epistemic planning

In [epistemic planning under $b$-commutativity](../epistemic-planning-under-b-commutativity.md), an action must be applicable, and every intermediate state of a plan must still validate the logic. Burigana, Felli, Montali and Troquard state in Theorem 5 that for every fixed number of agents $n>2$ and every fixed integer $b>1$, there is no algorithm deciding whether such a task has a plan. They start with three agents and $b=2$ and state the result for all $n\ge 3$ and $b\ge 2$.

## Encoding a computation

Aucher and Bolander encode the [halting problem for two-counter machines](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) in ordinary S5 planning. In the adaptation to $b$-commutativity, an integer is the length parameter of a chain of three-world blocks. Agent $2$ links worlds within a block; agents $0$ and $1$ alternate on the links between blocks. Three labeled chains record the instruction index and the two register values.

- [The run of a two-counter program from zero](two-counter-run.md)
- [Meta-chains for natural numbers](meta-chains.md)
- [The epistemic state of a counter configuration](configuration-state.md)
- [Path formulas for meta-chains](path-formulas.md)

## From configurations to a planning task

The appendix describes instruction actions built from three kinds of event model. Incrementing requires a choice between two diagrams according to parity; a jump uses the replacement event model for the instruction index. The designated event tests that index and, for a conditional instruction, whether the relevant register is zero.

- [The two increment event models](increment-event-models.md)
- [The decrement event model](decrement-event-model.md)
- [The replacement event model](replacement-event-model.md)
- [Designated-event preconditions for counter instructions](instruction-preconditions.md)

For a machine $M=(I_0,\ldots,I_T)$ the authors take the state for $(0,0,0)$, the family of instruction actions $a_M(k,l,m)$ for $k<T$ and $l,m\in\mathbb N$, and the goal $\Diamond_0\mu_T(p_1)$. They state in Lemma B.6 that the updates simulate the run and in Lemma B.7 that this task has a solution if and only if $M$ reaches halt. This is the reduction they cite for Theorem 5.

## The two-agent contrast

With only two agents, $b$ pairs of alternating knowledge operators suffice to express common knowledge of the pair:

- [Two-agent box words under b-commutativity](two-agent-box-words.md)
- [Common knowledge as alternating boxes for two agents](two-agent-common-knowledge.md)

The paper also reports decidability of plan existence under full commutativity for $n>1$ (Theorem 3), under $b$-commutativity for two agents and $b>1$ (Theorem 4), and under weak commutativity for $1<\ell\le n$ (Theorem 6). Weak commutativity permutes boxes for $\ell$ distinct agents rather than repeating a pair.

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, “A Semantic Approach to Decidability in Epistemic Planning,” *ECAI 2023*, pp. 319–326, [doi:10.3233/FAIA230286](https://doi.org/10.3233/FAIA230286), [open proceedings copy](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §§2.4, 4 and 4.1; [extended version, arXiv:2307.15485v1](https://arxiv.org/pdf/2307.15485v1), Appendices B.1.1 and B.1.2, especially Figures 3–13 and Lemmata B.4–B.7.
- G. Aucher and T. Bolander, [“Undecidability in Epistemic Planning,” IJCAI 2013](https://www.ijcai.org/Proceedings/13/Papers/015.pdf), §§4 and 6: the two-counter machine and the earlier reduction for ordinary multi-agent S5.
