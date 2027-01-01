# Coverability in reset nets is Ackermann-hard

A *reset net* is a [reset net with one inhibitor arc](../petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/coverability-of-reset-nets-with-an-inhibitor-arc.md) without the inhibitor arc: a transition removes its input tokens, then empties a given set of places, then adds its output tokens. The coverability problem asks, given a reset net with an initial marking $\mathbf m_0$ and a marking $\mathbf m$, whether some marking $\mathbf m'\ge\mathbf m$ is reachable from $\mathbf m_0$.

This problem is Ackermann-hard: every decision problem that a Turing machine decides in time $\mathrm{Ack}(p(n))$, where $\mathrm{Ack}$ is Ackermann's function in one variable, $p$ is a primitive recursive function and $n$ is the length of the input, reduces to it by a primitive recursive many-one reduction. As the reductions are primitive recursive, it does not matter whether the markings and arc multiplicities are given in unary or in binary.

## Depends on

- [Coverability of reset nets with one inhibitor arc is undecidable](../petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/coverability-of-reset-nets-with-an-inhibitor-arc.md), for the definition of reset nets
- [Place/transition Petri nets](../petri-nets/place-transition-petri-nets.md)

## Proof depends on

None.

## Expansion

The class of the problems, with the time bound $\mathrm{Ack}(p(n))$, and the primitive recursive many-one reductions are stated here in the form in which the page on [emptiness of weak nested data class memory automata](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/emptiness-of-weak-nested-class-memory-automata.md) uses them. They are provisional: check both against the theorem of the article cited below first. Then give pages for its steps: counter machines whose counters can lose units at any time, the computation of fast-growing functions and of their inverses by such machines, which bounds the total of the counters of a simulated machine, and the simulation of these machines by reset nets.

## Sources

- Ph. Schnoebelen, *Revisiting Ackermann-hardness for lossy counter machines and reset Petri nets*, in Mathematical Foundations of Computer Science 2010 (MFCS 2010), Lecture Notes in Computer Science 6281, 616–628 (not read; unverified).
