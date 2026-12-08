# Fages: stable models of tight programs = completion models

Let $P$ be a finite ground normal logic program. If $P$ is [tight](logic-programs/tight-normal-program.md), then the stable
models of $P$ are exactly the models of its Clark completion. Tightness cannot be dropped in general:
the program $p \leftarrow p$ has the completion $p \leftrightarrow p$, with models $\emptyset$ and $\{p\}$,
but its only stable model is $\emptyset$. This example shows that the conclusion can fail for non-tight
programs, not that every non-tight program is a counterexample.

## Depends on

- [Stable models of a normal logic program](../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/is-stable-model.md)
- [Clark completion of a normal program](logic-programs/clark-completion-of-a-normal-program.md)
- [Tight normal program](logic-programs/tight-normal-program.md)

## Proof depends on

- [Stable models of tight programs are the supported models](logic-programs/stable-models-of-tight-programs-are-the-supported-models.md)
- [Models of the completion are the supported models](logic-programs/models-of-the-completion-are-the-supported-models.md)

## Remarks

For a finite program, tightness is equivalent to [acyclicity of positive dependencies](logic-programs/tightness-and-acyclic-positive-dependencies.md).

## Sources

- F. Fages, "Consistency of Clark's completion and existence of stable models", conference version in the proceedings of the GULP 1991 Italian logic programming conference, <http://www.programmazionelogica.it/wp-content/uploads/2015/10/GULP1991_307_361.pdf>, Theorem 3.2, p. 312: if $P$ is positive-order-consistent, then the Herbrand models of $\mathrm{comp}(P)$ coincide with the stable models of $P$. Here positive-order-consistency means that positive dependency in the atom dependency graph is well-founded (p. 311); for a finite ground program it means that there is no positive cycle. The journal version (*Journal of Methods of Logic in Computer Science* 1 (1994), 51–60) was not consulted.
- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.8, p. 38: the Corollary after Proposition 3.19, that for a finite tight normal program an interpretation is an answer set iff it satisfies the completion.
- E. Erdem and V. Lifschitz, "Tight logic programs", arXiv:cs/0302038, 2003, <https://arxiv.org/abs/cs/0302038>, Corollary 6, p. 8: for a finite normal absolutely tight program, a set of atoms is an answer set iff it satisfies the completion. Section 5, pp. 7–8, identifies absolute tightness with the absence of cycles in the positive dependency graph, and with Fages's condition.
- V. Lifschitz, *Twelve definitions of a stable model*, ICLP 2008, LNCS 5366, 37–51, Section 8, <https://www.cs.utexas.edu/~vl/papers/12defs.pdf>. It states the same coincidence and cites Fages's 1991 *New Generation Computing* paper for it.
