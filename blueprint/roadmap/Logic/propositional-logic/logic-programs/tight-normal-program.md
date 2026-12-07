# Tight normal program

A [finite ground normal logic program](normal-logic-program.md) $P$ over atoms $A$ is *tight* if there is a level mapping $\lambda : A \to \mathbb{N}$ such that, for every rule of $P$, the level of its head is larger than the level of every atom of its positive body. The negative bodies are unrestricted.

A program whose rules all have empty positive bodies is tight; $p \leftarrow p$ is not.

## Depends on

- [Normal logic program](normal-logic-program.md)

## Proof depends on

None.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.2, p. 26, the definition before Proposition 3.5: tight programs by a level mapping, and the remark that programs without positive bodies are trivially tight. A level mapping there takes values in the ordinals (Section 2.5, p. 15). For a finite program, natural numbers suffice.
- E. Erdem and V. Lifschitz, "Tight logic programs", arXiv:cs/0302038, 2003, <https://arxiv.org/abs/cs/0302038>, Section 5, p. 7: a program with finitely many atoms is *absolutely tight* iff its positive dependency graph has no cycle. For programs of normal rules this is the propositional case of Fages's original condition (p. 8).
