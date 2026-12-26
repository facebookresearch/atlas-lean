# Type checking in Curry-style λP is undecidable

For the Curry-style variant of [λP](the-calculus-lambda-p.md), with $\Gamma \vdash_P N : \tau$ meaning that the pure term $N$ is the erasure of a λP term of type $\tau$ in
$\Gamma$, it is undecidable, given $\Gamma$, $N$ and $\tau$, whether $\Gamma \vdash_P N : \tau$ (Dowek). This contrasts with type reconstruction, which is decidable in
polynomial time because the typable pure terms are exactly the [simply typable ones](curry-style-lambda-p-types-exactly-the-simply.md).

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Untyped locally closed term model](../../system-f/the-existing-untyped-beta-conversion-term-model/model.md)
- [Erasure of λΠ objects and typability of pure terms](objects-and-erasure-in-lambda-pi.md) (the erasure rules)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Subterms of λΠ objects](subterms-of-lambda-pi-objects.md)
- [Recovering a Post solution from a typing of Dowek's term](recovering-a-post-solution-from-a-typing.md)
- [Decorating Dowek's term from a Post solution](decorating-doweks-term-from-a-post-solution.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Typability of pure terms in a given context of λP is undecidable](typability-in-a-given-context-in-lambda-p.md) (the counterpart without a prescribed type)
- [Curry-style λP types exactly the simply typable terms](curry-style-lambda-p-types-exactly-the-simply.md) (the contrast with reconstruction)

## Expansion

Dowek's Theorem 2 concerns typability over a given context in full λΠ. It allows a context extension and asks for some result type. In the [decoration of the Post correspondence term](decorating-doweks-term-from-a-post-solution.md), the annotations on $f,g,h$ use the indices of a solution.

Supply a source or a checked proof of the remaining reduction to triples $(\Gamma,N,\tau)$. It must compute the type as well as the term and context from the instance, without a solution as input, and justify both directions in the given context for the presentation without constructor abstractions.

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §1, p. 2 (typing rules), §2, p. 3 (paragraph after Definition 3), §3, p. 4 (Definition 4 and Theorem 1), and §4, pp. 4–6 (Definition 5, Propositions 3–6 and Theorem 2 with its proof), for the typability reduction only.

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Definition 10.4.1 and Theorem 10.4.6 (Dowek), stated without proof.
