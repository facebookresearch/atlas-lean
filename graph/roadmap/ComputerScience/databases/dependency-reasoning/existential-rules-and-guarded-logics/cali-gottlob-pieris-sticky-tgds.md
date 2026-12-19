# Cali-Gottlob-Pieris: query answering under sticky tuple-generating dependencies

Sticky sets of tuple-generating dependencies, defined by a variable-marking procedure, allow conjunctive query answering by first-order rewriting, which places it in AC0 in data complexity, while the combined complexity is EXPTIME-complete and NP-complete for bounded arity.

**Theorem (Calì, Gottlob and Pieris, 2012).** A *tuple-generating dependency* (TGD) is a sentence $\forall \bar x \forall \bar y\,(\varphi(\bar x, \bar y) \to \exists \bar z\, \psi(\bar x, \bar z))$ with $\varphi$ (the body) and $\psi$ (the head) conjunctions of relational atoms; as in the source, TGDs are assumed in normal form with a single head atom. *Boolean conjunctive query answering* under a finite set $\Sigma$ of TGDs asks, given a finite database $D$ and a Boolean conjunctive query $q$, whether $q$ holds in every model of $D \cup \Sigma$. The marking procedure marks variables of the bodies of $\Sigma$: first, for every TGD and every body variable that does not occur in its head atom, mark all occurrences of that variable in the body; then repeat until nothing changes: if a body variable $v$ of a TGD $\sigma$ occurs in the head atom of $\sigma$ at a position $\pi$, and some TGD has a marked variable at position $\pi$ in its body, mark every occurrence of $v$ in the body of $\sigma$. $\Sigma$ is *sticky* if no TGD has a marked variable occurring more than once in its body. For sticky sets of single-head TGDs, Boolean conjunctive query answering

1. is first-order rewritable: for every fixed $\Sigma$ and $q$ there is a union of conjunctive queries $q_\Sigma$ with $D \cup \Sigma \models q$ if and only if $D \models q_\Sigma$ for all finite $D$; hence it is in $\mathsf{AC}^0$ in data complexity;
2. is $\mathsf{EXPTIME}$-complete in combined complexity, and $\mathsf{NP}$-complete when the arity of the schema is bounded by a constant.

A TGD with several head atoms is not split into several TGDs, since that would lose the correlation through shared existential variables (for example in $P(x) \to \exists y\, (R(x, y) \wedge S(x, y))$); the normal form instead uses a fresh head predicate holding all head variables, followed by projection TGDs, and stickiness is checked on the normalized set.

## Expansion

The rewriting is obtained by backward resolution of $q$ with the TGDs, using piece unifiers and factorization; stickiness guarantees that a variable that is joined in a rewritten query is never lost by a resolution step, which bounds the number of atoms of every conjunctive query in the rewriting by a quantity depending only on $q$ and $\Sigma$, so the rewriting is finite up to renaming. For the combined upper bound, the paper bounds the size of the relevant rewritten queries polynomially in $q$ and the schema; a deterministic procedure enumerates all candidate conjunctive queries of that size over the schema (exponentially many), checks which are produced by the rewriting, and evaluates each on $D$ in exponential time. When the arity is bounded, a nondeterministic procedure guesses one rewritten query together with a polynomial-size certificate of its derivation and a homomorphism into $D$. Hardness reduces from alternating polynomial-space computations, and from conjunctive query evaluation for bounded arity.

Key unstated prerequisites needed before this node is ready for formalization:

- The marking procedure defining stickiness and its invariance properties under resolution steps.
- Termination and correctness of the backward-resolution rewriting with factorization.
- The polynomial (in the query, for fixed schema) bound on the size of disjuncts of the rewriting.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Sources

- A. Calì, G. Gottlob and A. Pieris, "Towards more expressive ontology languages: the query answering problem", Artificial Intelligence 193 (2012), pp. 87–128, [doi:10.1016/j.artint.2012.08.002](https://doi.org/10.1016/j.artint.2012.08.002) (definition of sticky sets of TGDs and the data and combined complexity of query answering under them).
