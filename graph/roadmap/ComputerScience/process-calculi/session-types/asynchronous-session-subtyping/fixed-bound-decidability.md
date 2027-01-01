# Decidability for a fixed anticipation bound

For every fixed natural number $k$, including zero, and every pair $T,S$ of closed guarded binary session types, the [Subtyping test with a fixed anticipation bound](fixed-bound-test.md) starting with no recorded pairs terminates. An error is reachable on at least one branch if and only if $T\not\le_k S$.

Thus for each fixed $k$ the predicate $T\le_k S$ is decidable by a multi-stack Turing machine on the pair codes of [Bounds on output anticipation in asynchronous subtyping](anticipation-bounds.md), rejecting invalid codes.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Bounds on output anticipation in asynchronous subtyping](anticipation-bounds.md)
- [Subtyping test with a fixed anticipation bound](fixed-bound-test.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The proof of Theorem 3.5 in Appendix B.2 (pp. 58–60) shows termination directly: only finitely many types occur on the left of the reached pairs, and the bound $k$ on the input contexts bounds the depth of the types on the right. For the error criterion it reuses both halves of the proof of Proposition 3.4 in Appendix B.1 (pp. 53–58). If no error is reachable, the pairs of the reached test states are used to construct an orphan-message-free subtyping relation: the relation also allows compatible unfoldings inside the right types, because an unfolding taken to expose a selection in one continuation can remove a binder that a reached pair still has in another, so the reached pairs need not form such a relation themselves. The restricted output rule keeps the contexts within depth $k$. Conversely, given a witnessing relation for $T\le_k S$, each reached test state corresponds to a pair of that relation whose right type differs only by internal unfoldings. Proposition 3.4 (p. 21) states the unbounded version: an error is reachable exactly when $T$ is not an asynchronous subtype of $S$. A good expansion adds pages stating these two correspondences for the test, with Proposition 3.4, and links them under `## Proof depends on`.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), introduction (decidability for each bound, p. 10), Section 3.2, Theorem 3.5 (termination and error criterion, p. 22) and Appendices B.1 and B.2 (simulation argument and proof, pp. 53–60). Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).
