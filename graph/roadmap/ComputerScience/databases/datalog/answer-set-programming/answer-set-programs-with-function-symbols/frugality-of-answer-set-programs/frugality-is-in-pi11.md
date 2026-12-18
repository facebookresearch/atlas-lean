# Deciding whether an answer set program is frugal is in Π¹₁

Fix a countable first-order signature with mutually disjoint, countably infinite sets of predicates of each arity, function symbols of each arity (with constants as nullary function symbols), and variables, together with a standard computable encoding of finite [safe normal programs](../../../safe-normal-program.md) over this signature as natural numbers. The set of codes of finite safe normal programs that are [frugal](../../../is-frugal.md) belongs to the class $\Pi^1_1$ of the [analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md).

## Depends on

- [Safe normal program](../../../safe-normal-program.md)
- [Frugality](../../../is-frugal.md)
- [Analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Expansion

Gerlach, Carral and Hecher (IJCAI 2024, Section 4.1, proof sketch of Theorem 3, p. 3389; arXiv:2405.15794v1, Appendix C.2, Definition 9 and Lemma 10, p. 12) prove membership by modifying the nondeterministic Turing machine $\mathcal{M}_P$ of Definition 1 (Section 3.1, p. 3388) so that it halts, instead of looping, when $L_i^+$ is an answer set, and by showing that $P$ is frugal if and only if no run of the modified machine on the empty word visits its start state infinitely often, a $\Pi^1_1$ property by Proposition 1 (p. 3388), which cites Harel (1986, Corollary 6.2) (not read; unverified). The proof of Lemma 10 reuses the arguments of Lemmas 6 and 7 (Appendix B.1, p. 10); the proof of Lemma 7 uses that $L_i^+$ and $L_i^-$ are disjoint at every step, which is the test of Step 2, while Step 6 as printed returns to Step 3. A good expansion states the machine with the disjointness test applied at every step, and gives the machine, the equivalence of Lemma 10 and Proposition 1 a page each.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI-24)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>: Section 3.1, Proposition 1 and Definition 1, p. 3388, and Section 4.1, Theorem 3 and its proof sketch, p. 3389; expanded proof in arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>, Appendix B.1, Lemmas 6 and 7, p. 10, and Appendix C.2, Definition 9 and Lemma 10, p. 12.
- David Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1), 1986, pp. 224–248, <https://doi.org/10.1145/4904.4993>, Corollary 6.2 (not read; unverified), as cited in Proposition 1 above.
