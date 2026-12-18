# Deciding whether an answer set program is frugal is in Π¹₁

Fix a countable first-order signature with mutually disjoint, countably infinite sets of predicates of each arity, function symbols of each arity (with constants as nullary function symbols), and variables, together with a standard computable encoding of finite [safe normal programs](../../../safe-normal-program.md) over this signature as natural numbers. The set of codes of finite safe normal programs that are [frugal](../../../is-frugal.md) belongs to the class $\Pi^1_1$ of the [analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md).

## Depends on

- [Safe normal program](../../../safe-normal-program.md)
- [Frugality](../../../is-frugal.md)
- [Analytical hierarchy](../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$

## Proof depends on

None.

## Expansion

Gerlach, Carral and Hecher (IJCAI 2024, Section 4.1, proof sketch of Theorem 3, p. 3389; arXiv:2405.15794v1, Appendix C.2, Definition 9 and Lemma 10) seek to prove membership using the modified nondeterministic Turing machine $\mathcal{M}'_P$ obtained from Definition 1 (Section 3.1, p. 3388) by halting instead of looping at Step 3 when $L_i^+$ is an answer set, aiming to reduce frugality to non-recurrence of the start state on the empty word (in $\Pi^1_1$ by Proposition 1, p. 3388, which cites Harel (1986, Corollary 6.2) (not read; unverified)). However, the printed machine must be distinguished from the repaired one: Step 6 of Definition 1 as printed returns to Step 3 rather than Step 2 (and Appendix C.2 alters Step 3 only), skipping the Step 2 disjointness test between $L_i^+$ and $L_i^-$ after initialization, so the claimed equivalence of Lemma 10 fails for the printed machine. The proof of Lemma 7 (Appendix B.1), reused by Lemma 10, relies on $L_i^+$ and $L_i^-$ remaining disjoint at every step. A good expansion either specifies the repaired machine with the Step 2 disjointness test applied at every iteration (and $L_i^+$ checked at Step 5) and gives the repaired machine, the equivalence of Lemma 10 and Proposition 1 a page each, or supplies another source-verified $\Pi^1_1$ upper-bound proof.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI-24)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>: Section 3.1, Proposition 1 and Definition 1, p. 3388, and Section 4.1, Theorem 3 and its proof sketch, p. 3389; expanded proof in arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>, Appendix B.1, Lemmas 6 and 7, and Appendix C.2, Definition 9 and Lemma 10.
- David Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1), 1986, pp. 224–248, <https://doi.org/10.1145/4904.4993>, Corollary 6.2 (not read; unverified), as cited in Proposition 1 above.
