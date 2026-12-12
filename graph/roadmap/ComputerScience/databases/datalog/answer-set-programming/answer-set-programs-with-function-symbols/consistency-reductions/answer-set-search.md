# The search for an answer set by a recurrent run

For a finite safe normal [program](../answer-sets-of-normal-programs.md) $P$ with function symbols, Gerlach, Carral and Hecher's Lemma 1 states that $P$ has an answer set if and only if the machine $M_P$ of their Definition 1 has a [recurrent run on the empty word](recurrent-runs.md).

## The printed machine

For an interpretation $I$, let $\mathrm{Active}_I(P)$ be the rules of the grounding of $P$ not satisfied by $I$. The source notes that for finite $I$ this set is finite and computable. For a set of literals $L$, $L^+$ is its set of positive atoms and $L^-$ is the set of atoms whose negations occur in $L$. Write $H_r$ for the set of head atoms of a ground rule $r$ and $B_r^-$ for its negative body atoms.

The machine ignores its input. Definition 1 gives the following numbered steps:

1. Set $L_0=\varnothing$ and $i=j=0$.
2. Halt if $L_i^+$ and $L_i^-$ intersect.
3. If $L_i^+$ is an answer set of $P$, loop on the start state.
4. Nondeterministically choose $r\in\mathrm{Active}_{L_i^+}(P)$ and set $L_{i+1}=L_i\cup H_r\cup\{\neg a:a\in B_r^-\}$.
5. If $L_i$ satisfies every rule of $\mathrm{Active}_{L_j^+}(P)$, increment $j$ and visit the start state once.
6. Increment $i$ and go to step 3.

## Proof obligation

The forward argument chooses rules supporting the atoms of an answer set. It reaches a finite answer set at step 3, or, for an infinite answer set, meets successive checkpoints at step 5. In the converse argument the positive atoms accumulated along an infinite sequence are taken as the candidate answer set: their order of addition supplies support, and the checkpoints account for the rules of the grounding.

Appendix B.1 uses disjointness of $L_i^+$ and $L_i^-$ at every stage of the converse. The test is at step 2, but the printed return is to step 3. A precise expansion needs a sourced machine specification justifying that invariant and the use of the step 5 satisfaction test on the literal set $L_i$. The numbered construction above retains the printed return and test.

## Depends on

- [Ground rules, interpretations, satisfaction and answer sets](../answer-sets-of-normal-programs.md)
- [Active ground rules at a finite interpretation](active-ground-rules.md)
- [Recurrent runs on the empty word](recurrent-runs.md)

## Proof depends on

The two directions depend on the support and checkpoint arguments above. Identifying a source that justifies the recurring-branch invariant for the stated machine is the outstanding obligation.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §2 and §3.1, Definition 1, Lemma 1 and the discussion following it, pp. 3387–3388; [arXiv:2405.15794v1](https://arxiv.org/abs/2405.15794v1), Appendix B.1, the proofs of the two directions.
