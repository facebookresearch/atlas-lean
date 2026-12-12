# The module radical of a semisimple module is zero

Let $M$ be a semisimple left module over a unital ring $R$: every submodule of $M$ has a complementary submodule. Then

$$\operatorname{rad}_R(M)=0,$$

where $\operatorname{rad}_R(M)$ is the intersection of the maximal proper submodules of $M$. No finiteness assumption on $M$ or Artinian hypothesis on $R$ is needed. For $M=0$ the empty intersection in $M$ is $M=0$.

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s version of 23 February 2016, §6.3, pp. 89–90, for the module radical and the empty-intersection convention. The statement for an arbitrary semisimple module is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSemisimpleModule.jacobson_eq_bot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L32 "IsSemisimpleModule.jacobson_eq_bot").
