# Composition and choice of predicate transformers

Let $S,T$ and the members of a family $(S_i)_{i\in I}$ be monotone predicate transformers on a state space $\Sigma$.
Sequential composition applies the transformer of the second command first:

$$
(S;T)(R)=S(T(R)) \qquad (R\subseteq\Sigma).
$$

In the complete lattice of transformers ordered by refinement, *demonic choice* is meet and *angelic choice* is join.
For each $R\subseteq\Sigma$ their definitions are

$$
\left(\bigwedge_{i\in I} S_i\right)(R)=\bigcap_{i\in I} S_i(R),
\qquad
\left(\bigvee_{i\in I} S_i\right)(R)=\bigcup_{i\in I} S_i(R).
$$

For two alternatives these are $S(R)\cap T(R)$ and $S(R)\cup T(R)$, respectively.
For $I=\varnothing$ take the intersection to be $\Sigma$ and the union to be $\varnothing$.

## Depends on

- [Monotone predicate transformers](monotone-predicate-transformers.md)
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)

## Proof depends on

None.

## Expansion

Settle the definitions on this page from a published source with a precise locator, for example R.-J. Back and J. von Wright, *Refinement Calculus: A Systematic Introduction*, Springer, 1998 (not read; unverified). The formal development cited below defines the same operations. For commands of the guarded-command language, sequential composition is already given by $\mathrm{wp}(S_1;S_2,R)=\mathrm{wp}(S_1,\mathrm{wp}(S_2,R))$ on [Weakest preconditions of guarded commands](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/guarded-commands-and-weakest-preconditions/weakest-preconditions-of-guarded-commands.md).

## Sources

- V. Preoteasa, [*Algebra of Monotonic Boolean Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive of Formal Proofs*, 2011, release of 26 October 2026, introduction and `Mono_Bool_Tran.thy`, lines 151–224: `times_MonoTran` for composition, `inf_MonoTran`, `sup_MonoTran`, `Inf_MonoTran` and `Sup_MonoTran` for binary and arbitrary choices, here on predicates ordered by inclusion.
