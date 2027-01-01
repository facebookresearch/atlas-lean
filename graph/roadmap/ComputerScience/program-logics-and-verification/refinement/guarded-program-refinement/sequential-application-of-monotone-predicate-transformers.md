# Sequential application of monotone predicate transformers

Let $\Sigma$ be a set of states. Let $S,T : 2^\Sigma \to 2^\Sigma$ be monotone predicate
transformers, so both maps preserve inclusion between sets of states.

The *sequential composition* $S;T$ is the monotone predicate transformer defined by

$$
(S;T)(R) = S(T(R)) \qquad (R \subseteq \Sigma).
$$

When $S$ and $T$ represent commands executed in that order, the postcondition $R$ passes
through $T$ first.

## Depends on

- [Monotone predicate transformers](monotone-predicate-transformers.md)

## Proof depends on

None.

## Sources

- V. Preoteasa, [*Algebra of Monotonic Boolean Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive of Formal Proofs*, 2011, release of 26 October 2026, introduction and `Mono_Bool_Tran.thy`, lines 151–224, `times_MonoTran` (not read; unverified).
