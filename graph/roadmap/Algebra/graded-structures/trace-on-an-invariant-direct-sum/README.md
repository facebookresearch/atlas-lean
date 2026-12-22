# Trace on an invariant direct sum

Let $R$ be a commutative ring, and let an $R$-module $M$ be an internal direct sum of submodules $N_i$ indexed by a finite type with decidable equality. Suppose each $N_i$ is finite and free over $R$. If an $R$-linear endomorphism $f$ maps every $N_i$ into itself, its trace on $M$ is the sum of the traces of its restrictions to the $N_i$.

## Idea

Concatenating bases for the summands gives a block-diagonal matrix for $f$. Each diagonal coefficient belongs to exactly one block.

## Statements

- [Trace on an invariant direct sum](statement.md) (`LinearMap.trace_eq_sum_trace_restrict`)
