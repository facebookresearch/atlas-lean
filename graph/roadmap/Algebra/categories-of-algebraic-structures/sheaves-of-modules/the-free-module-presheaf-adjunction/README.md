# The free module presheaf adjunction

Let $R$ be a ring presheaf on a category $C$. Use the same universe $u$ for ring carriers, sets of sections and module carriers. The free module presheaf functor $L$ is left adjoint to the underlying-set presheaf functor $U$: for a presheaf of sets $P$ and an $R$-module presheaf $M$, maps $L(P)\to M$ correspond naturally to maps $P\to U(M)$. At each object $V$ of $C$, $L(P)(V)$ is the free $R(V)$-module on $P(V)$.

## Idea

Choosing images of generators at every object suffices if those choices commute with restriction.

## Statements

- [The free module presheaf adjunction — definition](statement.md) (`PresheafOfModules.freeAdjunction`)
