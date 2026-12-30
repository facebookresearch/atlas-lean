# Real Lie algebras with an invariant inner product

Let $\mathfrak g$ be a finite-dimensional real Lie algebra with an inner product $\langle\cdot,\cdot\rangle$ that is invariant: $\langle[x,y],z\rangle+\langle y,[x,z]\rangle=0$ for all $x,y,z\in\mathfrak g$. Let $\mathfrak z$ be the center of $\mathfrak g$ and $\kappa$ its [Killing form](../../killing-form.md). Then:

1. $\kappa(x,x)\le0$ for every $x\in\mathfrak g$, with equality if and only if $x\in\mathfrak z$;
2. $\mathfrak g=\mathfrak z\oplus[\mathfrak g,\mathfrak g]$, a direct sum of ideals that are orthogonal for $\langle\cdot,\cdot\rangle$;
3. the Killing form of the ideal $\mathfrak s=[\mathfrak g,\mathfrak g]$ is negative definite, and $\mathfrak s$ has no nonzero abelian ideal.

So $\mathfrak g$ is the direct sum of an abelian Lie algebra and a Lie algebra with negative definite Killing form.

## Depends on

- [Killing form of a Lie algebra](../../killing-form.md)
- [Center of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-center.md)
- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md), for the derived algebra $[\mathfrak g,\mathfrak g]$, the first term of the derived series

## Proof depends on

- [The Killing form of an ideal is the restriction of the Killing form](killing-form-of-an-ideal.md)

## Expansion

A good expansion separates the sign of the Killing form, which comes from the skew-symmetry of the adjoint operators, from the splitting by orthogonal complements of ideals.

## Sources

- The fact is known; the form given here and its proof are derived here.
