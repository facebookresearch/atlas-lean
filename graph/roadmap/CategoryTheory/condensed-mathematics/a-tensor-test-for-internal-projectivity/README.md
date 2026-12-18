# A tensor test for internal projectivity

Let $R$ be a commutative ring and $P$ a light condensed $R$-module. For a light profinite space $S$, write $R[S]$ for the free module on its associated light condensed set. Then $P$ is internally projective if and only if for every epimorphism $e:A\to B$, space $S$ and map $g:P\otimes R[S]\to B$, there are a surjection of light profinite spaces $p:T\to S$ and a map $h:P\otimes R[T]\to A$ satisfying $e\circ h=g\circ(1_P\otimes R[p])$.

## Idea

Taking the tensor with a free module makes the test depend on a space of parameters. The lift is allowed to exist only after a surjective change of those parameters.

## Statements

- [A tensor test for internal projectivity: statement](statement.md) (`LightCondensed.internallyProjective_iff_tensor_condition`)

## In Mathlib

- [Internal projectivity of the free module on $\mathbb N\cup\{\infty\}$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Sequence.lean#L302 "LightCondensed.internallyProjective_free_natUnionInfty")
