# A tensor test for internal projectivity

Fix a universe $u$, a commutative ring $R$ in $u$ and a light condensed $R$-module $P$. Here test spaces are second-countable profinite spaces in $u$. For such a space $S$, let $R[S]$ be the free light condensed module on its associated light condensed set; for $p:T\to S$ write $R[p]:R[T]\to R[S]$ for the induced map. Internal projectivity means that the internal hom from $P$ preserves epimorphisms. It holds exactly when for every epimorphism $e:A\to B$ of light condensed $R$-modules, every test space $S$ and every $g:P\otimes R[S]\to B$, there exist a surjection $p:T\to S$ of test spaces and $h:P\otimes R[T]\to A$ with $e\circ h=g\circ(1_P\otimes R[p])$, where $1_P$ is the identity of $P$.

## Idea

Taking the tensor with a free module makes the test depend on a space of parameters. The lift is allowed to exist only after a surjective change of those parameters.

## Statements

- [A tensor test for internal projectivity: statement](statement.md) (`LightCondensed.internallyProjective_iff_tensor_condition`)

## In Mathlib

- [Internal projectivity of the free module on $\mathbb N\cup\{\infty\}$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Sequence.lean#L302 "LightCondensed.internallyProjective_free_natUnionInfty")
