# Cocartesian lifts over a fixed arrow

Let $p:E\to B$ be a functor and $f:R\to S$ an arrow of $B$. An arrow $u:a\to b$ of $E$ is cocartesian over $f$ if it lies over $f$ and every other arrow $v:a\to b'$ over that same $f$ factors uniquely as $v=wu$ with $w:b\to b'$ over the identity of $S$.

Source: Mathlib, [`CategoryTheory.Functor.IsCocartesian`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cocartesian.lean#L54 "CategoryTheory.Functor.IsCocartesian").
