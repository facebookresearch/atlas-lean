# Cartesian lifts over a fixed arrow: definition

Let $p:E\to B$ be a functor. An arrow $u:a\to b$ is a cartesian lift of $f:R\to S$ in the fixed-base-arrow sense if it projects to $f$ and every other $v:a'\to b$ over the same $f$ factors as $u\circ h$ for a unique $h:a'\to a$ over the identity of $R$.

Source: Mathlib, [`CategoryTheory.Functor.IsCartesian`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cartesian.lean#L60 "CategoryTheory.Functor.IsCartesian").
