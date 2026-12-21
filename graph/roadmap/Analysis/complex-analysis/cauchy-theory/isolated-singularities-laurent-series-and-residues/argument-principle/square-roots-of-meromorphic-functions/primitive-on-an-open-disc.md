# A holomorphic function on an open disc has a primitive

Let $E$ be a complex Banach space, $a\in\mathbb C$, $r\in\mathbb R$ and $B=\{z\in\mathbb C:|z-a|<r\}$. If $h:\mathbb C\to E$ is complex differentiable at every point of $B$, there exists $P:\mathbb C\to E$ such that

$$
P'(z)=h(z)\qquad(z\in B).
$$

There is no condition on $P$ outside $B$. For $r\le 0$ the disc is empty and any $P$ works.

## Sources

- Mathlib, `DifferentiableOn.isExactOn_ball` and the definition `Complex.IsExactOn` in `Mathlib.Analysis.Complex.HasPrimitives` at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
