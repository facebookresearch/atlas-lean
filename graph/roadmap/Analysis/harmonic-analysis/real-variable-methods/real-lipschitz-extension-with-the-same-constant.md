# Real Lipschitz extension with the same constant

Let $(X,d)$ be a pseudometric space, $A\subseteq X$, $f:X\to\mathbb R$ and $K\ge0$ a real number. Suppose

$$
|f(x)-f(y)|\le Kd(x,y)\qquad(x,y\in A).
$$

There is a function $g:X\to\mathbb R$ with $g(x)=f(x)$ for all $x\in A$ and

$$
|g(x)-g(y)|\le Kd(x,y)\qquad(x,y\in X).
$$

No closedness or nonemptiness assumption on $A$ is required.

## Sources

- [Mathlib, `LipschitzOnWith.extend_real`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean#L306-L339) (pseudometric spaces, including the empty subset).
- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), Department of Mathematics, Aalto University, 2026, §5.6, Theorem 5.59, p. 153 (Euclidean case, with the input defined on the subset).
