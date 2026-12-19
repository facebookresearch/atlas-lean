# Bounded test functions for Sobolev capacity

For $1<p<\infty$ and any $E\subseteq\mathbb R^n$, the inhomogeneous capacity $\operatorname{cap}_p(E)$ is unchanged if the infimum is taken only over $u\in W^{1,p}(\mathbb R^n)$ with $0\le u\le1$ almost everywhere and $u=1$ almost everywhere on some open neighbourhood of $E$. The quantity minimized is $\int_{\mathbb R^n} (|u|^p+|\nabla u|^p)\,dx$.

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md): the variational capacity uses the full first-order energy on Euclidean space.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the range restriction and the value on the neighbourhood are almost-everywhere conditions.

## Proof depends on

- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): clipping to $v=\max(0,\min(u,1))$ does not increase the integral once $|v|\le|u|$ and $|\nabla v|\le|\nabla u|$ hold almost everywhere.
- [Weak gradient of Sobolev clipping to the unit interval](weak-gradient-of-sobolev-clipping-to-the-unit-interval.md): every bounded test is already admissible, while clipping any admissible function gives a bounded test equal to one almost everywhere on the same open neighbourhood without increasing either energy term. The two infima therefore agree, including when both admissible classes are empty.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=96), Department of Mathematics, Aalto University, 2026, Remark 4.2 and its proof, printed p. 93; §2.2, Remarks 2.4(4), p. 31, for truncation by constants.
