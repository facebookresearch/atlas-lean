# Three defining equations for two crossing complex lines

In $\mathbb C^2$, let $f(z,w)=z^2-w^2$ and $X=\{(z,w):f(z,w)=0\}$. Its two branches are the lines $z=w$ and $z=-w$. Every nonzero point of $X$ is regular: locally $X$ is a single holomorphic graph. The origin is singular: it has no such graph neighbourhood.

Here a local holomorphic graph means that, after possibly reordering the coordinates, there are open sets $U,V\subseteq\mathbb C$ containing the corresponding coordinates of the point and a holomorphic function $g:U\to V$ such that $X$ agrees with $\{(u,g(u)):u\in U\}$ inside $U\times V$. A local defining equation has the same zero set as $X$ on some neighbourhood of the point.

The following equations define the same set:

- For $\phi=f^2$, both first partial derivatives vanish everywhere on $X$, and its differential is zero there. Near each nonzero point of $X$, either $\partial_z\phi$ or $\partial_w\phi$ can itself be used as a local defining equation with nonzero differential.
- For $\psi=(z-w)^2(z+w)$, the equation $\psi=0$ already has nonzero differential along $z=-w$ away from the origin. On $z=w$ away from the origin its differential vanishes, but either of its two first partial derivatives can serve as a local defining equation with nonzero differential.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=43), v4.5 (December 9, 2026), §1.6, Example 1.6.3, printed p. 43, and [Theorem 1.6.2, pp. 42–43](https://www.jirka.org/scv/scv.pdf#page=42) for the local holomorphic graph convention and the derivative used as an auxiliary equation.
