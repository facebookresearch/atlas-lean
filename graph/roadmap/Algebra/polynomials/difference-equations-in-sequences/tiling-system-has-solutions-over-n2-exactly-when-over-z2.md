# The tiling system has solutions over the quarter plane exactly when over the plane

Given a finite set of square tiles $D_1, \dots, D_n$ whose edges carry colors $1, \dots, N$, with $D_s(b), D_s(t), D_s(l), D_s(r)$ the colors of the bottom, top, left and right edges, let $F$ be the system of $\mathbb{N}^2$- or $\mathbb{Z}^2$-polynomials over $\mathbb{Q}$ in two unknowns $X, Y$

$$
\prod_{c=1}^{N} (X - c) = 0, \qquad \prod_{c=1}^{N} (Y - c) = 0,
$$

$$
\prod_{s=1}^{n} \Bigl( (D_s(b) - X)^2 + (D_s(t) - \sigma^{(0,1)}(X))^2 + (D_s(l) - Y)^2 + (D_s(r) - \sigma^{(1,0)}(Y))^2 \Bigr) = 0 .
$$

For a field $k$ of characteristic zero, the solutions of $F = 0$ in $(k^{\mathbb{Z}^2})^2$ correspond to edge colourings of plane tilings by the tiles, with $x_{i,j}$ the color of the horizontal edge from $(i, j)$ to $(i+1, j)$ and $y_{i,j}$ that of the vertical edge from $(i, j)$ to $(i, j+1)$; and $F = 0$ has a solution in $(k^{\mathbb{Z}^2})^2$ if and only if it has one in $(k^{\mathbb{N}^2})^2$. If tiles are distinguished only by their four edge colours, the correspondence is one-to-one.

The first two equations force integer edge colours in every field extension of characteristic zero, so a sum of their squared differences can vanish only when every difference is zero. For the second statement, restriction gives one direction; conversely, if there is no solution over $\mathbb{Z}^2$, the strong Nullstellensatz over an uncountable algebraically closed field gives $1$ as a combination of finitely many shifts of the equations, which can be shifted into $\mathbb{N}^2$, including the finitely many indices in its coefficient polynomials. A solution on the quarter plane would contradict that shifted identity.

## Depends on

- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)

- [Strong Nullstellensatz for difference equations over large algebraically closed fields](strong-nullstellensatz-for-difference-equations.md)

## Proof depends on

None.

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2 (Section 4.4: the system (5), the correspondence with tilings and Lemma 4.10 with its proof).
