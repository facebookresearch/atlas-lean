# Valid tilings of the plane as solutions of grid equations

Over a field of characteristic zero, the valid tilings of the plane by a finite set of Wang tiles with integer colors are exactly the solutions, in sequences indexed by $\mathbb{Z}^2$, of three explicit equations in the colors of the horizontal and vertical edges.

Let $k$ be a field of characteristic zero, let $N \ge 1$ be an integer, and let $D = \{D_1, \dots, D_n\}$ be a finite set of [Wang tiles](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) whose colors are integers in $\{1, \dots, N\}$. Write $D_s(b)$, $D_s(t)$, $D_s(l)$ and $D_s(r)$ for the colors of the bottom (south), top (north), left (west) and right (east) edges of $D_s$. The *tiling system* $F_D$ is the set of the three $\mathbb{Z}^2$-polynomials

$$
\prod_{c=1}^{N} (X - c), \qquad \prod_{c=1}^{N} (Y - c), \qquad \prod_{s=1}^{n} \Bigl( \bigl(D_s(b) - X\bigr)^2 + \bigl(D_s(t) - \sigma^{(0,1)}(X)\bigr)^2 + \bigl(D_s(l) - Y\bigr)^2 + \bigl(D_s(r) - \sigma^{(1,0)}(Y)\bigr)^2 \Bigr)
$$

in $\mathbb{Q}[\sigma^m(X), \sigma^m(Y) \mid m \in \mathbb{Z}^2]$, an empty product being $1$.

Place the tile $t(i, j)$ of a tiling $t \colon \mathbb{Z}^2 \to D$ on the unit square with lower left corner $(i, j)$. Then the map sending a valid tiling $t$ to the pair of sequences $(x, y)$, where $x_{i,j}$ is the color of the horizontal edge from $(i, j)$ to $(i + 1, j)$ and $y_{i,j}$ the color of the vertical edge from $(i, j)$ to $(i, j + 1)$, is a bijection from the valid tilings of the plane by $D$ onto the solutions of $F_D = 0$ in $(k^{\mathbb{Z}^2})^2$. Here $\sigma^{(a,b)}$ is the shift $(x_{i,j}) \mapsto (x_{i+a,j+b})$, so the bottom, top, left and right edges of the square with lower left corner $(i, j)$ carry the colors $x_{i,j}$, $x_{i,j+1}$, $y_{i,j}$ and $y_{i+1,j}$.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)
- [Field](../../rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, the proof of Proposition 3.9 for $M = \mathbb{Z}^2$ (Section 4.4, pp. 13–14), with the system (5) and the edge-color sequences defined there, for tiles with integer edge labels from $1$ to $N$.
