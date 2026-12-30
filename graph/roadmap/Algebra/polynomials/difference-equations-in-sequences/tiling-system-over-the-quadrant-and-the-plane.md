# The tiling system is solvable over the quadrant exactly when it is solvable over the plane

Over a field of characteristic zero, the tiling system of a finite set of Wang tiles has a solution in sequences indexed by $\mathbb{N}^2$ if and only if it has one in sequences indexed by $\mathbb{Z}^2$.

Let $k$ be a field of characteristic zero, let $N \ge 1$, and let $D$ be a finite set of Wang tiles with colors in $\{1, \dots, N\}$. Its [tiling system](tilings-as-solutions-of-grid-equations.md) $F_D$ uses only the shifts $\sigma^{(1,0)}$ and $\sigma^{(0,1)}$, so it is also a set of $\mathbb{N}^2$-polynomials in $\mathbb{Q}[\sigma^m(X), \sigma^m(Y) \mid m \in \mathbb{N}^2]$. The system $F_D = 0$ has a solution in $(k^{\mathbb{N}^2})^2$ if and only if it has a solution in $(k^{\mathbb{Z}^2})^2$.

## Depends on

- [Valid tilings of the plane as solutions of grid equations](tilings-as-solutions-of-grid-equations.md)
- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)
- [Field](../../rings-and-fields/field.md)

## Proof depends on

- [Strong Nullstellensatz for systems of M-polynomial equations](strong-nullstellensatz-for-m-polynomials.md)

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, Lemma 4.10 and its proof (Section 4.4, p. 14), which applies Theorem 3.1 with $M = \mathbb{Z}^2$ over an uncountable algebraically closed field containing $k$.
