# Orbits of piecewise polynomial maps as solutions of difference equations

Let $M$ be $\mathbb{N}$ or $\mathbb{Z}$, let $k$ be a field, let $\mathbf{p} \colon \mathbb{A}^n_k \to \mathbb{A}^n_k$ be a piecewise polynomial map (a partition of affine space into finitely many locally closed pieces with a polynomial map on each), and let $V \subseteq \mathbb{A}^n_k$ be closed. Assume $n\ge 1$. From finite descriptions of the pieces, coordinate polynomials and equations for $V$, one can construct an integer $r \ge 1$ and difference polynomials $f_1, \dots, f_\ell, g$ over $k$ in $r$ unknowns such that, for every field extension $K$ of $k$, the following are equivalent:

1. there is a sequence $(\mathbf{x}_i)_{i \in \mathbb{N}}$ in $K^n$ with $\mathbf{x}_0 \in V(K)$, $\mathbf{x}_{i+1} = \mathbf{p}(\mathbf{x}_i)$ for every $i$, and last coordinate $x_{n,i} \ne 0$ for every $i \ge 1$;
2. the system $f_1 = \dots = f_\ell = 0$ has a solution in $(K^M)^r$ on which $g$ is not the zero sequence. The construction uses only nonnegative shifts even when $M=\mathbb Z$.

## Depends on

- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)

## Proof depends on

See Expansion for the encoding prerequisites.

## Expansion

Lemma 4.6 uses a marker for the initial position and imposes the recurrence on the tail. Auxiliary variables encode polynomial equalities and inequalities selecting the locally closed pieces, and inverses enforce that the final coordinate stays nonzero on the tail. A good expansion separates the marker and piece-selection encodings and explains why indices before the marker need not satisfy the orbit condition.

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2 (Lemma 4.6 with its proof and Example 4.7, Section 4.3).
