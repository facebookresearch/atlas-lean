# Spacetime

**Definition.** A spacetime is a connected smooth manifold with a Lorentzian metric and a time orientation.

Let $M$ be a connected smooth manifold of dimension $n \ge 2$ without boundary.

1. A Lorentzian metric on $M$ is a smooth symmetric $(0,2)$-tensor field $g$ such that at every $p \in M$ the bilinear form $g_p$ on $T_p M$ has signature $(-, +, \dots, +)$: some basis $e_0, \dots, e_{n-1}$ of $T_p M$ has $g_p(e_i, e_j) = \operatorname{diag}(-1, 1, \dots, 1)_{ij}$. In particular $g_p$ is nondegenerate.
2. A tangent vector $X \in T_p M$ is timelike if $g(X, X) < 0$, null if $X \ne 0$ and $g(X, X) = 0$, causal if it is timelike or null, and spacelike if $g(X, X) > 0$ or $X = 0$.
3. $(M, g)$ is time-orientable if it has a smooth timelike vector field $T$. A time orientation is the choice of such a $T$; a causal vector $X \in T_p M$ is then future-directed if $g(X, T_p) < 0$ and past-directed if $g(X, T_p) > 0$.

A spacetime is a triple $(M, g, T)$ as above.

## Depends on

None.

## Proof depends on

None.

## Remarks

The [Penrose singularity theorem](../black-holes-and-singularities/penrose-singularity-theorem.md) and the pages of this folder are stated on a spacetime. A Lorentzian metric, unlike a Riemannian one, has null vectors.

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Section 1: Lorentzian metrics of signature $(-, +, \dots, +)$ and eq. (1.2); Subsection 1.1, causal character of vectors; Definition 1.1 (time-orientable means admitting a smooth timelike vector field $T$; future-directed means $g(X, T) < 0$); and the convention that a spacetime is a connected time-oriented Lorentzian manifold. https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 3.2 (a time-oriented spacetime and its future-pointing timelike vectors). https://doi.org/10.1103/RevModPhys.92.045004
