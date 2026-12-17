# Equivalence of Riesz bases and exact frames

A countable family $(e_i)_{i \in I}$ in a separable Hilbert space $\mathcal{H}$ is a Riesz basis if and only if it is an exact frame, meaning a frame that ceases to be a frame upon removing any single element, equivalently a frame whose canonical dual is biorthogonal.

Let $\mathcal{H}$ be a separable Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ and let $(e_i)_{i \in I}$ be a countable family in $\mathcal{H}$. The following four conditions are equivalent:

1. $(e_i)_{i \in I}$ is a Riesz basis for $\mathcal{H}$ (the image of an orthonormal basis under a bounded invertible linear operator on $\mathcal{H}$).
2. $(e_i)_{i \in I}$ is an exact frame: it is a frame for $\mathcal{H}$, and for every $j \in I$, $(e_i)_{i \in I \setminus \{j\}}$ is not a frame (in fact not complete) for $\mathcal{H}$.
3. $(e_i)_{i \in I}$ is a frame for $\mathcal{H}$ whose canonical dual $(\tilde{e}_i)_{i \in I} = (S^{-1} e_i)_{i \in I}$ is biorthogonal to $(e_i)_{i \in I}$: $\langle e_i, \tilde{e}_j \rangle = \delta_{i, j}$ for all $i, j \in I$.
4. $(e_i)_{i \in I}$ is a frame for $\mathcal{H}$ whose synthesis operator $D \colon \ell^2(I) \to \mathcal{H}$ is injective (equivalently, whose analysis operator $C \colon \mathcal{H} \to \ell^2(I)$ is surjective).

In particular, a family $(e_i)_{i \in I}$ is a **Riesz sequence** (a Riesz basis for its closed linear span) with bounds $0 < A \le B$ if and only if $A \|c\|_{\ell^2}^2 \le \|\sum_{i \in I} c_i e_i\|^2 \le B \|c\|_{\ell^2}^2$ for all finitely supported sequences $c$.

## Depends on

- [Countable frame in a Hilbert space](hilbert-space-frame.md)
- [Frame operator, canonical dual, and minimal-norm reconstruction](hilbert-frame-operator-and-canonical-dual.md)
- [Riesz basis of a Hilbert space](../../hilbert-spaces/frames-and-riesz-bases/riesz-bases/is-riesz-basis.md)
- [Biorthogonal dual of a Riesz basis](../../hilbert-spaces/frames-and-riesz-bases/riesz-bases/exists-dual.md)

## Proof depends on

- [Frame operator, canonical dual, and minimal-norm reconstruction](hilbert-frame-operator-and-canonical-dual.md)
- [Riesz basis of a Hilbert space](../../hilbert-spaces/frames-and-riesz-bases/riesz-bases/is-riesz-basis.md)
- [Biorthogonal dual of a Riesz basis](../../hilbert-spaces/frames-and-riesz-bases/riesz-bases/exists-dual.md)
- [Bounded inverse theorem](../../operator-theory/bounded-operators/bounded-inverse-theorem.md)

## Sources

- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016, Chapter 7, §7.1, Theorem 7.1.1, [doi:10.1007/978-3-319-25613-9](https://doi.org/10.1007/978-3-319-25613-9).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 5, §5.1, Proposition 5.1.5, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
