# Countable frame in a Hilbert space

Extending finite frames to infinite-dimensional separable Hilbert spaces, a countable family $(e_i)_{i \in I}$ in $\mathcal{H}$ is a frame if its analysis operator is bounded both above and below, providing stable, possibly redundant linear representations of every vector in $\mathcal{H}$.

Let $\mathcal{H}$ be a Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ and let $I$ be a countable index set. A family $(e_i)_{i \in I}$ in $\mathcal{H}$ is a **frame** for $\mathcal{H}$ with **frame bounds** $A, B \in \mathbb{R}$ if $0 < A \le B < \infty$ and for every $f \in \mathcal{H}$,

$$
A\,\|f\|^2 \le \sum_{i \in I} |\langle f, e_i \rangle|^2 \le B\,\|f\|^2.
$$

A frame is **tight** if one can take $A = B$, and a **Parseval frame** if $A = B = 1$. When $I$ is finite, this reduces to a finite frame (which forces $\mathcal{H}$ to be finite-dimensional); in separable infinite-dimensional Hilbert spaces, countable frames generalize orthonormal bases and Riesz bases while permitting arbitrary redundancy. A family that is a frame for its own closed linear span $\overline{\operatorname{span}}\{e_i : i \in I\}$ is called a **frame sequence**.

## Depends on

- [Bessel sequences and analysis–synthesis operators](bessel-sequence-and-analysis-synthesis-operators.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Proof depends on

- [Bessel sequences and analysis–synthesis operators](bessel-sequence-and-analysis-synthesis-operators.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)
- [Tight frames have scalar frame operator](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/frame-operator-eq-smul-one-of-is-tight-f.md)

## Sources

- R. J. Duffin and A. C. Schaeffer, *A class of nonharmonic Fourier series*, Trans. Amer. Math. Soc. 72 (1952), 341–366, §1, [doi:10.1090/S0002-9947-1952-0047179-6](https://doi.org/10.1090/S0002-9947-1952-0047179-6).
- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016, Chapter 5, §5.1, Definition 5.1.1, [doi:10.1007/978-3-319-25613-9](https://doi.org/10.1007/978-3-319-25613-9).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 5, §5.1, Definition 5.1.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- O. Christensen, *A short introduction to frames, Gabor systems, and wavelet systems* (2010), §2.1, (2.1)–(2.5), pp. 26–27, [author copy](https://backend.orbit.dtu.dk/ws/files/105634286/A_Short_Introduction_to_Frames.pdf).
- S. Bishop, C. Heil, Y. Y. Koo and J. K. Lim, *Duals and Invariances of Frame Sequences*, §1, (1)–(2), §2, (3) and the definitions following it, and the opening of §3, [author copy](https://heil.math.gatech.edu/papers/obliquespie.pdf).
- S. Waldron, *Frames for vector spaces and affine spaces*, abstract, [department report](https://www.math.auckland.ac.nz/~waldron/Preprints/Biorthogonal/biorthogonal.html).
