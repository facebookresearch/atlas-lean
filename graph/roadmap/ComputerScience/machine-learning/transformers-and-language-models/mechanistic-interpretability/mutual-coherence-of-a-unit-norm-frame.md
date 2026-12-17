# Mutual coherence of a unit-norm dictionary or frame

The mutual coherence $\mu(D)$ of a collection of $m \ge 2$ unit vectors in $\mathbb{R}^d$ (or $\mathbb{C}^d$) is the largest absolute pairwise inner product between distinct dictionary atoms, measuring deviation from orthogonality.

Let $d \ge 1$ and $m \ge 2$ be integers, and let $D = [d_1, \dots, d_m] \in \mathbb{K}^{d \times m}$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) be a matrix whose columns are unit vectors: $\|d_j\|_2 = 1$ for every $j \in \{1, \dots, m\}$.

The **mutual coherence** of $D$ is

$$
\mu(D) = \max_{1 \le i < j \le m} |\langle d_i, d_j \rangle| \in [0, 1].
$$

For a tolerance $\varepsilon \in [0, 1)$, the dictionary $D$ is called **$\varepsilon$-incoherent** (or an **almost-orthogonal frame** with coherence at most $\varepsilon$) if $\mu(D) \le \varepsilon$. We have $\mu(D) = 0$ if and only if the columns of $D$ are orthonormal, which requires $m \le d$; in the overcomplete (superposition) regime $m > d$, necessarily $\mu(D) > 0$.

## Depends on

- [Finite frame](../../../../Analysis/hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Proof depends on

- [Finite frame](../../../../Analysis/hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Sources

- D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal) dictionaries via $\ell^1$ minimization*, Proceedings of the National Academy of Sciences 100(5) (2003), 2197–2202, Section 2. <https://doi.org/10.1073/pnas.0437847100>
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and Numerical Harmonic Analysis, Birkhäuser, 2013, Section 5.1 (Definition 5.1). <https://doi.org/10.1007/978-0-8176-4948-7>
