# Fourier scaling of a homogeneous conical term

Let $d,k\ge1$ be integers. For $x\in\mathbb C^d$ in a local conical expansion, take a multi-index $m\in\mathbb N^d$ (zero entries allowed), nonnegative integers $n_j$, real $s_j$ and nonzero homogeneous initial polynomials $A_j$ in $d$ complex variables of degrees $b_j$ for $1\le j\le k$. On each ray where all $A_j$ are nonzero, choose each power continuously along that ray. The term and its positive-dilation degree are

$$
H(x)=x^m\prod_{j=1}^k A_j(x)^{-s_j-n_j},\qquad
\alpha=|m|-\sum_{j=1}^k b_j(s_j+n_j),
$$

where $x^m=\prod_{i=1}^d x_i^{m_i}$ and $|m|=\sum_i m_i$. Thus $H(tx)=t^\alpha H(x)$ for $t>0$ on these rays.

Let $T$ be a tempered distribution on $\mathbb R^d$ (in the source, the generalized function that stands for this term in the $d$ real angular variables), and suppose $T$ is homogeneous of degree $\alpha$. Precisely, for every $t>0$ and every complex Schwartz test $\varphi$ on $\mathbb R^d$ assume

$$
\langle T,\varphi(t\,\cdot)\rangle=t^{-d-\alpha}\langle T,\varphi\rangle.
$$

Use the bilinear pairing and the convention

$$
\widehat\varphi(\xi)=\int_{\mathbb R^d}e^{-i x\cdot\xi}\varphi(x)\,dx,\qquad
\langle\widehat T,\varphi\rangle=\langle T,\widehat\varphi\rangle,
$$

with Lebesgue measure and the Euclidean dot product. Then $\widehat T$ is homogeneous of degree $-d-\alpha$:

$$
\langle\widehat T,\varphi(t\,\cdot)\rangle=t^{\alpha}\langle\widehat T,\varphi\rangle.
$$

This makes no assertion that such a $T$ exists for a given term or that $\widehat T$ is a function.

## Depends on

- [Straightening expansion of an inverse power on a cone](inverse-power-straightening-expansion-on-a-cone.md): the local term and ray convention.
- [Schwartz functions and their seminorm topology](../../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Tempered distribution](../../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Fourier transform on the Schwartz space](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-clm.md): evaluate the transform with kernel $e^{-2\pi i x\cdot y}$ at $y=\xi/(2\pi)$ for the convention here.

## Proof depends on

- [Schwartz pullback by a linear homeomorphism](schwartz-pullback-by-a-linear-homeomorphism.md): use the dilations by $t$ and by $1/t$.
- [Haar integral under scalar dilation](haar-integral-under-scalar-dilation.md): use the factor $t^{-d}$ for positive $t$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024). Locators and page numbers refer to the [authors’ PDF of this edition](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=380): Lemma 11.36 and the degree convention before Lemma 11.37, pp. 380–381; §11.3.1 after (11.15), p. 383 (generalized functions); §11.3.2, (11.16) and the proof of Theorem 11.40, pp. 384–385 (term and Fourier degree).
- Hart Smith, [Math 526/556](https://sites.math.washington.edu/~hart/m556/), University of Washington, Spring 2015, [Lecture 21](https://sites.math.washington.edu/~hart/m556/Lecture21.pdf), slide 3 (dilation convention), [Lecture 25](https://sites.math.washington.edu/~hart/m556/Lecture25.pdf), slides 2 and 5 (Schwartz transform), [Lecture 27](https://sites.math.washington.edu/~hart/m556/Lecture27.pdf), slides 2, 5 and 6 (duality, change of variables and homogeneity) and [Lecture 28](https://sites.math.washington.edu/~hart/m556/Lecture28.pdf), slide 2 (tempered dilation formula and proof of the degree shift).
- Pinned Mathlib: [`TemperedDistribution.fourier_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L469-L482) records duality with its own $-2\pi i$ kernel, not the degree calculation.
