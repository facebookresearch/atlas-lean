# Moments of negative eigenvalues on the line as sums with multiplicities

Let $\gamma > 1/2$, and let $W \ge 0$ almost everywhere be a real function in $L^{\gamma + 1/2}(\mathbb R)$. The form

$$
q_W(v, u) = \int_{\mathbb R} \overline{v'}\, u' - \int_{\mathbb R} W\, \overline v\, u
$$

on $H^1(\mathbb R)$ is closed and bounded from below. Let $H_W$ be the self-adjoint operator in $L^2(\mathbb R)$ that represents it, also written $-d^2/dx^2 - W$.

For every $k > 0$, the weak eigenvectors of $W$ at the energy $-k^2$ are exactly the eigenvectors of $H_W$ with eigenvalue $-k^2$. The moment $M_\gamma(W)$, defined as a supremum over finite orthonormal families of weak eigenvectors, is the sum over the negative eigenvalues $\lambda$ of $H_W$, counted with their multiplicities:

$$
M_\gamma(W) = \sum_{\lambda < 0} |\lambda|^\gamma \dim \ker(H_W - \lambda) \in [0, \infty] .
$$

Here $\dim \ker(H_W - \lambda)$, the multiplicity of $\lambda$, is the cardinality of a basis of the kernel, with every infinite cardinality read as $\infty$. The sum is the supremum of its finite partial sums. It is $0$ if $H_W$ has no negative eigenvalue, and $\infty$ if one of these kernels has infinite dimension.

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)
- [The Schrödinger form of an $L^p$ potential on the line is closed](schrodinger-form-of-an-lp-potential-is-closed.md)
- [Operator representing a closed semibounded form](../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/operator-representing-a-closed-semibounded-form.md)
- [Spectrum and eigenvalues of a closed operator](../trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [Nonzero pairwise orthogonal vectors in a real or complex inner product space are linearly independent](../../../hilbert-spaces/inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)

## Expansion

Check three steps: the domain condition of the representing operator turns weak eigenvectors into eigenvectors; eigenspaces for different negative eigenvalues are orthogonal; and orthonormal bases of finite-dimensional subspaces of the eigenspaces exhaust the sum, also when there are infinitely many negative eigenvalues or an eigenspace has infinite dimension.

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), <https://doi.org/10.1090/gsm/157>, as read in the author's online edition: §2.3, Theorem 2.14 and (2.63), p. 81, for the self-adjoint operator of a closed semibounded form; §2.4, p. 83, for eigenvalues and eigenvectors; §4.1, p. 132, for the multiplicity of an eigenvalue as the dimension of its eigenspace.
- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>, Section 1.1.1, (1)–(3), as read on pp. 1–2 of arXiv:2002.04964v3, for the sum of the powers of the negative eigenvalues, counted with multiplicity, in the Lieb–Thirring inequality.

The main result is derived here.
