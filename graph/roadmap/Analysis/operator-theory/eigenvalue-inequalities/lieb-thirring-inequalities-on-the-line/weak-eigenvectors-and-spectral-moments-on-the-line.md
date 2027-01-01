# Weak eigenvectors and moments of negative eigenvalues on the line

Let $\gamma > 1/2$, and let $W \ge 0$ almost everywhere be a real function in $L^{\gamma + 1/2}(\mathbb R)$. On the space $H^1(\mathbb R)$ of the complex $L^2$ functions with weak derivative in $L^2$ let

$$
\langle v, u \rangle = \int_{\mathbb R} \overline v\, u, \qquad q_W(v, u) = \int_{\mathbb R} \overline{v'}\, u' - \int_{\mathbb R} W\, \overline v\, u .
$$

The last integral converges, since $\overline v u$ is integrable and bounded.

A *weak eigenvector* of $W$ at the energy $-k^2$, with $k > 0$, is a function $u \in H^1(\mathbb R)$, $u \ne 0$, with

$$
q_W(v, u) = -k^2 \langle v, u \rangle \qquad \text{for all } v \in H^1(\mathbb R) .
$$

The *moment of order $\gamma$* of the negative eigenvalues is

$$
M_\gamma(W) = \sup \sum_{i = 1}^{N} k_i^{2 \gamma} \in [0, \infty],
$$

where the supremum is taken over all finite families $u_1, \dots, u_N$, $N \ge 0$, of weak eigenvectors of $W$ that are orthonormal in $L^2(\mathbb R)$, and $-k_i^2$ is the energy of $u_i$. For $W = 0$ almost everywhere the only such family is the empty one, and $M_\gamma(W) = 0$.

The constant that belongs to this moment is

$$
C_\gamma = \left( \frac{\gamma - 1/2}{\gamma + 1/2} \right)^{\gamma - 1/2} \frac{\Gamma(\gamma + 1)}{\sqrt \pi\, \Gamma(\gamma + 3/2)} .
$$

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): here $n = k = 1$ and $p = 2$, applied to real and imaginary parts.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md)
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md)

## Proof depends on

- [Supremum and endpoint traces from the two interval Sobolev norms](../../../function-spaces/sup-norm-bounds-by-derivatives-on-an-interval/interval-sup-norm-from-sobolev-mass-and-derivative.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Related topics

- [The Schrödinger form of an $L^p$ potential on the line is closed](schrodinger-form-of-an-lp-potential-is-closed.md)
- [Moments of negative eigenvalues on the line as sums with multiplicities](moments-of-negative-eigenvalues-as-sums-with-multiplicities.md)

## Sources

- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>, Section 1.1.1, (1)–(3), as read on pp. 1–2 of arXiv:2002.04964v3, with $d = 1$, $\kappa = \gamma$ and $V = -W$: for the sum of the powers of the negative eigenvalues, counted with multiplicity, and for the constant of a single eigenvalue, which is the best constant in (1) for $N = 1$.
- D. Hundertmark, E. H. Lieb and L. E. Thomas, *A sharp bound for an eigenvalue moment of the one-dimensional Schrödinger operator*, Adv. Theor. Math. Phys. 2 (1998), 719–731, Section 1, as read on p. 3 of arXiv:math-ph/9806012v2: for the value $C_\gamma$, printed there as the conjectured best constant for the sum over all negative eigenvalues, in the range $1/2 < \gamma < 3/2$.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), <https://doi.org/10.1090/gsm/157>, as read in the author's online edition: §2.3, Theorem 2.14 and (2.63), p. 81, and §2.4, p. 83, for the eigenvectors of the self-adjoint operator given by a closed form. For the form $q_W$ and the eigenvalue $-k^2$, the condition in (2.63) is the one that defines a weak eigenvector.

The definition of $M_\gamma$ as a supremum over orthonormal families is given here. The page [Moments of negative eigenvalues on the line as sums with multiplicities](moments-of-negative-eigenvalues-as-sums-with-multiplicities.md) states that it equals the sum considered by Frank, Gontier and Lewin. For the one-eigenvector bound with the constant $C_\gamma$, see [One-eigenvector Lieb–Thirring bound on the line](one-eigenvector-bound-on-the-line.md).
