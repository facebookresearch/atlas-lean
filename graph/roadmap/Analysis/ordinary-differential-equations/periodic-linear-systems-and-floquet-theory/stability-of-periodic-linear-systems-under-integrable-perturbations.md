# Stability of periodic linear systems under integrable perturbations

Let $n \ge 1$ and $T > 0$, let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous with $A(t + T) = A(t)$ for every $t \in \mathbb{R}$, and let $B : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous. Write $|\cdot|$ for the Euclidean norm on $\mathbb{R}^n$ and $\|\cdot\|$ for the induced operator norm. For $s \in \mathbb{R}$ let $\Pi(\cdot, s)$ be the principal matrix solution of the unperturbed system $\dot x = A(t) x$ at $s$ ($\partial_t \Pi(t, s) = A(t) \Pi(t, s)$, $\Pi(s, s) = I$), let $Q : \mathbb{R} \to \mathbb{C}^{n \times n}$ satisfy $\exp(T Q(s)) = \Pi(s + T, s)$ and $Q(s + T) = Q(s)$ for every $s \in \mathbb{R}$, where $\exp$ is the matrix exponential, and fix $t_0 \in \mathbb{R}$. The Floquet exponents of $A$ are the eigenvalues $\gamma_1, \dots, \gamma_m$ of $Q(t_0)$ acting on $\mathbb{C}^n$. For $x_0 \in \mathbb{R}^n$ let $x$ be the solution of the perturbed system

$$
\dot x(t) = \big(A(t) + B(t)\big)\, x(t), \qquad x(0) = x_0.
$$

For an eigenvalue $\lambda$ of $Q(t_0)$, its algebraic multiplicity is its multiplicity as a root of $\det(Q(t_0) - z I)$ and its geometric multiplicity is the dimension of its eigenspace $\ker(Q(t_0) - \lambda I)$. Suppose that $\operatorname{Re} \gamma_j \le 0$ for every $j$, that every $\gamma_j$ with $\operatorname{Re} \gamma_j = 0$ has equal algebraic and geometric multiplicities, and that

$$
\int_0^\infty \|B(t)\|\, dt < \infty.
$$

Then the perturbed system is stable: every solution is bounded on $[0, \infty)$. More precisely, there is a constant $C$ such that for every $x_0 \in \mathbb{R}^n$

$$
|x(t)| \le C |x_0| \qquad \text{for every } t \ge 0.
$$

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution and the solutions of the perturbed system.
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md): algebraic multiplicity counts a root of this polynomial.
- [Geometric multiplicities of matrix products AB and BA agree](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/finrank-eigenspace-mul-eq-3.md): geometric multiplicity as an eigenspace dimension.
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): the induced operator norm in the perturbation hypothesis.
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md): integrability of $t \mapsto \|B(t)\|$ on $[0,\infty)$.

## Proof depends on

- [Shift invariance of the principal matrix solution of a periodic linear system](principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md): the identity $\Pi(t+T,s+T)=\Pi(t,s)$.
- [Floquet's theorem](floquet-s-theorem.md): the principal matrix solution is a periodic factor times $\exp((t - t_0) Q(t_0))$.
- [Floquet transformation to a constant-coefficient system](floquet-transformation-to-a-constant-coefficient-system.md): invertibility of the periodic factor $P(t,t_0)$.
- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): the perturbation $B(t) x(t)$ treated as a forcing term.
- [Gronwall inequality in integral form](../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Generalized Gronwall inequality](../existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md): Gronwall's inequality with a variable integrable coefficient.
- [Uniform bound for a stable matrix exponential](uniform-bound-for-stable-matrix-exponential.md)
- [Boundedness of linear systems under integrable perturbations](boundedness-under-integrable-perturbations.md)

## Expansion

Attach Teschl's constant-coefficient boundedness estimate (3.43) and the integrable-perturbation estimate of Theorem 3.23 used for Corollary 3.25.

- A bound on $\|\Pi(t,s)\|$ uniform in both times $t \ge s \ge 0$.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §3.7, (3.149), p. 97, and Corollary 3.25, p. 100, for boundedness under an integrable periodic-system perturbation (the underlying system is periodic, not necessarily the perturbation). The proof of Theorem 3.23, p. 100, uses variable-coefficient Gronwall, §2.4, Lemma 2.7, (2.36), p. 42, with coefficient $C\|B(s)\|$; a constant-coefficient bound alone is not this input.
