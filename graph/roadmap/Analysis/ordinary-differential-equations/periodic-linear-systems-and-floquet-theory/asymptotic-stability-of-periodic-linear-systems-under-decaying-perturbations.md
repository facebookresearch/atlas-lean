# Asymptotic stability of periodic linear systems under decaying perturbations

Let $n \ge 1$ and $T > 0$, let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous with $A(t + T) = A(t)$ for every $t \in \mathbb{R}$, and let $B : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous. Write $|\cdot|$ for the Euclidean norm on $\mathbb{R}^n$ and $\|\cdot\|$ for the induced operator norm. For $s \in \mathbb{R}$ let $\Pi(\cdot, s)$ be the principal matrix solution of the unperturbed system $\dot x = A(t) x$ at $s$ ($\partial_t \Pi(t, s) = A(t) \Pi(t, s)$, $\Pi(s, s) = I$), let $Q : \mathbb{R} \to \mathbb{C}^{n \times n}$ satisfy $\exp(T Q(s)) = \Pi(s + T, s)$ and $Q(s + T) = Q(s)$ for every $s \in \mathbb{R}$, where $\exp$ is the matrix exponential, and fix $t_0 \in \mathbb{R}$. The Floquet exponents of $A$ are the eigenvalues $\gamma_1, \dots, \gamma_m$ of $Q(t_0)$ acting on $\mathbb{C}^n$. For $x_0 \in \mathbb{R}^n$ let $x$ be the solution of the perturbed system

$$
\dot x(t) = \big(A(t) + B(t)\big)\, x(t), \qquad x(0) = x_0.
$$

Suppose that $\operatorname{Re} \gamma_j < 0$ for every $j$ and that $\|B(t)\| \to 0$ as $t \to \infty$. Then the perturbed system is asymptotically stable: every solution tends to $0$ as $t \to \infty$. More precisely, for every $\gamma < \min_{1 \le j \le m} (-\operatorname{Re} \gamma_j)$ there is a constant $C$ such that for every $x_0 \in \mathbb{R}^n$

$$
|x(t)| \le C e^{-\gamma t} |x_0| \qquad \text{for every } t \ge 0.
$$

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): continuity of the two matrix functions $A$ and $B$.
- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution and the solutions of the perturbed system.
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): the induced operator norm in the perturbation hypothesis.

## Proof depends on

- [Floquet's theorem](floquet-s-theorem.md): the principal matrix solution is a periodic factor times $\exp((t - t_0) Q(t_0))$.
- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): the perturbation $B(t) x(t)$ treated as a forcing term.
- [Gronwall inequality in integral form](../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Exponential decay bound for a Hurwitz matrix exponential](exponential-decay-bound-for-hurwitz-matrix-exponential.md)
- [Exponential decay of linear systems under small bounded perturbations](exponential-decay-under-small-bounded-perturbations.md)
- [Real Floquet factorization with twice the period](real-floquet-factorization-with-twice-the-period.md): a real periodic factor and a real constant matrix for the period $2T$.
- [Eigenspaces of the matrix exponential](matrix-exponential-eigenvalues-and-jordan-structure.md): comparison of decay rates via the multipliers over $2T$.
- [Jordan block sizes and eigenvalue multiplicities of the unit-time map](../one-parameter-groups-of-matrices/jordan-block-sizes-and-multiplicities-of-the-unit-time-map.md): group the eigenvalues of the doubled-period map with their multiplicities.
- [Floquet transformation to a constant-coefficient system](floquet-transformation-to-a-constant-coefficient-system.md): the change of variables for the unperturbed equation.
- [Bounded range of a continuous periodic map](bounded-range-of-a-continuous-periodic-map.md): applied to the change of coordinates and its inverse.
- [Exponential decay under vanishing perturbations of a Hurwitz matrix](decaying-perturbations-of-a-hurwitz-matrix.md): the estimate in real Floquet coordinates.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=110) (SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e), §3.7, Theorem 3.20 and Corollaries 3.21–3.22, (3.149)–(3.157), pp. 97–99; §3.6, (3.120), Theorem 3.15, Corollaries 3.16 and 3.18 and the multiplier–exponent relation before Corollary 3.17, pp. 91–93. The paragraph before Corollary 3.22 invokes Floquet's theorem without spelling out the change of variables for the perturbation.
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Corollary 3.22, §3.7, p. 99, with the system (3.149) on p. 97, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
- Copy read: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary online version of the American Mathematical Society edition (Graduate Studies in Mathematics 140, 2012), <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf> (PDF of 4 December 2013, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e): §3.7, Corollary 3.22, p. 99 (stated after Theorem 3.20 and Corollary 3.21, as a consequence of Floquet's theorem), with the system (3.149), p. 97.
