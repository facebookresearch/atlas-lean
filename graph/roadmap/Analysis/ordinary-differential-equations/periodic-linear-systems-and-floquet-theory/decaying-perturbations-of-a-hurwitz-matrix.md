# Exponential decay under vanishing perturbations of a Hurwitz matrix

Let $n \ge 1$ and let $A \in \mathbb R^{n \times n}$ be a constant matrix. Suppose its complex eigenvalues $\lambda_1,\ldots,\lambda_m$ all have negative real part. Write $|\cdot|$ for the Euclidean norm on $\mathbb R^n$ and $\|\cdot\|$ for the corresponding operator norm. Let $B : \mathbb R \to \mathbb R^{n \times n}$ be continuous with $\|B(t)\| \to 0$ as $t \to \infty$.

For $x_0 \in \mathbb R^n$, let $x$ solve

$$
\dot x(t) = (A + B(t))x(t), \qquad x(0) = x_0.
$$

Then $x(t) \to 0$ as $t \to \infty$ for every $x_0$. For each real $\alpha < \min_{1 \le j \le m}(-\operatorname{Re}\lambda_j)$ there is a constant $C > 0$ such that

$$
|x(t)| \le C e^{-\alpha t}|x_0| \qquad (t \ge 0,\ x_0 \in \mathbb R^n).
$$

## Depends on

- [Hurwitz matrix](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md)
- [Complex eigenvalues of a real linear map](../../../Dynamics/smooth-dynamics/stable-manifold-theorem/complex-eigenvalues.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)

## Proof depends on

- [Duhamel's formula](../duhamel-variation-of-constants.md): the unforced solution operator for a constant matrix.
- [Exponential decay bound for a Hurwitz matrix exponential](exponential-decay-bound-for-hurwitz-matrix-exponential.md)
- [Real and complex stability of a real linear system agree](../stability-and-bifurcation/stability-of-linear-systems/real-and-complex-stability-of-a-real-linear-system-agree.md): the operator norm identity in part 1.
- [Exponential decay of linear systems under small bounded perturbations](exponential-decay-under-small-bounded-perturbations.md): the smallness condition on $B$ is required only from some time onward.
- [Decaying exponential tends to zero](../linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=109), Graduate Studies in Mathematics 140, American Mathematical Society, 2012, author's preliminary version (SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e), §3.7, Corollary 3.21 and its introduction, (3.153)–(3.155), pp. 98–99; Theorem 3.20, (3.150)–(3.152), pp. 97–98; §3.2, Corollary 3.6, (3.44), p. 71; §3.4, the constant-matrix example after Theorem 3.10, p. 82.
