# Lie algebra so(3) and the cross-product isomorphism

The hat map sending `$\omega \in \mathbb{R}^3$` to the `$3 \times 3$` skew-symmetric matrix `$[\omega] \in \mathfrak{so}(3)$` is a Lie algebra isomorphism from `$(\mathbb{R}^3, \times)$` to `$(\mathfrak{so}(3), [\cdot, \cdot])$` and is equivariant under conjugation by rotations in `$\mathrm{SO}(3)$`.

Let `$\mathfrak{so}(3) = \{A \in \mathbb{R}^{3 \times 3} : A^\top = -A\}$` equipped with the matrix commutator `$[A, B] = AB - BA$`, and define the linear bijection `$[\cdot] : \mathbb{R}^3 \to \mathfrak{so}(3)$` by

$$
[\omega] = \begin{bmatrix} 0 & -\omega_3 & \omega_2 \\ \omega_3 & 0 & -\omega_1 \\ -\omega_2 & \omega_1 & 0 \end{bmatrix}, \qquad [\omega]x = \omega \times x \quad (x \in \mathbb{R}^3).
$$

Then:

1. **Commutator isomorphism.** For all `$a, b \in \mathbb{R}^3$`, `$[a][b] - [b][a] = [a \times b]$`, and for all `$a, b, c \in \mathbb{R}^3$` the Jacobi identity holds:

$$
\big[[a], [[b], [c]]\big] + \big[[b], [[c], [a]]\big] + \big[[c], [[a], [b]]\big] = 0.
$$

2. **Squared skew-symmetric identity.** For every `$\omega \in \mathbb{R}^3$`, `$[\omega]^2 = \omega\omega^\top - \|\omega\|_2^2 I_3$` and `$[\omega]^3 = -\|\omega\|_2^2 [\omega]$`, where `$\|\omega\|_2^2 = \sum_{i=1}^3 \omega_i^2$`.
3. **Conjugation equivariance.** For every `$R \in \mathrm{SO}(3)$` and every `$\omega \in \mathbb{R}^3$`, `$R[\omega]R^\top = [R\omega]$`.
4. **Tangent space at the identity.** For every `$\varepsilon > 0$` and every `$C^1$` curve `$R : (-\varepsilon, \varepsilon) \to \mathrm{SO}(3)$` with `$R(0) = I_3$`, `$\dot R(0) \in \mathfrak{so}(3)$`; more generally, `$\dot R(t) R(t)^\top \in \mathfrak{so}(3)$` and `$R(t)^\top \dot R(t) \in \mathfrak{so}(3)$` along every `$C^1$` curve in `$\mathrm{SO}(3)$` on an open time domain `$U \subseteq \mathbb{R}$`, at every `$t \in U$`. Such a curve is represented by an ambient function `$R : \mathbb{R} \to \mathbb{R}^{3 \times 3}$` whose restriction to `$U$` is `$C^1$` and satisfies `$R(t) \in \mathrm{SO}(3)$` for every `$t \in U$`; `$\dot R(t)$` is its matrix derivative in the usual finite-dimensional topology.

## Expansion

Statement prerequisites:

- [Angular velocity skew](../../../Geometry/not-yet-classified/rotations/angular-velocity-skew.md)
- [Mul Vec cross mul Vec of mem orthogonal Group](../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md)

Proof prerequisites:

- [Angular velocity skew](../../../Geometry/not-yet-classified/rotations/angular-velocity-skew.md)
- [Mul Vec cross mul Vec of mem orthogonal Group](../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md)

## Background

- [Rodrigues' formula and exponential coordinates of rotations](rodrigues-formula-and-exponential-coordinates-of-rotations.md): matrix exponential on $\mathfrak{so}(3)$ using $[\hat\omega]^3 = -[\hat\omega]$.
- [Lie group](../../../Geometry/differential-topology/lie-group.md): general smooth Lie group framework.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 3.2.2, Propositions 3.8 and 3.9, pp. 76–79.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 2, Sections 2.2.1–2.2.2, Lemma 2.1, Lemma 2.3, and Section 2.4.1, Lemma 2.12, pp. 23–28 and 51–52.
