# Low-dimensional isomorphism Spin(4) ≅ SU(2) × SU(2)

In dimension $4$, the central idempotents $\frac{1}{2}(1 \pm \omega)$ of the even subalgebra split $C\ell^+(4, 0) \cong \mathbb{H} \oplus \mathbb{H}$ and restrict to a Lie group isomorphism $\mathrm{Spin}(4) \cong \mathrm{SU}(2) \times \mathrm{SU}(2)$, realizing $\mathrm{SO}(4)$ via two-sided unit-quaternion multiplication $x \mapsto q_+ x \bar{q}_-$.

In $C\ell(4, 0)$ with orthonormal basis $\{e_1, e_2, e_3, e_4\}$ ($e_i^2 = +1$), the volume element $\omega = e_1 e_2 e_3 e_4 \in C\ell^+(4, 0)$ satisfies $\omega^2 = +1$ and is central in $C\ell^+(4, 0)$.

1. **Chiral splitting of $C\ell^+(4, 0)$:** The orthogonal central idempotents $p_\pm = \frac{1}{2}(1 \pm \omega)$ decompose $C\ell^+(4, 0)$ as a direct product of two copies of $\mathbb{H}$:

$$
C\ell^+(4, 0) = p_+ C\ell^+(4, 0) \oplus p_- C\ell^+(4, 0) \cong \mathbb{H} \oplus \mathbb{H}.
$$

Reversion fixes $\omega$ ($\tilde{\omega} = \omega$) and therefore preserves each factor, acting as quaternion conjugation on both summands.

2. **Group isomorphism and quaternionic action on $\mathbb{R}^4$:** Because $x \in C\ell^+(4, 0) \cong \mathbb{H} \oplus \mathbb{H}$ belongs to $\mathrm{Spin}(4)$ if and only if both components have unit quaternion norm, this yields Lie group isomorphisms

$$
\mathrm{Spin}(4) \xrightarrow{\;\sim\;} \mathrm{Sp}(1) \times \mathrm{Sp}(1) \xrightarrow{\;\sim\;} \mathrm{SU}(2) \times \mathrm{SU}(2) \cong S^3 \times S^3.
$$

Identifying $\mathbb{R}^4 \cong \mathbb{H}$ via $(x_0, x_1, x_2, x_3) \mapsto x_0 + x_1 i + x_2 j + x_3 k$ with Euclidean norm $|x|^2 = x \bar{x}$, the double cover $\mathrm{Spin}(4) \to \mathrm{SO}(4)$ takes the explicit form $(q_+, q_-) \mapsto (x \mapsto q_+ x \bar{q}_-)$, with kernel $\{(1, 1), (-1, -1)\}$.

## Depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)
- [Low-dimensional isomorphism Spin(3) ≅ SU(2)](low-dimensional-isomorphism-spin3-su2.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [Volume element and center of a nondegenerate Clifford algebra](../clifford-structure-and-classification/clifford-volume-element-and-center.md)
- [Low-dimensional isomorphism Spin(3) ≅ SU(2)](low-dimensional-isomorphism-spin3-su2.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 17 (pp. 219–230).
