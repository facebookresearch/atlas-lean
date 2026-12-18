# Hölder source conditions and range equivalence

A Hölder source condition restricts the minimum-norm solution $x^\dagger$ to the range of a fractional power $(T^* T)^\nu$ ($\nu > 0$), quantifying abstract smoothness relative to the forward operator $T$ and enabling quantitative convergence rates.

Let $T : H_1 \to H_2$ be a bounded linear operator between complex Hilbert spaces (with real compact operators handled equivalently via their singular system). For any smoothness exponent $\nu > 0$ and radius $E > 0$, the **Hölder source set** is defined via the positive self-adjoint operator $(T^* T)^\nu$ by

$$
\mathcal{X}_{\nu, E} := \bigl\{ x \in H_1 : x = (T^* T)^\nu w \text{ for some } w \in (\ker T)^\perp \text{ with } \|w\| \le E \bigr\}.
$$

An element $x^\dagger \in (\ker T)^\perp$ satisfies the **Hölder source condition of order $\nu$** if $x^\dagger \in \operatorname{range}((T^* T)^\nu)$.

**Range equivalence at $\nu = 1/2$.** Because $\|(T^* T)^{1/2} x\| = \|T x\|$ for all $x \in H_1$, the partial isometry $U : \overline{\operatorname{range}((T^* T)^{1/2})} \to \overline{\operatorname{range}(T)}$ defined by $U((T^* T)^{1/2} x) = T x$ satisfies $T = U (T^* T)^{1/2}$ and $T^* = (T^* T)^{1/2} U^*$ (and by [Douglas' lemma](../../bounded-operators/operators-on-hilbert-space/douglas-factorization-lemma/range-le-iff-majorization.md) $\operatorname{range}((T^* T)^{1/2}) = \operatorname{range}(T^*)$). Thus $x = (T^* T)^{1/2} w$ with $w \in (\ker T)^\perp$ holds if and only if $x = T^* v$ with $v = U w \in \overline{\operatorname{range}(T)}$ and $\|v\| = \|w\|$. In particular, $x^\dagger \in \mathcal{X}_{1/2, E}$ is equivalent to $x^\dagger = T^* v$ with $\|v\| \le E$.

## Depends on

- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)
- [Douglas' lemma: range inclusion iff majorization](../../bounded-operators/operators-on-hilbert-space/douglas-factorization-lemma/range-le-iff-majorization.md)

## Proof depends on

- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)
- [Douglas' lemma: range inclusion iff majorization](../../bounded-operators/operators-on-hilbert-space/douglas-factorization-lemma/range-le-iff-majorization.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.3 and Section 3.2.
