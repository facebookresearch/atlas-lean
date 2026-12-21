# Best-approximate solution characterization of the Moore–Penrose inverse

For a bounded linear operator $T : H_1 \to H_2$ between Hilbert spaces and any $y \in \mathcal{D}(T^\dagger)$, the vector $x^\dagger = T^\dagger y$ is the unique minimum-norm least-squares solution of $T x = y$ and satisfies the four Moore–Penrose operator identities.

**Theorem.** Let $T : H_1 \to H_2$ be a bounded linear operator between Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $P : H_1 \to \ker T$ and $Q : H_2 \to \overline{\operatorname{range}(T)}$ be the orthogonal projections, and let $y \in H_2$.

1. The set $S_y = \{x \in H_1 : \|T x - y\| = \inf_{z \in H_1} \|T z - y\|\}$ of least-squares solutions is nonempty if and only if $y \in \mathcal{D}(T^\dagger) = \operatorname{range}(T) \oplus \operatorname{range}(T)^\perp$.
2. When $y \in \mathcal{D}(T^\dagger)$, an element $x \in H_1$ belongs to $S_y$ if and only if $x$ solves the normal equation $T^* T x = T^* y$, and $S_y = T^\dagger y + \ker T$.
3. For every $y \in \mathcal{D}(T^\dagger)$, $x^\dagger = T^\dagger y$ is the unique element of $S_y$ of minimal norm, and the four Moore–Penrose equations hold:

$$
T T^\dagger T = T \text{ on } H_1, \qquad T^\dagger T T^\dagger = T^\dagger \text{ on } \mathcal{D}(T^\dagger),
$$

$$
T^\dagger T = I - P \text{ on } H_1, \qquad T T^\dagger = Q|_{\mathcal{D}(T^\dagger)}.
$$

**Proof sketch.** By Hilbert-space orthogonal projection onto $\overline{\operatorname{range}(T)}$, $\|T x - y\|^2 = \|T x - Q y\|^2 + \|(I - Q) y\|^2$, so least-squares solutions exist iff $Q y \in \operatorname{range}(T)$, i.e., $y \in \mathcal{D}(T^\dagger)$. Then $T x - y \perp \operatorname{range}(T)$ is equivalent to $T^*(T x - y) = 0$. Since $T^\dagger y \in (\ker T)^\perp$, Pythagoras yields $\|T^\dagger y + z\|^2 = \|T^\dagger y\|^2 + \|z\|^2$ for all $z \in \ker T$, establishing uniqueness of minimum norm and the four identities.

## Depends on

- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)

## Proof depends on

- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 2.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
