# Conformal compactification of Minkowski space

**Theorem.** Minkowski space embeds conformally as an open dense subset of the projective null quadric of $\mathbb{R}^{2,4}$, a compact manifold diffeomorphic to $(S^1 \times S^3)/\{\pm 1\}$. The complement of the image is the light cone of a single point at infinity.

Setting. Let $\eta(x, x) = t^2 - x_1^2 - x_2^2 - x_3^2$ on $\mathbb{R}^{1,3}$, and on $\mathbb{R}^{2,4} = \mathbb{R}^{1,3} \oplus \mathbb{R}^2$ let

$$
q(x, U, V) = \eta(x, x) - U V,
$$

a quadratic form of signature $(2,4)$, with polarization $B(X, Y) = \eta(x, y) - \tfrac12(U V' + U' V)$. Let $Q = \{[X] \in \mathbb{RP}^5 : q(X) = 0\}$. Points $[X], [Y]$ of $Q$ are null separated when $B(X, Y) = 0$; for distinct points this holds exactly when the projective line through them lies in $Q$, since $q(aX + bY) = 2ab\, B(X, Y)$.

1. $Q$ is a smooth compact four-manifold diffeomorphic to $(S^1 \times S^3)/\{\pm 1\}$, where $-1$ acts by the antipodal map on both factors.
2. The map $\iota(x) = [x : 1 : \eta(x, x)]$ is a smooth embedding $\mathbb{R}^{1,3} \to Q$ whose image is the open dense set $\{U \neq 0\}$.
3. The form $q$ induces a conformal class of Lorentzian metrics on $Q$ (restrict $q$ to the tangent spaces of the null cone and pass to the quotient), and $\iota$ pulls this class back to the class of $\eta$.
4. $Q \setminus \iota(\mathbb{R}^{1,3}) = \{[x : 0 : V] : \eta(x, x) = 0\}$, which is the set of points of $Q$ null separated from the point $[0 : 0 : 1]$, its light cone.

The group $O(2,4)$ acts on $Q$ by conformal transformations with kernel $\{\pm 1\}$; its identity component acts through $SO_0(2,4)/\{\pm 1\}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For part 1, split $\mathbb{R}^{2,4}$ orthogonally into a positive-definite plane and a negative-definite four-space; nonzero null vectors scaled so that both components have unit length form $S^1 \times S^3$, and projectivizing identifies $X$ with $-X$. Part 2: $q(\iota(x)) = 0$, and a point with $U \neq 0$ can be scaled to $U = 1$. Part 3: $d\iota = (dx, 0, 2\eta(x, dx))$, and $q(d\iota) = \eta(dx, dx)$ since the $U V$ term contributes nothing. Part 4: $B(X, (0, 0, 1)) = -U/2$, so the points of $Q$ null separated from $[0 : 0 : 1]$ are those with $U = 0$. Complexifying gives the Klein quadric of the [Klein correspondence](../twistor-geometry/klein-correspondence.md); the radial picture is the [conformal diagram of Minkowski space](minkowski-conformal-diagram.md).

## Sources

- R. Penrose, "Republication of: Conformal treatment of infinity", General Relativity and Gravitation 43 (2011), 901–922 (original 1964). https://doi.org/10.1007/s10714-010-1110-5
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge University Press, 1986, Chapter 9. https://doi.org/10.1017/CBO9780511524486
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- A. Jadczyk, "Conformally Compactified Minkowski Space: A Re-Examination with Emphasis on the Double Cover and Conformal Infinity", Mathematics 14 (2026), 1228, Remark 2, Lemma 1, Proposition 4, Sections 6.6–6.7 and Remark 5 (parts 1–3 and the action of $O(2,4)$). https://doi.org/10.3390/math14071228
- T. Adamo, "Lectures on twistor theory", Proceedings of Science (Modave2017), 003 (2018); arXiv:1712.02196v2, Section 2.3, eqs. (2.28)–(2.29) and the paragraphs after them (in the complexified setting: the points at infinity, and those of them null separated from the point $i^0$, which form null infinity; the real form of part 4 is the computation in the Expansion). https://arxiv.org/abs/1712.02196v2
